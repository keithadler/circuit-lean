/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Certificate
import Lean.Meta.Tactic.BVDecide.LRAT

/-!
# `fold`: find a smallest equivalent circuit and write its proof

`lake exe fold NAME FILE` reads a circuit, searches sizes `0, 1, 2, …` with
CaDiCaL, and stops at the first size that works. It writes

* `certs/NAME.k.lrat`: the solver's refutation for each size `k` that fails,
* `CircuitLean/Certified/NAME.lean`: the smallest circuit and a theorem that
  it is minimal, proved by replaying those refutations.

Nothing this program does is trusted. The theorem is checked when the
generated file is compiled.
-/

open CircuitLean Std.Sat

def opNames : List (String × Op) :=
  [("and", .and), ("or", .or), ("xor", .xor), ("nand", .nand), ("nor", .nor),
   ("xnor", .xnor), ("not", .notL)]

def parseOp (s : String) : Except String Op :=
  match opNames.lookup s with
  | some o => pure o
  | none =>
    match s.toList with
    | [a, b, c, d] =>
      if [a, b, c, d].all (fun ch => ch == '0' || ch == '1') then
        pure ⟨a == '1', b == '1', c == '1', d == '1'⟩
      else throw s!"unknown gate '{s}'"
    | _ => throw s!"unknown gate '{s}'"

def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"expected a number, got '{s}'"

/-- Parse the text format described in `docs/fold.md`. -/
def parseCircuit (text : String) : Except String Circuit := do
  let mut inputs := 0
  let mut gates : Array Gate := #[]
  let mut outs : List Nat := []
  for raw in text.splitOn "\n" do
    let line := (raw.splitOn "#").head!
    match line.splitOn " " |>.filter (· ≠ "") with
    | [] => continue
    | ["inputs", n] => inputs ← parseNat n
    | "outs" :: ws => outs ← ws.mapM parseNat
    | [op, a] => gates := gates.push ⟨← parseOp op, ← parseNat a, ← parseNat a⟩
    | [op, a, b] => gates := gates.push ⟨← parseOp op, ← parseNat a, ← parseNat b⟩
    | _ => throw s!"cannot read line '{line}'"
  return ⟨inputs, gates.toList, outs⟩

/-- Read a circuit of size `k` back from a satisfying assignment. -/
def decode (n k m : Nat) (isTrue : Nat → Bool) : Circuit :=
  let B := n + k + 1
  let v (x : Var) : Bool := isTrue (x.num B + 1)
  let pick (f : Nat → Var) (bound : Nat) : Nat :=
    ((List.range bound).find? fun j => v (f j)).getD 0
  { inputs := n
    gates := (List.range k).map fun i =>
      ⟨⟨v (.op i false false), v (.op i false true), v (.op i true false), v (.op i true true)⟩,
       pick (.selA i) (n + i), pick (.selB i) (n + i)⟩
    outs := (List.range m).map fun h => pick (.out h) (n + k) }

def showBool (b : Bool) : String := if b then "true" else "false"

def showCircuit (c : Circuit) : String :=
  let gate (g : Gate) :=
    s!"⟨⟨{showBool g.op.f00}, {showBool g.op.f01}, {showBool g.op.f10}, {showBool g.op.f11}⟩, {g.a}, {g.b}⟩"
  s!"  inputs := {c.inputs}\n  gates := [\n    " ++
    ",\n    ".intercalate (c.gates.map gate) ++ " ]\n" ++
    s!"  outs := {c.outs}"

/-- Run CaDiCaL on the formula for size `k`. Returns the model if satisfiable;
otherwise the refutation is left in `lratPath`. -/
def solve (n : Nat) (tgt : List (List Bool)) (fast : Bool) (k : Nat)
    (lratPath : System.FilePath) (limit : Option Nat) : IO (Option (Nat → Bool)) := do
  let cnfPath : System.FilePath := lratPath.withExtension "cnf"
  let formula := if fast then cnfFast n k tgt else cnf n k tgt
  IO.FS.writeFile cnfPath formula.dimacs
  let limitArgs := match limit with
    | some s => #["-t", toString s]
    | none => #[]
  let out ← IO.Process.output
    { cmd := "cadical"
      args := #["--lrat", "--no-binary", "--quiet"] ++ limitArgs ++
        #[cnfPath.toString, lratPath.toString] }
  IO.FS.removeFile cnfPath
  if out.exitCode == 20 then
    -- Drop the steps the refutation never uses. Lean's checker re-validates
    -- the trimmed proof, so trimming is not trusted either.
    let proof ← Std.Tactic.BVDecide.LRAT.loadLRATProof lratPath
    let trimmed ← IO.ofExcept <| Lean.Meta.Tactic.BVDecide.LRAT.trim proof
    Std.Tactic.BVDecide.LRAT.dumpLRATProof lratPath trimmed false
    return none
  if out.exitCode != 10 then
    IO.FS.removeFile lratPath
    throw <| IO.userError s!"cadical gave no answer at size {k} (exit {out.exitCode}) {out.stderr}"
  IO.FS.removeFile lratPath
  let mut pos : Std.HashSet Nat := {}
  for line in out.stdout.splitOn "\n" do
    match line.splitOn " " with
    | "v" :: toks =>
      for tok in toks do
        match tok.toNat? with
        | some x => if x > 0 then pos := pos.insert x
        | none => pure ()
    | _ => pure ()
  return some pos.contains

/-- Pull `--flag value` pairs out of the argument list. -/
def splitOpts : List String → List String × List (String × String)
  | flag :: value :: rest =>
    if flag.startsWith "--" && flag != "--table" then
      let (pos, opts) := splitOpts rest
      (pos, (flag, value) :: opts)
    else
      let (pos, opts) := splitOpts (value :: rest)
      (flag :: pos, opts)
  | rest => (rest, [])

def usage : String :=
  "usage: lake exe fold NAME FILE [--dir D] [--limit SECONDS]\n" ++
  "       lake exe fold NAME --table N BITS [--dir D] [--limit SECONDS]"

def main (args : List String) : IO UInt32 := do
  let (pos, opts) := splitOpts args
  let dir := opts.lookup "--dir"
  let limit := (opts.lookup "--limit").bind String.toNat?
  -- `n` inputs, target table, largest size worth trying, and a description.
  let (name, n, tgt, cap, what) ← match pos with
    | [name, "--table", nStr, bits] =>
      let some n := nStr.toNat? | do IO.eprintln usage; return 2
      unless bits.length == 2 ^ n && bits.toList.all (fun ch => ch == '0' || ch == '1') do
        IO.eprintln s!"--table {n} needs {2 ^ n} characters, each 0 or 1"; return 2
      pure (name, n, bits.toList.map (fun ch => [ch == '1']), 3 * 2 ^ n,
        s!"the function with truth table {bits}")
    | [name, file] =>
      let c ← match parseCircuit (← IO.FS.readFile file) with
        | .ok c => pure c
        | .error e => IO.eprintln s!"{file}: {e}"; return 2
      unless decide c.WellFormed do
        IO.eprintln s!"{file}: a gate or output reads a wire that does not exist"; return 2
      pure (name, c.inputs, c.table, c.size, "the input given to `fold`")
    | _ => IO.eprintln usage; return 2
  let (certDir, leanDir, up, ns) := match dir with
    | some d => (s!"certs/{d}", s!"CircuitLean/Certified/{d}", "../../..", s!"CircuitLean.Certified.{d}")
    | none => ("certs", "CircuitLean/Certified", "../..", "CircuitLean.Certified")
  IO.FS.createDirAll certDir
  IO.FS.createDirAll leanDir
  let m := (tgt.head?.getD []).length
  -- The restricted search needs two inputs; see `no_circuit_of_unsat_fast`.
  let fast := decide (2 ≤ n)
  let thm := if fast then "isMinimal_of_checkCertsFast" else "isMinimal_of_checkCerts"
  let mut certPaths : Array String := #[]
  for k in [0:cap + 1] do
    let lratPath : System.FilePath := s!"{certDir}/{name}.{k}.lrat"
    let start ← IO.monoMsNow
    match ← solve n tgt fast k lratPath limit with
    | none =>
      IO.println s!"size {k}: impossible ({(← IO.monoMsNow) - start} ms, proof saved)"
      certPaths := certPaths.push s!"{up}/{certDir}/{name}.{k}.lrat"
    | some model =>
      let d := decode n k m model
      -- Re-check the solver's answer by evaluation before writing anything.
      unless decide d.WellFormed && d.inputs == n && d.table == tgt do
        IO.eprintln s!"size {k}: solver model did not decode to a circuit for the target"
        return 1
      IO.println s!"size {k}: found ({(← IO.monoMsNow) - start} ms). Smallest size is {k}."
      let certs := ", ".intercalate (certPaths.toList.map fun p => s!"include_str \"{p}\"")
      let tableThm := match pos with
        | [_, "--table", _, bits] =>
          s!"/-- `{name}` computes the function with truth table {bits}\n" ++
          "(row `t` is the input whose bits, first input most significant, spell `t`). -/\n" ++
          s!"theorem {name}_table : {name}.table.map (·.getD 0 false) =\n    {bits.toList.map (· == '1')} := by decide\n\n"
        | _ => ""
      let src :=
        "import CircuitLean.Certificate\n\n" ++
        "/-! Generated by `lake exe fold`. The theorems are checked when this file compiles. -/\n\n" ++
        s!"namespace {ns}\n\n" ++
        s!"/-- A smallest circuit for {what}. -/\ndef {name} : Circuit where\n{showCircuit d}\n\n" ++
        tableThm ++
        s!"/-- No well-formed circuit computing the same function has fewer than {k} gates. -/\n" ++
        s!"theorem {name}_isMinimal : {name}.IsMinimal :=\n" ++
        s!"  {thm} (certs := [{certs}]) (by native_decide)\n\n" ++
        s!"end {ns}\n"
      IO.FS.writeFile s!"{leanDir}/{name}.lean" src
      IO.println s!"wrote {leanDir}/{name}.lean"
      return 0
  IO.eprintln "no circuit found up to the size cap; this should be impossible"
  return 1
