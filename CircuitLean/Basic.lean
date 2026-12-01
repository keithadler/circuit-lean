/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Boolean circuits as straight-line programs

A circuit has `inputs` input wires, numbered `0 .. inputs - 1`. Each gate reads
two earlier wires and defines one new wire, so gate `i` writes wire
`inputs + i`. Naming a wire and reusing it any number of times is what
separates a circuit from a formula.

Everything here is computable and kernel-reducible, so facts about concrete
circuits can be closed by `decide`.
-/

namespace CircuitLean

/-- A two-input Boolean operation, stored as its truth table.
`fxy` is the output on inputs `x`, `y`. All 16 operations are available. -/
structure Op where
  f00 : Bool
  f01 : Bool
  f10 : Bool
  f11 : Bool
  deriving DecidableEq, Repr

namespace Op

/-- Apply an operation to two bits. -/
def apply (o : Op) : Bool → Bool → Bool
  | false, false => o.f00
  | false, true  => o.f01
  | true,  false => o.f10
  | true,  true  => o.f11

def and  : Op := ⟨false, false, false, true⟩
def or   : Op := ⟨false, true,  true,  true⟩
def xor  : Op := ⟨false, true,  true,  false⟩
def nand : Op := ⟨true,  true,  true,  false⟩
def nor  : Op := ⟨true,  false, false, false⟩
def xnor : Op := ⟨true,  false, false, true⟩
/-- Negation of the first argument; the second is ignored. -/
def notL : Op := ⟨true,  true,  false, false⟩

/-- All 16 two-input operations. -/
def all : List Op :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
  [false, true].flatMap fun c => [false, true].map fun d => ⟨a, b, c, d⟩

end Op

/-- A gate: an operation and the two wires it reads. -/
structure Gate where
  op : Op
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- A circuit with several outputs. `outs` lists the wires read as outputs. -/
structure Circuit where
  inputs : Nat
  gates : List Gate
  outs : List Nat
  deriving DecidableEq, Repr

namespace Circuit

/-- The size of a circuit is its number of gates. -/
def size (c : Circuit) : Nat := c.gates.length

/-- Read a wire; wires that do not exist read as `false`.
Well-formed circuits never read such a wire (see `WellFormed`). -/
def read (ws : Array Bool) (i : Nat) : Bool := ws[i]?.getD false

/-- Evaluate one gate and append its value as a new wire. -/
def step (ws : Array Bool) (g : Gate) : Array Bool :=
  ws.push (g.op.apply (read ws g.a) (read ws g.b))

/-- Run the gates in order, appending one wire per gate. -/
def wires (c : Circuit) (x : Array Bool) : Array Bool :=
  c.gates.foldl step x

/-- The output bits of the circuit on input `x`. -/
def eval (c : Circuit) (x : Array Bool) : List Bool :=
  let ws := c.wires x
  c.outs.map (read ws)

/-- Gates only read wires that already exist, starting from `avail` wires. -/
def gatesOk : Nat → List Gate → Bool
  | _, [] => true
  | avail, g :: gs => g.a < avail && g.b < avail && gatesOk (avail + 1) gs

/-- Every gate reads only earlier wires, and every output wire exists. -/
def WellFormed (c : Circuit) : Prop :=
  gatesOk c.inputs c.gates = true ∧
    c.outs.all (· < c.inputs + c.size) = true

instance (c : Circuit) : Decidable c.WellFormed :=
  inferInstanceAs (Decidable (_ ∧ _))

end Circuit

/-- All `2 ^ n` input assignments of length `n`, in a fixed order. -/
def allInputs : Nat → List (Array Bool)
  | 0 => [#[]]
  | n + 1 => (allInputs n).flatMap fun x => [x.push false, x.push true]

/-- The full truth table of a circuit: its outputs on every input. -/
def Circuit.table (c : Circuit) : List (List Bool) :=
  (allInputs c.inputs).map c.eval

end CircuitLean
