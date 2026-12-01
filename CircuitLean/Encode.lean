/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Wires

/-!
# A SAT encoding of "some circuit with `k` gates computes this table"

`encode n k tgt` is a list of clauses. `encode_sat` proves that every
well-formed circuit with `n` inputs and `k` gates whose truth table is `tgt`
gives a satisfying assignment. So if the clauses are unsatisfiable, no such
circuit exists.

Only that direction is proved, because only that direction is needed for a
lower bound. Nothing is added to speed the solver up: there are no
symmetry-breaking clauses, so there is nothing extra to trust.
-/

namespace CircuitLean

/-- The Boolean variables of the encoding. Wires are numbered as in `Circuit`:
inputs first, then one per gate. Rows are indices into `allInputs n`. -/
inductive Var where
  /-- Gate `i` reads wire `j` as its first argument. -/
  | selA (i j : Nat)
  /-- Gate `i` reads wire `j` as its second argument. -/
  | selB (i j : Nat)
  /-- The truth-table entry of gate `i` at arguments `p`, `q`. -/
  | op (i : Nat) (p q : Bool)
  /-- The value of wire `j` on input row `t`. -/
  | val (j t : Nat)
  /-- Output `h` is wire `j`. -/
  | out (h j : Nat)
  deriving DecidableEq, Repr

/-- A literal: a variable and the value it is asserted to have. -/
abbrev Lit := Var × Bool

/-- A clause: a disjunction of literals. -/
abbrev Cls := List Lit

/-- A clause holds under an assignment when one of its literals does. -/
def Cls.sat (a : Var → Bool) (c : Cls) : Bool := c.any fun l => a l.1 == l.2

/-- Input rows paired with their index. -/
def rows (n : Nat) : List (Array Bool × Nat) := (allInputs n).zipIdx

/-- Input wires carry the input bits. -/
def inputClauses (n : Nat) : List Cls :=
  (rows n).flatMap fun xt => (List.range n).map fun j =>
    [(Var.val j xt.2, Circuit.read xt.1 j)]

/-- Every gate reads some earlier wire in each argument. -/
def selClauses (n k : Nat) : List Cls :=
  (List.range k).flatMap fun i =>
    [ (List.range (n + i)).map fun j => (Var.selA i j, true),
      (List.range (n + i)).map fun j => (Var.selB i j, true) ]

/-- If gate `i` reads wires `j`, `j'` and they hold `p`, `q` on row `t`, then
the gate's wire holds its truth-table entry at `p`, `q`. -/
def gateClauses (n k : Nat) : List Cls :=
  (List.range k).flatMap fun i => (rows n).flatMap fun xt =>
  (List.range (n + i)).flatMap fun j => (List.range (n + i)).flatMap fun j' =>
  [false, true].flatMap fun p => [false, true].flatMap fun q =>
    [ [(Var.selA i j, false), (Var.selB i j', false), (Var.val j xt.2, !p),
       (Var.val j' xt.2, !q), (Var.val (n + i) xt.2, false), (Var.op i p q, true)],
      [(Var.selA i j, false), (Var.selB i j', false), (Var.val j xt.2, !p),
       (Var.val j' xt.2, !q), (Var.val (n + i) xt.2, true), (Var.op i p q, false)] ]

/-- Every output is some wire, and that wire matches the target on each row. -/
def outClauses (n k : Nat) (tgt : List (List Bool)) : List Cls :=
  (List.range (tgt.head?.getD []).length).flatMap fun h =>
    ((List.range (n + k)).map fun j => (Var.out h j, true)) ::
    ((rows n).flatMap fun xt => (List.range (n + k)).map fun j =>
      [(Var.out h j, false), (Var.val j xt.2, (tgt.getD xt.2 []).getD h false)])

/-- Clauses satisfiable whenever a well-formed circuit with `n` inputs and `k`
gates has truth table `tgt`. -/
def encode (n k : Nat) (tgt : List (List Bool)) : List Cls :=
  inputClauses n ++ selClauses n k ++ gateClauses n k ++ outClauses n k tgt

/-- The assignment read off a circuit. -/
def assignOf (d : Circuit) : Var → Bool
  | .selA i j => d.gates[i]?.map (·.a) == some j
  | .selB i j => d.gates[i]?.map (·.b) == some j
  | .op i p q => (d.gates[i]?.map (·.op.apply p q)).getD false
  | .val j t => ((allInputs d.inputs)[t]?.map fun x => Circuit.read (d.wires x) j).getD false
  | .out h j => d.outs[h]? == some j

theorem size_of_mem_allInputs {n : Nat} {x : Array Bool} (h : x ∈ allInputs n) :
    x.size = n := by
  induction n generalizing x with
  | zero => simp [allInputs] at h; simp [h]
  | succ n ih =>
    simp only [allInputs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨y, hy, rfl | rfl⟩ := h <;> simp [ih hy]

theorem mem_rows {n : Nat} {x : Array Bool} {t : Nat} (h : (x, t) ∈ rows n) :
    (allInputs n)[t]? = some x := by
  simpa [rows, List.mem_zipIdx_iff_getElem?] using h

namespace Circuit

theorem val_assign (d : Circuit) {x : Array Bool} {t : Nat}
    (h : (x, t) ∈ rows d.inputs) (j : Nat) :
    assignOf d (.val j t) = read (d.wires x) j := by
  simp [assignOf, mem_rows h]

theorem sat_inputClauses (d : Circuit) :
    ∀ c ∈ inputClauses d.inputs, c.sat (assignOf d) = true := by
  intro c hc
  simp only [inputClauses, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨⟨x, t⟩, hxt, j, hj, rfl⟩ := hc
  have hx : x.size = d.inputs :=
    size_of_mem_allInputs (List.mem_of_getElem? (mem_rows hxt))
  simp only [Cls.sat, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  rw [val_assign d hxt]
  exact read_foldl_step_lt _ _ (by omega)

theorem sat_selClauses (d : Circuit) (hwf : d.WellFormed) :
    ∀ c ∈ selClauses d.inputs d.size, c.sat (assignOf d) = true := by
  intro c hc
  simp only [selClauses, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨i, hi, hc⟩ := hc
  have hi' : i < d.gates.length := hi
  have hg := (read_foldl_step_gate d.gates (Array.replicate d.inputs false)
    (by simpa using hwf.1) hi').2
  simp only [Array.size_replicate] at hg
  rcases hc with rfl | rfl
  · simp only [Cls.sat, List.any_map, List.any_eq_true, List.mem_range]
    exact ⟨_, hg.1, by simp [assignOf, hi']⟩
  · simp only [Cls.sat, List.any_map, List.any_eq_true, List.mem_range]
    exact ⟨_, hg.2, by simp [assignOf, hi']⟩

theorem sat_gateClauses (d : Circuit) (hwf : d.WellFormed) :
    ∀ c ∈ gateClauses d.inputs d.size, c.sat (assignOf d) = true := by
  intro c hc
  simp only [gateClauses, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨i, hi, ⟨x, t⟩, hxt, j, _, j', _, p, _, q, _, hc⟩ := hc
  have hi' : i < d.gates.length := hi
  have hx : x.size = d.inputs :=
    size_of_mem_allInputs (List.mem_of_getElem? (mem_rows hxt))
  have hg := (read_foldl_step_gate d.gates x (by simpa [hx] using hwf.1) hi').1
  rw [hx] at hg
  have hv := fun w => val_assign d hxt w
  simp only [wires] at hv
  rcases hc with rfl | rfl <;>
    simp only [Cls.sat, List.any_cons, List.any_nil, Bool.or_false, hv, hg] <;>
    simp only [assignOf, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some] <;>
    by_cases h1 : d.gates[i].a = j <;> by_cases h2 : d.gates[i].b = j' <;>
    simp [h1, h2] <;>
    (subst h1; subst h2;
     cases hp : read (List.foldl step x d.gates) d.gates[i].a <;>
     cases hq : read (List.foldl step x d.gates) d.gates[i].b <;>
     cases p <;> cases q <;> simp)

theorem length_head_table_le (d : Circuit) :
    (d.table.head?.getD []).length ≤ d.outs.length := by
  simp only [table]
  cases allInputs d.inputs with
  | nil => simp
  | cons x xs => simp [eval]

theorem sat_outClauses (d : Circuit) (hwf : d.WellFormed) :
    ∀ c ∈ outClauses d.inputs d.size d.table, c.sat (assignOf d) = true := by
  intro c hc
  simp only [outClauses, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.mem_map] at hc
  obtain ⟨h, hh, hc⟩ := hc
  have hh' : h < d.outs.length := Nat.lt_of_lt_of_le hh (length_head_table_le d)
  have hout : d.outs[h] < d.inputs + d.size := by
    have := hwf.2
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this _ (List.getElem_mem hh')
  rcases hc with rfl | ⟨⟨x, t⟩, hxt, j, _, rfl⟩
  · simp only [Cls.sat, List.any_map, List.any_eq_true, List.mem_range]
    exact ⟨_, hout, by simp [assignOf, hh']⟩
  · have hrow : d.table.getD t [] = d.eval x := by
      simp [table, List.getD, mem_rows hxt]
    simp only [Cls.sat, List.any_cons, List.any_nil, Bool.or_false, val_assign d hxt, hrow]
    by_cases hj : d.outs[h] = j
    · subst hj
      simp [assignOf, hh', eval]
    · simp [assignOf, hh', hj]

/-- A well-formed circuit satisfies the encoding of its own table at its own
size. -/
theorem encode_sat (d : Circuit) (hwf : d.WellFormed) :
    ∀ c ∈ encode d.inputs d.size d.table, c.sat (assignOf d) = true := by
  intro c hc
  simp only [encode, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact sat_inputClauses d c hc
  · exact sat_selClauses d hwf c hc
  · exact sat_gateClauses d hwf c hc
  · exact sat_outClauses d hwf c hc

end Circuit

end CircuitLean
