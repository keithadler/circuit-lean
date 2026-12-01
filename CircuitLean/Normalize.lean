/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Encode

/-!
# Sorted gates

Every circuit can be rewritten, gate by gate and without changing any wire
value, so that each gate reads a lower-numbered wire first: `g.a < g.b`.
This needs at least two input wires, so that a gate reading the same wire
twice has a second wire to name.

This file also has the tools later rewrites use: a description of
well-formedness by index, and `wires_eq_of_sim`, which shows two circuits
agree by checking one equation per gate.
-/

namespace CircuitLean

namespace Op

/-- Exchange the two arguments. -/
def swap (o : Op) : Op := ⟨o.f00, o.f10, o.f01, o.f11⟩

/-- Use the first argument for both. -/
def diag (o : Op) : Op := ⟨o.f00, o.f00, o.f11, o.f11⟩

theorem swap_apply (o : Op) (p q : Bool) : o.swap.apply p q = o.apply q p := by
  cases p <;> cases q <;> rfl

theorem diag_apply (o : Op) (p q : Bool) : o.diag.apply p q = o.apply p p := by
  cases p <;> cases q <;> rfl

end Op

/-- Rewrite a gate so that it reads a lower wire first. -/
def Gate.norm (g : Gate) : Gate :=
  if g.a < g.b then g
  else if g.b < g.a then ⟨g.op.swap, g.b, g.a⟩
  else if g.a = 0 then ⟨g.op.diag, 0, 1⟩
  else ⟨g.op.diag.swap, 0, g.a⟩

theorem Gate.norm_apply (g : Gate) (V : Nat → Bool) :
    g.norm.op.apply (V g.norm.a) (V g.norm.b) = g.op.apply (V g.a) (V g.b) := by
  unfold Gate.norm
  split
  · rfl
  · split
    · simp [Op.swap_apply]
    · have hab : g.b = g.a := by omega
      split
      · rename_i h0
        simp [Op.diag_apply, hab, h0]
      · simp [Op.swap_apply, Op.diag_apply, hab]

theorem Gate.norm_lt (g : Gate) : g.norm.a < g.norm.b := by
  unfold Gate.norm
  split
  · assumption
  · split
    · assumption
    · split
      · simp
      · simp; omega

theorem Gate.norm_bound (g : Gate) {N : Nat} (ha : g.a < N) (hb : g.b < N)
    (hN : 2 ≤ N) : g.norm.a < N ∧ g.norm.b < N := by
  unfold Gate.norm
  split
  · exact ⟨ha, hb⟩
  · split
    · exact ⟨hb, ha⟩
    · split
      · simp; omega
      · simp; omega

theorem Gate.norm_of_lt {g : Gate} (h : g.a < g.b) : g.norm = g := by
  simp [Gate.norm, h]

namespace Circuit

/-- Well-formedness of a gate list, gate by gate. -/
theorem gatesOk_iff (N : Nat) (gs : List Gate) :
    gatesOk N gs = true ↔
      ∀ i (hi : i < gs.length), gs[i].a < N + i ∧ gs[i].b < N + i := by
  induction gs generalizing N with
  | nil => simp [gatesOk]
  | cons g gs ih =>
    simp only [gatesOk, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩ i hi
      cases i with
      | zero => exact ⟨ha, hb⟩
      | succ i =>
        have := h i (by simpa using hi)
        simp only [List.getElem_cons_succ]
        omega
    · intro h
      refine ⟨h 0 (by simp), fun i hi => ?_⟩
      have := h (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at this
      omega

/-- Values that satisfy every gate equation are the circuit's wire values. -/
theorem read_eq_of_gate_eqs (gs : List Gate) (x : Array Bool)
    (hok : gatesOk x.size gs = true) (V : Nat → Bool)
    (hin : ∀ j, j < x.size → V j = read x j)
    (hg : ∀ i (hi : i < gs.length),
      V (x.size + i) = gs[i].op.apply (V gs[i].a) (V gs[i].b)) :
    ∀ j, j < x.size + gs.length → V j = read (gs.foldl step x) j := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    by_cases hlt : j < x.size
    · rw [hin j hlt, read_foldl_step_lt gs x hlt]
    · obtain ⟨i, rfl⟩ : ∃ i, j = x.size + i := ⟨j - x.size, by omega⟩
      have hi : i < gs.length := by omega
      obtain ⟨heq, ha, hb⟩ := read_foldl_step_gate gs x hok hi
      rw [hg i hi, heq, ih _ ha (by omega), ih _ hb (by omega)]

/-- Simulation: if every gate of `d`, read through a renaming `ρ` of wires,
satisfies its equation on the wire values of `c`, then `d`'s wires are `c`'s
wires renamed. -/
theorem wires_eq_of_sim (c d : Circuit) (hd : d.WellFormed)
    (hn : d.inputs = c.inputs) (ρ : Nat → Nat)
    (hρ : ∀ j, j < c.inputs → ρ j = j)
    (hg : ∀ x : Array Bool, x.size = c.inputs → ∀ i (hi : i < d.gates.length),
      read (c.wires x) (ρ (c.inputs + i)) =
        d.gates[i].op.apply (read (c.wires x) (ρ d.gates[i].a))
          (read (c.wires x) (ρ d.gates[i].b)))
    (x : Array Bool) (hx : x.size = c.inputs) :
    ∀ j, j < c.inputs + d.size → read (d.wires x) j = read (c.wires x) (ρ j) := by
  intro j hj
  have := read_eq_of_gate_eqs d.gates x (by rw [hx, ← hn]; exact hd.1)
    (fun j => read (c.wires x) (ρ j))
    (fun j hj => by
      show read (c.wires x) (ρ j) = read x j
      rw [hρ j (by omega)]
      exact read_foldl_step_lt _ _ hj)
    (fun i hi => by simpa [hx] using hg x hx i hi)
    j (by simpa [hx, size] using hj)
  exact this.symm

/-- Circuits with the same inputs that agree on every input have the same
truth table. -/
theorem table_eq_of_eval {c d : Circuit} (hn : d.inputs = c.inputs)
    (h : ∀ x : Array Bool, x.size = c.inputs → d.eval x = c.eval x) :
    d.table = c.table := by
  simp only [table, hn]
  exact List.map_congr_left fun x hx => h x (size_of_mem_allInputs hx)

/-- Every gate reads a lower-numbered wire first. -/
def Sorted (c : Circuit) : Prop := ∀ g ∈ c.gates, g.a < g.b

/-- Sort the arguments of every gate. -/
def norm (c : Circuit) : Circuit := { c with gates := c.gates.map Gate.norm }

theorem step_norm (ws : Array Bool) (g : Gate) : step ws g.norm = step ws g := by
  simp [step, g.norm_apply (read ws)]

theorem wires_norm (c : Circuit) (x : Array Bool) : c.norm.wires x = c.wires x := by
  simp only [wires, norm, List.foldl_map]
  congr 1
  funext ws g
  exact step_norm ws g

theorem table_norm (c : Circuit) : c.norm.table = c.table := by
  have h : ∀ x, c.norm.eval x = c.eval x := fun x => by
    simp only [eval, wires_norm]; rfl
  have hf : c.norm.eval = c.eval := funext h
  show List.map c.norm.eval (allInputs c.inputs) = _
  rw [hf]; rfl

theorem sorted_norm (c : Circuit) : c.norm.Sorted := by
  intro g hg
  simp only [norm, List.mem_map] at hg
  obtain ⟨g', _, rfl⟩ := hg
  exact g'.norm_lt

theorem wellFormed_norm {c : Circuit} (h : c.WellFormed) (h2 : 2 ≤ c.inputs) :
    c.norm.WellFormed := by
  refine ⟨?_, ?_⟩
  · have h1 := (gatesOk_iff _ _).mp h.1
    apply (gatesOk_iff _ _).mpr
    intro i hi
    simp only [norm, List.length_map] at hi
    simp only [norm, List.getElem_map]
    obtain ⟨ha, hb⟩ := h1 i hi
    exact Gate.norm_bound _ ha hb (by omega)
  · have h2' := h.2
    rw [List.all_eq_true] at h2' ⊢
    intro o ho
    have ho' : o < c.inputs + c.size := of_decide_eq_true (h2' o ho)
    exact decide_eq_true (by simpa [norm, size] using ho')

end Circuit

end CircuitLean
