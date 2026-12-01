/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Basic

/-!
# How wires behave

Facts about evaluation used by the SAT encoding: running gates never changes
an existing wire, and in a well-formed circuit each gate wire holds the gate's
operation applied to the two wires it reads.
-/

namespace CircuitLean.Circuit

theorem read_push_lt (ws : Array Bool) (v : Bool) {j : Nat} (h : j < ws.size) :
    read (ws.push v) j = read ws j := by
  simp [read, Array.getElem?_push, Nat.ne_of_lt h]

theorem read_push_size (ws : Array Bool) (v : Bool) :
    read (ws.push v) ws.size = v := by
  simp [read]

theorem size_foldl_step (gs : List Gate) (ws : Array Bool) :
    (gs.foldl step ws).size = ws.size + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, step]; omega

/-- Running more gates never changes a wire that already exists. -/
theorem read_foldl_step_lt (gs : List Gate) (ws : Array Bool) {j : Nat}
    (h : j < ws.size) : read (gs.foldl step ws) j = read ws j := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih (step ws g) (by simp [step]; omega)]
    exact read_push_lt ws _ h

/-- In a well-formed gate list, gate `i` writes its operation applied to the
final values of the two wires it reads. -/
theorem read_foldl_step_gate (gs : List Gate) (ws : Array Bool)
    (hok : gatesOk ws.size gs = true) {i : Nat} (hi : i < gs.length) :
    read (gs.foldl step ws) (ws.size + i) =
      gs[i].op.apply (read (gs.foldl step ws) gs[i].a)
        (read (gs.foldl step ws) gs[i].b) ∧
      gs[i].a < ws.size + i ∧ gs[i].b < ws.size + i := by
  induction gs generalizing ws i with
  | nil => simp at hi
  | cons g gs ih =>
    simp only [gatesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ha, hb⟩, hrest⟩ := hok
    have hsz : (step ws g).size = ws.size + 1 := by simp [step]
    cases i with
    | zero =>
      simp only [List.foldl_cons, Nat.add_zero, List.getElem_cons_zero]
      refine ⟨?_, ha, hb⟩
      rw [read_foldl_step_lt gs (step ws g) (by omega),
        read_foldl_step_lt gs (step ws g) (by omega),
        read_foldl_step_lt gs (step ws g) (by omega)]
      rw [show read (step ws g) g.a = read ws g.a from read_push_lt ws _ ha,
        show read (step ws g) g.b = read ws g.b from read_push_lt ws _ hb]
      exact read_push_size ws _
    | succ i =>
      have hi' : i < gs.length := by simpa using hi
      have := ih (step ws g) (by rw [hsz]; exact hrest) hi'
      rw [hsz] at this
      simp only [List.foldl_cons, List.getElem_cons_succ]
      rw [show ws.size + (i + 1) = ws.size + 1 + i by omega]
      exact this

end CircuitLean.Circuit
