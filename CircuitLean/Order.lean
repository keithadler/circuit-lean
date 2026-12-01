/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Normalize

/-!
# Canonical gate order

Two neighbouring gates can be exchanged when the second does not read the
first. `exists_ordered` shows that exchanging until no pair is out of order
always terminates, so every sorted circuit has an equivalent `Ordered` one of
the same size: whenever gate `i + 1` does not read gate `i`, its key is at
least the key of gate `i`.

Termination: each exchange lowers the list of keys in lexicographic order,
measured as a number written in base `W * W`.
-/

namespace CircuitLean

/-- Exchange `p` and `p + 1`. -/
def tau (p j : Nat) : Nat := if j = p then p + 1 else if j = p + 1 then p else j

theorem tau_of_lt {p j : Nat} (h : j < p) : tau p j = j := by
  unfold tau; (repeat' split) <;> omega

theorem tau_tau (p j : Nat) : tau p (tau p j) = j := by
  unfold tau; (repeat' split) <;> omega

theorem tau_add (n i i' : Nat) : tau (n + i) (n + i') = n + tau i i' := by
  unfold tau; (repeat' split) <;> omega

theorem tau_lt_of {p j N : Nat} (h : j < N) (hp : p + 1 < N) : tau p j < N := by
  unfold tau; (repeat' split) <;> omega

theorem tau_self (p : Nat) : tau p p = p + 1 := by simp [tau]

theorem tau_succ (p : Nat) : tau p (p + 1) = p := by simp [tau]

theorem tau_of_gt {p j : Nat} (h : p + 1 < j) : tau p j = j := by
  unfold tau; (repeat' split) <;> omega

/-- A wire read by the gate now at position `i'` is still an earlier wire
after renaming. -/
theorem tau_read_lt {n i i' a : Nat} (h : a < n + tau i i')
    (hne : i' = i → a < n + i) : tau (n + i) a < n + i' := by
  by_cases h1 : i' = i
  · subst h1
    rw [tau_of_lt (hne rfl)]; exact hne rfl
  · by_cases h2 : i' = i + 1
    · subst h2
      rw [tau_succ] at h
      rw [tau_of_lt h]; omega
    · by_cases h3 : i' < i
      · rw [tau_of_lt h3] at h
        rw [tau_of_lt (by omega)]; exact h
      · rw [tau_of_gt (by omega)] at h
        exact tau_lt_of h (by omega)

/-- The sort key of a gate: second wire first, then first wire. -/
def key (W : Nat) (g : Gate) : Nat := g.b * W + g.a

/-- Read a list of digits as a number in base `M`, starting from `acc`. -/
def radix (M : Nat) (l : List Nat) (acc : Nat) : Nat :=
  l.foldl (fun acc x => acc * M + x) acc

theorem radix_lt_of_acc_lt {M : Nat} : ∀ (l1 l2 : List Nat) (acc1 acc2 : Nat),
    l1.length = l2.length → (∀ x ∈ l1, x < M) → acc1 < acc2 →
    radix M l1 acc1 < radix M l2 acc2
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | x :: l1, y :: l2, acc1, acc2, hl, hM, h => by
    simp only [radix, List.foldl_cons]
    apply radix_lt_of_acc_lt l1 l2 _ _ (by simpa using hl)
      (fun z hz => hM z (List.mem_cons_of_mem _ hz))
    have hx : x < M := hM x List.mem_cons_self
    have : (acc1 + 1) * M ≤ acc2 * M := Nat.mul_le_mul_right M h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Lists that agree before position `i` and differ there compare as their
entries at `i` do. -/
theorem radix_lt {M : Nat} : ∀ (i : Nat) (l1 l2 : List Nat) (acc : Nat),
    l1.length = l2.length → (∀ x ∈ l1, x < M) →
    (∀ i', i' < i → l1[i']? = l2[i']?) →
    (∃ a b, l1[i]? = some a ∧ l2[i]? = some b ∧ a < b) →
    radix M l1 acc < radix M l2 acc
  | _, [], _, _, _, _, _, ⟨_, _, h, _⟩ => by simp at h
  | _, _ :: _, [], _, hl, _, _, _ => by simp at hl
  | 0, x :: l1, y :: l2, acc, hl, hM, _, ⟨a, b, ha, hb, hab⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha hb
    simp only [radix, List.foldl_cons]
    exact radix_lt_of_acc_lt l1 l2 _ _ (by simpa using hl)
      (fun z hz => hM z (List.mem_cons_of_mem _ hz)) (by omega)
  | i + 1, x :: l1, y :: l2, acc, hl, hM, hpre, ⟨a, b, ha, hb, hab⟩ => by
    have hxy : x = y := by simpa using hpre 0 (by omega)
    subst hxy
    simp only [radix, List.foldl_cons]
    exact radix_lt i l1 l2 _ (by simpa using hl)
      (fun z hz => hM z (List.mem_cons_of_mem _ hz))
      (fun i' hi' => by simpa using hpre (i' + 1) (by omega))
      ⟨a, b, by simpa using ha, by simpa using hb, hab⟩

/-- The termination measure: the keys of the gates, read as one number. -/
def mu (W : Nat) (gs : List Gate) : Nat := radix (W * W) (gs.map (key W)) 0

namespace Circuit

/-- Exchange gates `i` and `i + 1`, renaming every later reference. -/
def swapAt (c : Circuit) (i : Nat) : Circuit where
  inputs := c.inputs
  gates := (List.range c.gates.length).map fun i' =>
    let g := c.gates.getD (tau i i') ⟨.and, 0, 1⟩
    Gate.norm ⟨g.op, tau (c.inputs + i) g.a, tau (c.inputs + i) g.b⟩
  outs := c.outs.map (tau (c.inputs + i))

/-- Whenever gate `i + 1` does not read gate `i`, the keys do not decrease. -/
def Ordered (c : Circuit) : Prop :=
  ∀ i (h : i + 1 < c.gates.length), c.gates[i + 1].b < c.inputs + i →
    key (c.inputs + c.gates.length) c.gates[i] ≤
      key (c.inputs + c.gates.length) c.gates[i + 1]

@[simp] theorem length_swapAt (c : Circuit) (i : Nat) :
    (c.swapAt i).gates.length = c.gates.length := by simp [swapAt]

@[simp] theorem inputs_swapAt (c : Circuit) (i : Nat) :
    (c.swapAt i).inputs = c.inputs := rfl

theorem getElem_swapAt (c : Circuit) (i i' : Nat) (hi' : i' < (c.swapAt i).gates.length)
    (hj : tau i i' < c.gates.length) :
    (c.swapAt i).gates[i'] =
      Gate.norm ⟨c.gates[tau i i'].op, tau (c.inputs + i) c.gates[tau i i'].a,
        tau (c.inputs + i) c.gates[tau i i'].b⟩ := by
  simp [swapAt, hj]

section
set_option linter.unusedSectionVars false
variable {c : Circuit} {i : Nat} (hwf : c.WellFormed) (hs : c.Sorted)
  (h2 : 2 ≤ c.inputs) (hi : i + 1 < c.gates.length)
  (hb : c.gates[i + 1].b < c.inputs + i)
include hwf hs h2 hi hb

theorem wellFormed_swapAt : (c.swapAt i).WellFormed := by
  have hc := (gatesOk_iff _ _).mp hwf.1
  refine ⟨(gatesOk_iff _ _).mpr ?_, ?_⟩
  · intro i' hi'
    have hi'' : i' < c.gates.length := by simpa using hi'
    have hj : tau i i' < c.gates.length := tau_lt_of hi'' hi
    rw [getElem_swapAt c i i' hi' hj]
    obtain ⟨ha, hb'⟩ := hc (tau i i') hj
    have hab := hs _ (List.getElem_mem hj)
    refine Gate.norm_bound _ ?_ ?_ (by simp only [inputs_swapAt]; omega)
    · exact tau_read_lt ha (fun h => by subst h; simp only [tau_self] at hab ⊢; omega)
    · exact tau_read_lt hb' (fun h => by subst h; simp only [tau_self]; exact hb)
  · have h2' := hwf.2
    rw [List.all_eq_true] at h2' ⊢
    intro o ho
    simp only [swapAt, List.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    have : o' < c.inputs + c.size := of_decide_eq_true (h2' o' ho')
    exact decide_eq_true (by
      simp only [size, length_swapAt, inputs_swapAt] at this ⊢
      exact tau_lt_of this (by omega))

theorem read_wires_swapAt (x : Array Bool) (hx : x.size = c.inputs) (j : Nat)
    (hj : j < c.inputs + c.gates.length) :
    read ((c.swapAt i).wires x) j = read (c.wires x) (tau (c.inputs + i) j) := by
  have hwf' := wellFormed_swapAt hwf hs h2 hi hb
  refine wires_eq_of_sim c (c.swapAt i) hwf' rfl (tau (c.inputs + i))
    (fun j hj => tau_of_lt (by omega)) ?_ x hx j (by simpa [size] using hj)
  intro x hx i' hi'
  have hi'' : i' < c.gates.length := by simpa using hi'
  have hj : tau i i' < c.gates.length := tau_lt_of hi'' hi
  rw [getElem_swapAt c i i' hi' hj]
  have hn := Gate.norm_apply
    ⟨c.gates[tau i i'].op, tau (c.inputs + i) c.gates[tau i i'].a,
      tau (c.inputs + i) c.gates[tau i i'].b⟩
    (fun w => read (c.wires x) (tau (c.inputs + i) w))
  simp only [tau_tau] at hn
  rw [hn, tau_add]
  have := (read_foldl_step_gate c.gates x (by rw [hx]; exact hwf.1) hj).1
  rw [hx] at this
  exact this

theorem table_swapAt : (c.swapAt i).table = c.table := by
  apply table_eq_of_eval (c := c) (d := c.swapAt i) rfl
  intro x hx
  simp only [eval, swapAt, List.map_map]
  apply List.map_congr_left
  intro o ho
  have h2' := hwf.2
  rw [List.all_eq_true] at h2'
  have ho' : o < c.inputs + c.gates.length := of_decide_eq_true (h2' o ho)
  have := read_wires_swapAt hwf hs h2 hi hb x hx (tau (c.inputs + i) o)
    (tau_lt_of ho' (by omega))
  simp only [swapAt, tau_tau] at this
  exact this

omit hwf h2 hi hb hs in
theorem sorted_swapAt : (c.swapAt i).Sorted := by
  intro g hg
  simp only [swapAt, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  exact Gate.norm_lt _

/-- Gates before position `i` are untouched. -/
theorem getElem_swapAt_lt (i' : Nat) (hlt : i' < i) :
    (c.swapAt i).gates[i']'(by simp; omega) = c.gates[i']'(by omega) := by
  have hc := (gatesOk_iff _ _).mp hwf.1
  have hj : tau i i' < c.gates.length := by rw [tau_of_lt hlt]; omega
  rw [getElem_swapAt c i i' (by simp; omega) hj]
  simp only [tau_of_lt hlt]
  obtain ⟨ha, hb'⟩ := hc i' (by omega)
  have e1 : tau (c.inputs + i) (c.gates[i']'(by omega)).a = (c.gates[i']'(by omega)).a :=
    tau_of_lt (by omega)
  have e2 : tau (c.inputs + i) (c.gates[i']'(by omega)).b = (c.gates[i']'(by omega)).b :=
    tau_of_lt (by omega)
  simp only [e1, e2]
  exact Gate.norm_of_lt (hs _ (List.getElem_mem _))

/-- The gate now at position `i` is the old gate `i + 1`. -/
theorem getElem_swapAt_self :
    (c.swapAt i).gates[i]'(by simp; omega) = c.gates[i + 1] := by
  have hj : tau i i < c.gates.length := by rw [tau_self]; exact hi
  rw [getElem_swapAt c i i (by simp; omega) hj]
  simp only [tau_self]
  have hab := hs _ (List.getElem_mem hi)
  have e1 : tau (c.inputs + i) c.gates[i + 1].a = c.gates[i + 1].a := tau_of_lt (by omega)
  have e2 : tau (c.inputs + i) c.gates[i + 1].b = c.gates[i + 1].b := tau_of_lt hb
  simp only [e1, e2]
  exact Gate.norm_of_lt hab

theorem mu_swapAt_lt
    (hv : key (c.inputs + c.gates.length) c.gates[i + 1] <
      key (c.inputs + c.gates.length) c.gates[i]) :
    mu ((c.swapAt i).inputs + (c.swapAt i).gates.length) (c.swapAt i).gates <
      mu (c.inputs + c.gates.length) c.gates := by
  simp only [inputs_swapAt, length_swapAt, mu]
  have hwf' := wellFormed_swapAt hwf hs h2 hi hb
  apply radix_lt i
  · simp
  · intro k hk
    simp only [List.mem_map] at hk
    obtain ⟨g, hg, rfl⟩ := hk
    have hab := sorted_swapAt (c := c) (i := i) g hg
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hg
    have := ((gatesOk_iff _ _).mp hwf'.1 i' hi').2
    simp only [inputs_swapAt, length_swapAt] at this hi'
    simp only [key]
    have hle : ((c.swapAt i).gates[i'].b + 1) * (c.inputs + c.gates.length) ≤
        (c.inputs + c.gates.length) * (c.inputs + c.gates.length) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  · intro i' hi'
    have h1 : i' < (c.swapAt i).gates.length := by simp; omega
    have h3 : i' < c.gates.length := by omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h3,
      Option.map_some, getElem_swapAt_lt hwf hs h2 hi hb i' hi']
  · have h1 : i < (c.swapAt i).gates.length := by simp; omega
    have h3 : i < c.gates.length := by omega
    refine ⟨_, _, ?_, ?_, hv⟩
    · simp only [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
        getElem_swapAt_self hwf hs h2 hi hb]
    · simp only [List.getElem?_map, List.getElem?_eq_getElem h3, Option.map_some]

end

/-- Every sorted circuit has an equivalent sorted, ordered circuit of the same
size. -/
theorem exists_ordered : ∀ (m : Nat) (c : Circuit),
    mu (c.inputs + c.gates.length) c.gates = m → c.WellFormed → c.Sorted →
    2 ≤ c.inputs →
    ∃ d : Circuit, d.WellFormed ∧ d.Sorted ∧ d.Ordered ∧ d.inputs = c.inputs ∧
      d.gates.length = c.gates.length ∧ d.table = c.table := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro c hm hwf hs h2
    by_cases hO : c.Ordered
    · exact ⟨c, hwf, hs, hO, rfl, rfl, rfl⟩
    · simp only [Ordered, Classical.not_forall, Nat.not_le] at hO
      obtain ⟨i, hi, hb, hv⟩ := hO
      obtain ⟨d, h1, h3, h4, h5, h6, h7⟩ :=
        ih _ (hm ▸ mu_swapAt_lt hwf hs h2 hi hb hv) (c.swapAt i) rfl
          (wellFormed_swapAt hwf hs h2 hi hb) sorted_swapAt h2
      exact ⟨d, h1, h3, h4, h5, by simpa using h6,
        h7.trans (table_swapAt hwf hs h2 hi hb)⟩

end Circuit

end CircuitLean
