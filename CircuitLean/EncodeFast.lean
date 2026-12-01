/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Order

/-!
# The restricted encoding

`encodeFast` adds two families of clauses to `encode`:

* `sortClauses`: every gate reads a lower-numbered wire first;
* `orderClauses`: when gate `i + 1` does not read gate `i`, its key is not
  below the key of gate `i`.

`encodeFast_sat` shows a sorted, ordered circuit satisfies them. Together
with `Circuit.sorted_norm` and `Circuit.exists_ordered`, which say every
circuit with two or more inputs can be put in that form, an unsatisfiable
restricted formula still rules out every circuit.
-/

namespace CircuitLean

/-- No gate reads wires `j`, `j'` with `j ≥ j'`. -/
def sortClauses (n k : Nat) : List Cls :=
  (List.range k).flatMap fun i => (List.range (n + i)).flatMap fun j =>
    ((List.range (n + i)).filter fun j' => !decide (j < j')).map fun j' =>
      [(Var.selA i j, false), (Var.selB i j', false)]

/-- Gate `i` reading `(a, b)` and gate `i + 1` reading `(a2, b2)`, both below
gate `i`'s own wire, is forbidden when the second key is smaller. -/
def orderClauses (n k : Nat) : List Cls :=
  (List.range (k - 1)).flatMap fun i =>
  (List.range (n + i)).flatMap fun a => (List.range (n + i)).flatMap fun b =>
  (List.range (n + i)).flatMap fun a2 =>
    ((List.range (n + i)).filter fun b2 =>
        decide (b2 * (n + k) + a2 < b * (n + k) + a)).map fun b2 =>
      [(Var.selA i a, false), (Var.selB i b, false),
       (Var.selA (i + 1) a2, false), (Var.selB (i + 1) b2, false)]

/-- The restricted encoding. -/
def encodeFast (n k : Nat) (tgt : List (List Bool)) : List Cls :=
  encode n k tgt ++ sortClauses n k ++ orderClauses n k

namespace Circuit

theorem sat_sortClauses (d : Circuit) (hs : d.Sorted) :
    ∀ c ∈ sortClauses d.inputs d.size, c.sat (assignOf d) = true := by
  intro c hc
  simp only [sortClauses, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨i, hi, j, _, j', ⟨_, hjj⟩, rfl⟩ := hc
  have hi' : i < d.gates.length := hi
  have hab := hs _ (List.getElem_mem hi')
  simp only [Cls.sat, List.any_cons, List.any_nil, Bool.or_false, assignOf,
    List.getElem?_eq_getElem hi', Option.map_some]
  by_cases h1 : d.gates[i].a = j <;> by_cases h2 : d.gates[i].b = j' <;>
    simp [h1, h2]
  omega

theorem sat_orderClauses (d : Circuit) (ho : d.Ordered) :
    ∀ c ∈ orderClauses d.inputs d.size, c.sat (assignOf d) = true := by
  intro c hc
  simp only [orderClauses, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨i, hi, a, _, b, _, a2, _, b2, ⟨hb2, hkey⟩, rfl⟩ := hc
  have hi1 : i + 1 < d.gates.length := by simp only [size] at hi; omega
  have hi0 : i < d.gates.length := by omega
  simp only [Cls.sat, List.any_cons, List.any_nil, Bool.or_false, assignOf,
    List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1, Option.map_some]
  by_cases h1 : d.gates[i].a = a <;> by_cases h2 : d.gates[i].b = b <;>
    by_cases h3 : d.gates[i + 1].a = a2 <;> by_cases h4 : d.gates[i + 1].b = b2 <;>
    simp [h1, h2, h3, h4] <;>
    (subst h1 h2 h3 h4
     have := ho i hi1 (by omega)
     simp only [key, size] at this hkey
     omega)

/-- A well-formed, sorted, ordered circuit satisfies the restricted encoding
of its own table at its own size. -/
theorem encodeFast_sat (d : Circuit) (hwf : d.WellFormed) (hs : d.Sorted)
    (ho : d.Ordered) :
    ∀ c ∈ encodeFast d.inputs d.size d.table, c.sat (assignOf d) = true := by
  intro c hc
  simp only [encodeFast, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact d.encode_sat hwf c hc
  · exact d.sat_sortClauses hs c hc
  · exact d.sat_orderClauses ho c hc

end Circuit

end CircuitLean
