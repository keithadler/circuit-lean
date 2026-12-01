/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Basic

/-!
# Equivalence, folding, and minimality

* `Circuit.Equiv c d`: the two circuits compute the same function.
* `Circuit.FoldsTo c d`: `d` computes the same function with no more gates.
* `Circuit.IsMinimal c`: no well-formed circuit computing the same function
  is smaller.

`Equiv` and `FoldsTo` are decidable. `IsMinimal` quantifies over all circuits,
so it needs a proof.
-/

namespace CircuitLean.Circuit

/-- Two circuits are equivalent when they have the same number of inputs and
the same truth table. -/
def Equiv (c d : Circuit) : Prop :=
  c.inputs = d.inputs ∧ c.table = d.table

instance (c d : Circuit) : Decidable (Equiv c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem Equiv.refl (c : Circuit) : Equiv c c := ⟨rfl, rfl⟩

theorem Equiv.symm {c d : Circuit} (h : Equiv c d) : Equiv d c :=
  ⟨h.1.symm, h.2.symm⟩

theorem Equiv.trans {c d e : Circuit} (h₁ : Equiv c d) (h₂ : Equiv d e) :
    Equiv c e :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- `c` folds to `d`: `d` is well formed, computes the same function, and uses
no more gates. -/
def FoldsTo (c d : Circuit) : Prop :=
  d.WellFormed ∧ Equiv c d ∧ d.size ≤ c.size

instance (c d : Circuit) : Decidable (FoldsTo c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem FoldsTo.refl {c : Circuit} (h : c.WellFormed) : FoldsTo c c :=
  ⟨h, Equiv.refl c, Nat.le_refl _⟩

theorem FoldsTo.trans {c d e : Circuit} (h₁ : FoldsTo c d) (h₂ : FoldsTo d e) :
    FoldsTo c e :=
  ⟨h₂.1, h₁.2.1.trans h₂.2.1, Nat.le_trans h₂.2.2 h₁.2.2⟩

/-- `c` is minimal: every well-formed circuit computing the same function has
at least as many gates. -/
def IsMinimal (c : Circuit) : Prop :=
  ∀ d : Circuit, d.WellFormed → Equiv c d → c.size ≤ d.size

/-- A fold of a minimal circuit has exactly the same size. -/
theorem IsMinimal.size_eq_of_foldsTo {c d : Circuit} (hc : c.IsMinimal)
    (h : FoldsTo c d) : d.size = c.size :=
  Nat.le_antisymm h.2.2 (hc d h.1 h.2.1)

/-- Minimality transfers along equivalence to circuits of the same size. -/
theorem IsMinimal.of_equiv {c d : Circuit} (hc : c.IsMinimal)
    (h : Equiv c d) (hs : d.size = c.size) : d.IsMinimal := by
  intro e he hde
  rw [hs]
  exact hc e he (h.trans hde)

/-- A circuit with no gates is minimal. -/
theorem isMinimal_of_size_eq_zero {c : Circuit} (h : c.size = 0) :
    c.IsMinimal := by
  intro d _ _
  rw [h]
  exact Nat.zero_le _

end CircuitLean.Circuit
