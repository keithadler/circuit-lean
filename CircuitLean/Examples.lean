/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.Fold

/-!
# Worked examples

Each `example` below is checked by the Lean kernel: the circuits are
evaluated on every input and compared.
-/

namespace CircuitLean.Examples

open Circuit

/-- XOR built from four NAND gates. Wires 0, 1 are the inputs. -/
def xorNand : Circuit where
  inputs := 2
  gates := [⟨.nand, 0, 1⟩, ⟨.nand, 0, 2⟩, ⟨.nand, 1, 2⟩, ⟨.nand, 3, 4⟩]
  outs := [5]

/-- XOR as a single gate. -/
def xorGate : Circuit where
  inputs := 2
  gates := [⟨.xor, 0, 1⟩]
  outs := [2]

example : xorNand.WellFormed := by decide
example : FoldsTo xorNand xorGate := by decide

/-- A full adder written naively: sum is `x ⊕ y ⊕ z`, carry is the majority
`(x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z)`. Seven gates. Outputs are `[sum, carry]`. -/
def fullAdderNaive : Circuit where
  inputs := 3
  gates :=
    [ ⟨.xor, 0, 1⟩,   -- 3: x ⊕ y
      ⟨.xor, 3, 2⟩,   -- 4: sum
      ⟨.and, 0, 1⟩,   -- 5: x ∧ y
      ⟨.and, 0, 2⟩,   -- 6: x ∧ z
      ⟨.and, 1, 2⟩,   -- 7: y ∧ z
      ⟨.or, 5, 6⟩,    -- 8
      ⟨.or, 8, 7⟩ ]   -- 9: carry
  outs := [4, 9]

/-- The standard five-gate full adder, which reuses `x ⊕ y` for the carry. -/
def fullAdder : Circuit where
  inputs := 3
  gates :=
    [ ⟨.xor, 0, 1⟩,   -- 3: x ⊕ y
      ⟨.xor, 3, 2⟩,   -- 4: sum
      ⟨.and, 0, 1⟩,   -- 5: x ∧ y
      ⟨.and, 3, 2⟩,   -- 6: (x ⊕ y) ∧ z
      ⟨.or, 5, 6⟩ ]   -- 7: carry
  outs := [4, 7]

example : FoldsTo fullAdderNaive fullAdder := by decide

/-- The full adder really adds: `x + y + z = sum + 2 * carry` on every input. -/
example : (allInputs 3).all (fun x =>
    match fullAdder.eval x with
    | [s, c] => (x.toList.map Bool.toNat).sum = s.toNat + 2 * c.toNat
    | _ => false) = true := by decide

end CircuitLean.Examples
