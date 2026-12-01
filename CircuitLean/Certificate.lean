/-
Copyright (c) 2026 Keith Adler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CircuitLean.EncodeFast
import CircuitLean.Fold
import Std.Sat.CNF
import Std.Tactic.BVDecide.Reflect

/-!
# From checked refutations to minimality

`cnf n k tgt` turns the clauses of `encode` into a numbered CNF formula that a
SAT solver can read. A solver's refutation of that formula, in LRAT format, is
checked by the verified checker that ships with Lean
(`Std.Tactic.BVDecide.Reflect.verifyCert`).

`isMinimal_of_checkCerts` is the result: if a circuit `c` comes with one
checked refutation for every size below its own, then `c` is minimal.
-/

namespace CircuitLean

open Std.Sat Std.Tactic.BVDecide

/-- Wire indices in a variable are below the bound `B`. -/
def Var.ok (B : Nat) : Var → Bool
  | .selA _ j => j < B
  | .selB _ j => j < B
  | .op _ _ _ => true
  | .val j _ => j < B
  | .out _ j => j < B

/-- Number the variables. Injective on variables that pass `Var.ok B`. -/
def Var.num (B : Nat) : Var → Nat
  | .selA i j => 5 * (i * B + j)
  | .selB i j => 5 * (i * B + j) + 1
  | .op i p q => 5 * (4 * i + 2 * p.toNat + q.toNat) + 2
  | .val j t => 5 * (t * B + j) + 3
  | .out h j => 5 * (h * B + j) + 4

theorem pair_inj {B i j i' j' : Nat} (hj : j < B) (hj' : j' < B)
    (h : i * B + j = i' * B + j') : i = i' ∧ j = j' := by
  have hB : 0 < B := by omega
  have h1 : (i * B + j) / B = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i' * B + j') / B = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj', Nat.zero_add]
  have hi : i = i' := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

theorem Var.num_inj {B : Nat} {v w : Var} (hv : v.ok B = true) (hw : w.ok B = true)
    (h : v.num B = w.num B) : v = w := by
  cases v <;> cases w <;> simp only [Var.num, Var.ok, decide_eq_true_eq] at h hv hw <;>
    try omega
  case selA.selA i j i' j' =>
    have h' : i * B + j = i' * B + j' := by omega
    obtain ⟨rfl, rfl⟩ := pair_inj hv hw h'; rfl
  case selB.selB i j i' j' =>
    have h' : i * B + j = i' * B + j' := by omega
    obtain ⟨rfl, rfl⟩ := pair_inj hv hw h'; rfl
  case val.val j t j' t' =>
    have h' : t * B + j = t' * B + j' := by omega
    obtain ⟨rfl, rfl⟩ := pair_inj hv hw h'; rfl
  case out.out i j i' j' =>
    have h' : i * B + j = i' * B + j' := by omega
    obtain ⟨rfl, rfl⟩ := pair_inj hv hw h'; rfl
  case op.op i p q i' p' q' =>
    cases p <;> cases q <;> cases p' <;> cases q' <;>
      simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
      first
        | omega
        | (have hi : i = i' := by omega
           subst hi; rfl)

/-- Package clauses as a formula of Lean's standard CNF type. -/
def toStd (cs : List Cls) : CNF Var :=
  ⟨(cs.map CNF.Clause.ofLiterals).toArray⟩

theorem eval_toStd (a : Var → Bool) (cs : List Cls) :
    (toStd cs).eval a = cs.all (Cls.sat a) := by
  simp only [toStd, CNF.eval, List.all_toArray, List.all_map]
  congr 1
  funext c
  simp [CNF.Clause.eval, Cls.sat, CNF.Clause.literals_ofLiterals]

theorem varMem_toStd {v : Var} {cs : List Cls} (h : CNF.VarMem v (toStd cs)) :
    ∃ c ∈ cs, ∃ b, (v, b) ∈ c := by
  obtain ⟨c, hc, hv⟩ := h
  simp only [toStd, List.mem_toArray, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [CNF.Clause.VarMem_iff_exists_mem_literals, CNF.Clause.literals_ofLiterals] at hv
  exact ⟨c', hc', hv⟩

/-- Number a list of clauses for the solver. Clauses mentioning a wire index
of `B` or more are dropped; the encodings produce none, and dropping clauses
can only make the formula easier to satisfy. -/
def cnfOf (B : Nat) (cs : List Cls) : CNF Nat :=
  (toStd (cs.filter fun c => c.all fun l => l.1.ok B)).relabel (Var.num B)

/-- An unsatisfiable numbered formula has no assignment satisfying every
clause it was built from. -/
theorem false_of_unsat_cnfOf {B : Nat} {cs : List Cls} (h : (cnfOf B cs).Unsat)
    (a : Var → Bool) (hall : ∀ c ∈ cs, c.sat a = true) : False := by
  rw [cnfOf, CNF.unsat_relabel_iff] at h
  · have := h a
    rw [eval_toStd] at this
    have hall' : (cs.filter fun c => c.all fun l => l.1.ok B).all (Cls.sat a) = true := by
      rw [List.all_eq_true]
      intro c hc
      exact hall c (List.mem_filter.mp hc).1
    rw [hall'] at this
    exact absurd this (by decide)
  · intro v w hv hw
    obtain ⟨c, hc, b, hb⟩ := varMem_toStd hv
    obtain ⟨c', hc', b', hb'⟩ := varMem_toStd hw
    have h1 := List.all_eq_true.mp (List.mem_filter.mp hc).2 _ hb
    have h2 := List.all_eq_true.mp (List.mem_filter.mp hc').2 _ hb'
    exact Var.num_inj (by simpa using h1) (by simpa using h2)

/-- The plain formula for "`k` gates, `n` inputs, table `tgt`". -/
def cnf (n k : Nat) (tgt : List (List Bool)) : CNF Nat :=
  cnfOf (n + k + 1) (encode n k tgt)

/-- The same question restricted to sorted, ordered circuits. Much faster to
refute, and equivalent when there are at least two inputs. -/
def cnfFast (n k : Nat) (tgt : List (List Bool)) : CNF Nat :=
  cnfOf (n + k + 1) (encodeFast n k tgt)

/-- If the plain formula is unsatisfiable, no well-formed circuit with `n`
inputs and `k` gates has truth table `tgt`. -/
theorem no_circuit_of_unsat {n k : Nat} {tgt : List (List Bool)}
    (h : (cnf n k tgt).Unsat) (d : Circuit) (hwf : d.WellFormed)
    (hn : d.inputs = n) (hk : d.size = k) : d.table ≠ tgt := by
  rintro rfl
  subst hn hk
  exact false_of_unsat_cnfOf h (assignOf d) (d.encode_sat hwf)

/-- If the restricted formula is unsatisfiable and there are at least two
inputs, no well-formed circuit at all with `n` inputs and `k` gates has truth
table `tgt`: any such circuit could be sorted and ordered. -/
theorem no_circuit_of_unsat_fast {n k : Nat} {tgt : List (List Bool)}
    (h : (cnfFast n k tgt).Unsat) (h2 : 2 ≤ n) (d : Circuit) (hwf : d.WellFormed)
    (hn : d.inputs = n) (hk : d.size = k) : d.table ≠ tgt := by
  rintro rfl
  subst hn hk
  obtain ⟨e, ewf, es, eo, ein, elen, etab⟩ :=
    Circuit.exists_ordered _ d.norm rfl (Circuit.wellFormed_norm hwf h2)
      d.sorted_norm h2
  have hsize : e.size = d.size := by
    simpa [Circuit.size, Circuit.norm] using elen
  have hin : e.inputs = d.inputs := ein
  have htab : e.table = d.table := etab.trans d.table_norm
  have := e.encodeFast_sat ewf es eo
  rw [hsize, hin, htab] at this
  exact false_of_unsat_cnfOf h (assignOf e) this

/-- One refutation of the plain formula per size `0, 1, …, c.size - 1`, each
accepted by Lean's LRAT checker. -/
def checkCerts (c : Circuit) (certs : List String) : Bool :=
  certs.length == c.size &&
    (List.range c.size).all fun k =>
      Reflect.verifyCert (cnf c.inputs k c.table) (certs.getD k "")

/-- As `checkCerts`, for the restricted formula. Needs two or more inputs. -/
def checkCertsFast (c : Circuit) (certs : List String) : Bool :=
  decide (2 ≤ c.inputs) && certs.length == c.size &&
    (List.range c.size).all fun k =>
      Reflect.verifyCert (cnfFast c.inputs k c.table) (certs.getD k "")

/-- A circuit with a checked refutation for every smaller size is minimal. -/
theorem isMinimal_of_checkCerts {c : Circuit} {certs : List String}
    (h : checkCerts c certs = true) : c.IsMinimal := by
  intro d hwf heq
  apply Nat.le_of_not_lt
  intro hlt
  simp only [checkCerts, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hu := Reflect.verifyCert_correct _ _ (h.2 d.size hlt)
  exact no_circuit_of_unsat hu d hwf heq.1.symm rfl heq.2.symm

/-- A circuit with a checked refutation of the restricted formula for every
smaller size is minimal among all well-formed circuits. -/
theorem isMinimal_of_checkCertsFast {c : Circuit} {certs : List String}
    (h : checkCertsFast c certs = true) : c.IsMinimal := by
  intro d hwf heq
  apply Nat.le_of_not_lt
  intro hlt
  simp only [checkCertsFast, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have hu := Reflect.verifyCert_correct _ _ (h.2 d.size hlt)
  exact no_circuit_of_unsat_fast hu h.1.1 d hwf heq.1.symm rfl heq.2.symm

end CircuitLean
