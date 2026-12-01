# Design notes

## Why straight-line programs

A circuit could be encoded as a tree, a graph with explicit edges, or a list
of gates in order. This library uses the last one.

- A tree is a formula, not a circuit: a shared sub-result has to be written
  out again at every use, so size means something different.
- A graph with explicit edges needs separate acyclicity and ordering
  conditions before it can even be evaluated.
- A gate list is already in evaluation order. Gate `i` writes wire
  `inputs + i`, and reading only earlier wires is a simple check.

## Why truth tables for operations

`Op` stores the four outputs of a two-input operation as four `Bool` fields
instead of a function `Bool → Bool → Bool`. That gives decidable equality,
a finite list `Op.all` of all 16 operations, and evaluation that reduces in
the kernel without any axioms.

## Why wires are plain `Nat`

Wire indices are natural numbers, not `Fin`, and well-formedness is a
separate decidable predicate. Circuits are then ordinary data that is easy
to write by hand, print, and generate from other tools. A wire that does
not exist reads as `false`; `WellFormed` rules that case out.

## Why equivalence compares truth tables

`Equiv c d` compares the outputs on all `2 ^ inputs` assignments, in a fixed
order. This is decidable and reduces in the kernel, which is what lets
`decide` close goals about concrete circuits. The cost is exponential in the
number of inputs, which is fine for the small circuits this library is
about.

## Conventions

- Size counts every gate, including gates whose result is never used.
- A negation is a gate (`Op.notL` ignores its second argument).
- Multi-output circuits list their output wires in `outs`; the same wire
  may appear more than once.

## The SAT encoding

The formula for "`k` gates compute this table" has five kinds of variable:
which wire each gate reads first and second, each gate's four truth-table
entries, the value of every wire on every input row, and which wire each
output is.

Only one direction is proved: a real circuit yields a satisfying
assignment. That is the direction a lower bound needs. The other direction
is never used as a proof step, because when the solver says "satisfiable"
the circuit it found is checked directly by evaluation.

Input wires are ordinary variables pinned by one-literal clauses, not
constants folded into the other clauses. The formula is slightly larger and
the proof is much shorter.

When the clauses are numbered for the solver, any clause that mentions an
out-of-range wire is dropped. The encoding produces none, so this changes
nothing in practice; it means the numbering only has to be proved injective
on in-range variables, and a mistake could only make the formula easier to
satisfy, never produce a false proof.

## Restricting the search to canonical circuits

A circuit with `k` gates can be written in a huge number of equivalent
ways: swap the two arguments of any gate, or reorder gates that do not
depend on each other. Left alone, the solver has to refute every one of
them. Two rules remove most of that:

- **Sorted:** each gate reads its lower-numbered wire first. A gate that
  reads the same wire twice is rewritten to read a second wire and ignore
  it, which is why two inputs are needed.
- **Ordered:** if gate `i + 1` does not read gate `i`, then its key (second
  wire, then first wire) is not smaller than the key of gate `i`.

Each rule is only used after proving that it loses nothing. Sorting is a
gate-by-gate rewrite that leaves every wire value unchanged. For ordering,
`Circuit.swapAt` exchanges two neighbouring gates and renames later
references; `Circuit.exists_ordered` repeats that until no pair is out of
order. It terminates because each exchange lowers the list of keys in
lexicographic order.

Other common rules (every gate is used, no two wires compute the same
function, no trivial operations) were measured and left out. On the cases
tried they changed the running time very little, and each would need its
own proof.

The equivalence proofs go through one lemma, `wires_eq_of_sim`: to show a
rewritten circuit computes the same wires up to renaming, check one
equation per gate.
