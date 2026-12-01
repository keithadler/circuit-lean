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
