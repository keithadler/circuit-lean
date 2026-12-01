# circuit-lean

Boolean circuits in Lean 4: a small, dependency-free library for defining
circuits, evaluating them, and proving that one circuit can be replaced by a
smaller one that computes the same function.

Every claim about a concrete circuit is checked by the Lean kernel. There is
no Mathlib dependency and no `native_decide`; a clean build takes a few
seconds.

## What is in it

| File | Contents |
| --- | --- |
| [`CircuitLean/Basic.lean`](CircuitLean/Basic.lean) | `Op`, `Gate`, `Circuit`, evaluation, size, well-formedness, truth tables |
| [`CircuitLean/Fold.lean`](CircuitLean/Fold.lean) | `Equiv`, `FoldsTo`, `IsMinimal` and their basic theory |
| [`CircuitLean/Examples.lean`](CircuitLean/Examples.lean) | XOR from NANDs, a 7-gate full adder folded to 5 gates |

## The model

A circuit is a straight-line program. It has `inputs` input wires numbered
from `0`, and a list of gates. Each gate applies one of the 16 two-input
Boolean operations to two earlier wires and defines one new wire. Any wire
can be read any number of times, and a list of output wires says which
values the circuit returns.

```lean
structure Gate where
  op : Op      -- truth table of a two-input operation
  a : Nat      -- first wire read
  b : Nat      -- second wire read

structure Circuit where
  inputs : Nat
  gates : List Gate
  outs : List Nat
```

The size of a circuit is its number of gates.

## Folding

`FoldsTo c d` says that `d` is well formed, computes the same function as
`c`, and uses no more gates. It is decidable, so for concrete circuits the
proof is one word:

```lean
example : FoldsTo fullAdderNaive fullAdder := by decide
```

`IsMinimal c` says that no well-formed circuit computing the same function
is smaller than `c`. It quantifies over all circuits, so it is a real
theorem to prove each time rather than a computation.

See [docs/design.md](docs/design.md) for why the definitions look the way
they do.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```bash
lake build
```

The Lean version is pinned in [`lean-toolchain`](lean-toolchain).

## License

Apache 2.0. See [LICENSE](LICENSE).
