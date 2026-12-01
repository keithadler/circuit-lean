# The `fold` command

```bash
lake exe fold NAME FILE
```

`fold` reads the circuit in `FILE`, tries sizes 0, 1, 2 and so on, and stops
at the first size for which an equivalent circuit exists. It writes:

- `certs/NAME.k.lrat`, the solver's refutation for each size `k` that is
  impossible;
- `CircuitLean/Certified/NAME.lean`, the circuit it found and the theorem
  `NAME_isMinimal`.

Run `lake build CircuitLean.Certified.NAME` to check the theorem. `NAME`
must be a valid Lean identifier.

## Circuit files

```text
# Full adder, written naively. Outputs: sum, carry.
inputs 3
xor 0 1     # wire 3
xor 3 2     # wire 4
and 0 1     # wire 5
and 0 2     # wire 6
and 1 2     # wire 7
or 5 6      # wire 8
or 8 7      # wire 9
outs 4 9
```

- `inputs N` declares wires `0` to `N - 1`.
- Each gate line defines the next wire. It names an operation and the two
  wires it reads; with one wire, that wire is used for both arguments.
- `outs` lists the output wires, in order.
- `#` starts a comment.

Operations: `and`, `or`, `xor`, `nand`, `nor`, `xnor`, `not` (negates its
first argument), or four bits giving the outputs on inputs 00, 01, 10, 11.
For example `0010` is "first and not second".

## What can go wrong

- **It gets slow.** Each extra gate multiplies the time and the proof size
  by roughly ten to twenty. On a laptop, refuting 5 gates over 4 inputs
  takes about two seconds and a 22 MB proof. Circuits with fewer than two
  inputs use the plain, slower search.
- **Proofs are large.** Refutations are trimmed before they are saved, but
  they are still text. Compress anything over a megabyte with `xz -9 -k`
  and list the raw file in `certs/.gitignore`, as `exactlyTwo4.5.lrat` is.
- **Lake does not notice a changed proof file.** If you rerun `fold` and
  the generated `.lean` file comes out identical, Lake reuses the old
  build. Delete `.lake/build/lib/lean/CircuitLean/Certified` to force the
  check to run again.
- **The result is not unique.** `fold` returns whichever smallest circuit
  the solver finds, and the gates may look unfamiliar: the solver uses all
  16 operations.
- **Exit code 1 with "did not decode".** The solver's answer is re-checked
  by evaluating both circuits on every input before anything is written.
  If you see this, it is a bug in `fold`; no theorem is produced.
