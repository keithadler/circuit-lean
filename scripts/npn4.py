#!/usr/bin/env python3
"""List one representative of each class of 4-input Boolean functions.

Two functions are in the same class when one becomes the other by permuting
inputs, negating inputs, and negating the output. Prints one line per class:
the smallest truth table in the class, as 16 characters. Character t is the
value on the input whose bits, first input most significant, spell t.
"""
import itertools

N = 4
ROWS = 1 << N

def bit(t, j):            # value of input j on row t
    return (t >> (N - 1 - j)) & 1

def transform(f, perm, neg, out):
    g = 0
    for t in range(ROWS):
        s = 0
        for j in range(N):
            s |= (bit(t, perm[j]) ^ neg[j]) << (N - 1 - j)
        if ((f >> s) & 1) ^ out:
            g |= 1 << t
    return g

seen, reps = set(), []
ops = [(p, n, o) for p in itertools.permutations(range(N))
       for n in itertools.product((0, 1), repeat=N) for o in (0, 1)]
for f in range(1 << ROWS):
    if f in seen:
        continue
    orbit = {transform(f, p, n, o) for p, n, o in ops}
    seen |= orbit
    reps.append(min(orbit))
for f in sorted(reps):
    print("".join(str((f >> t) & 1) for t in range(ROWS)))
