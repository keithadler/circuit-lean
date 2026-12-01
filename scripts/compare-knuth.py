#!/usr/bin/env python3
"""Compare data/npn4-results.tsv with Knuth's Table 1 in TAOCP section 7.1.2.

Expands each of the 222 classes to all of its functions and counts classes
and functions per cost. Knuth charges nothing for a constant or a bare
input (or its complement), so those classes are counted at cost 0 here;
every other class keeps the size proved in Lean.
"""
import itertools, sys
from collections import Counter

# Knuth, TAOCP 7.1.2, Table 1, columns C(f): cost -> (classes, functions).
KNUTH = {0: (2, 10), 1: (2, 60), 2: (5, 456), 3: (20, 2474), 4: (34, 10624),
         5: (75, 24184), 6: (72, 25008), 7: (12, 2720)}

N, ROWS = 4, 16
def bit(t, j): return (t >> (N - 1 - j)) & 1
OPS = [(p, n, o) for p in itertools.permutations(range(N))
       for n in itertools.product((0, 1), repeat=N) for o in (0, 1)]
def transform(f, p, n, o):
    g = 0
    for t in range(ROWS):
        s = 0
        for j in range(N): s |= (bit(t, p[j]) ^ n[j]) << (N - 1 - j)
        if ((f >> s) & 1) ^ o: g |= 1 << t
    return g

x1 = sum(bit(t, 0) << t for t in range(ROWS))
rows = [l.rstrip('\n').split('\t') for l in open('data/npn4-results.tsv')][1:]
cls, fun, seen = Counter(), Counter(), set()
for bits, name, size, status, _ in rows:
    assert status == 'checked', name
    f = sum(int(c) << t for t, c in enumerate(bits))
    orbit = {transform(f, *op) for op in OPS}
    seen |= orbit
    k = 0 if f in (0, 0xFFFF) or x1 in orbit else int(size)
    cls[k] += 1
    fun[k] += len(orbit)
assert len(rows) == 222 and len(seen) == 65536
ok = all((cls[k], fun[k]) == KNUTH[k] for k in KNUTH) and set(cls) == set(KNUTH)
for k in sorted(KNUTH):
    print(k, cls[k], fun[k], 'matches' if (cls[k], fun[k]) == KNUTH[k] else f'Knuth has {KNUTH[k]}')
sys.exit(0 if ok else 1)
