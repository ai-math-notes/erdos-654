# Reproduces every computational claim of the note. Usage: python3 run_all.py [M_MAX]
# Exact integer arithmetic only. Prints PASS/FAIL per claim and a final summary.
import sys
from itertools import combinations_with_replacement
from configs import STANDALONE, BLOCKS, BLOCK_SIZE, C3_16, TRI12_A
from check import (analyze, axis_concyclic_count, block_self_ok, block_pair_ok, combine, R_values)

M_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
fails = 0


def report(ok, msg):
    global fails
    fails += (not ok)
    print(("PASS  " if ok else "FAIL  ") + msg)


print("== 0. Self-test: the checkers must detect known concyclic sets")
sq = [(1, 0), (-1, 0), (0, 1), (0, -1)]
hexa = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]   # k=3: regular hexagon, C(6,4)=15 concyclic
report(analyze(sq, 1)[1] == 1 and axis_concyclic_count(sq) == 1, "unit square: 1 concyclic quadruple")
report(analyze(hexa, 3)[1] == 15, "regular hexagon (Eisenstein coords): 15 concyclic quadruples")
report(analyze([(0, 0), (1, 0), (2, 0), (3, 0)], 1)[1] == 0, "4 collinear points are not counted")

print("\n== 1. Standalone configurations (generic exact check: R, 4-concyclic, 3-collinear)")
for name, P, k, claim, gp in STANDALONE:
    R, bad, col3 = analyze(P, k)
    ok = max(R) <= claim and bad == 0 and (col3 == 0 or not gp)
    extra = f" collinear3={col3}" + (" (must be 0)" if gp else "")
    report(ok, f"{name}: maxR={max(R)} (claim <= {claim}) concyclic4={bad}{extra}")
    if k == 1 and all(p[0] == 0 or p[1] == 0 for p in P):
        report(axis_concyclic_count(P) == bad, f"    fast axis checker agrees ({axis_concyclic_count(P)})")

print("\n== 2. Hypotheses of the block-combination lemma (Theorem 1)")
types = [5, 6, 7, 8, '8s', 9, 11]
self_ok = {t: block_self_ok(t, BLOCKS) for t in types}
pair_ok = {}
for i, s in enumerate(types):
    for t in types[i + 1:]:
        pair_ok[(s, t)] = pair_ok[(t, s)] = block_pair_ok(s, t, BLOCKS)
print("  self-compatible (several copies allowed):", [t for t in types if self_ok[t]])
print("  compatible pairs:", sorted({tuple(sorted((str(s), str(t)))) for (s, t), v in pair_ok.items() if v}))


def compatible(multiset):
    from collections import Counter
    c = Counter(multiset)
    if any(c[t] >= 2 and not self_ok[t] for t in c):
        return False
    keys = list(c)
    return all(pair_ok[(keys[i], keys[j])] for i in range(len(keys)) for j in range(i + 1, len(keys)))


def decompose(m):
    for r in range(1, m // 5 + 2):
        for ms in combinations_with_replacement(types, r):
            if sum(BLOCK_SIZE[t] for t in ms) == m and compatible(ms):
                return list(ms)
    return None


report(self_ok[5] and self_ok[7] and pair_ok[(5, 7)],
       "blocks 5 and 7: self-compatible and mutually compatible -> every m = 5a + 7b, in particular every m >= 24")

print(f"\n== 3. f(4m) <= 3m - 2 for 3 <= m <= {M_MAX}: build the configuration and check it exactly")
for m in range(3, M_MAX + 1):
    if m in (3, 4):
        P = TRI12_A if m == 3 else C3_16
        R, bad, _ = analyze(P, 3)
        report(max(R) <= 3 * m - 2 and bad == 0, f"m={m:2d} n={4*m:3d}: C3 triangular config, maxR={max(R)}, concyclic4={bad}")
        continue
    seq = decompose(m)
    if seq is None:
        report(False, f"m={m}: no decomposition found")
        continue
    P = combine(seq, BLOCKS)
    R = R_values(P, 1)
    bad = axis_concyclic_count(P)
    msg = f"m={m:2d} n={4*m:3d}: blocks {seq}, maxR={max(R)} (3m-2={3*m-2}), concyclic4={bad}"
    if len(seq) >= 2 and 4 * m <= 60:   # cross-check the fast criterion with the generic determinant test
        _, bad_g, _ = analyze(P, 1)
        msg += f", generic det check={bad_g}"
        bad = max(bad, bad_g)
    report(max(R) <= 3 * m - 2 and bad == 0, msg)

print(f"\n{'ALL PASS' if fails == 0 else f'{fails} FAIL(S)'}")
