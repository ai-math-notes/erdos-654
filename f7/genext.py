# Scale estimate for f(8): label patterns with <= RMAX labels per vertex, each label <= 3 times per vertex,
# two-circle condition, no mono K4. Level-by-level extension with signature-based canonical forms.
import itertools, collections, pickle, sys, time
from ext7 import canon, L
RMAX = int(sys.argv[1]); NMAX = int(sys.argv[2])
def vok(lab, n, x):
    c = collections.Counter(L(lab, x, y) for y in range(n) if y != x)
    return len(c) <= RMAX and max(c.values()) <= 3
def pok(lab, n, v):
    for a, b in itertools.combinations(range(n), 2):
        c = collections.Counter((L(lab, a, x), L(lab, b, x)) for x in range(n) if x != a and x != b)
        if max(c.values()) > 2: return False
    return True
def k4(lab, n, v):
    for S in itertools.combinations(range(n), 4):
        if v in S and len({L(lab, a, b) for a, b in itertools.combinations(S, 2)}) == 1: return False
    return True
def extend(lab, n):
    r = len(set(lab.values())); out = []
    def rec(i, cur, nn):
        if i == n:
            l2 = dict(lab); l2.update({(k, n): v for k, v in cur.items()})
            if all(vok(l2, n + 1, x) for x in range(n + 1)) and pok(l2, n + 1, n) and k4(l2, n + 1, n): out.append(l2)
            return
        for l in range(nn + 1):
            cur[i] = l
            c = collections.Counter(cur.values())
            ok = len(c) <= RMAX and max(c.values()) <= 3
            if ok:
                ci = collections.Counter(L(lab, i, y) for y in range(n) if y != i); ci[l] += 1
                ok = len(ci) <= RMAX and max(ci.values()) <= 3
            if ok: rec(i + 1, cur, max(nn, l + 1))
            del cur[i]
    rec(0, {}, r); return out
level = [{(0, 1): 0}]; t0 = time.time()
for n in range(2, NMAX):
    seen = {}; raw = 0
    for lab in level:
        for l2 in extend(lab, n):
            raw += 1; seen.setdefault(canon(l2, n + 1), l2)
    level = list(seen.values())
    print(f'n={n+1}: raw {raw}, patterns {len(level)} ({time.time()-t0:.0f}s)', flush=True)
    pickle.dump(level, open(f'R{RMAX}_n{n+1}.pkl', 'wb'))
