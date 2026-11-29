# Step 1 for n=7: extend every 6-point pattern (patterns_n6_pent.pkl) by a 7th vertex and keep the 7-point
# label patterns satisfying the combinatorial necessary conditions, then reduce up to isomorphism.
# Conditions: (a) <=3 labels per vertex, (b) each label <=3 times per vertex, (c) two-circle condition,
# (d) no 5-subset where every vertex sees <=2 labels (regular pentagon => concyclic),
# (e) no monochromatic K4 (4 mutually equidistant points do not exist in the plane),
# (f) total number of labels r <= 7 (implied by (a),(b),(e) but used as a cheap prune).
import itertools, pickle, sys, time, collections

def L(lab, a, b):
    return lab[(a, b) if a < b else (b, a)]

def vertex_ok(lab, n, x):
    c = collections.Counter(L(lab, x, y) for y in range(n) if y != x)
    return len(c) <= 3 and max(c.values()) <= 3

def pairs_ok(lab, n):
    for a, b in itertools.combinations(range(n), 2):
        c = collections.Counter((L(lab, a, x), L(lab, b, x)) for x in range(n) if x != a and x != b)
        if max(c.values()) > 2: return False
    return True

def pent_ok(lab, n, newv):
    for S in itertools.combinations(range(n), 5):
        if newv in S and all(len({L(lab, x, y) for y in S if y != x}) <= 2 for x in S): return False
    return True

def k4_ok(lab, n, newv=None):
    for S in itertools.combinations(range(n), 4):
        if newv is not None and newv not in S: continue
        if len({L(lab, a, b) for a, b in itertools.combinations(S, 2)}) == 1: return False
    return True

def sig(lab, n):
    # isomorphism invariant per vertex: sorted multiset of label multiplicities (label-free)
    gl = collections.Counter(lab.values())
    out = []
    for x in range(n):
        c = collections.Counter(L(lab, x, y) for y in range(n) if y != x)
        out.append(tuple(sorted((c[l], gl[l]) for l in c)))
    return out

def canon(lab, n):
    s = sig(lab, n)
    order = sorted(range(n), key=lambda x: s[x])
    groups = [list(g) for _, g in itertools.groupby(order, key=lambda x: s[x])]
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    best = None
    for parts in itertools.product(*[itertools.permutations(g) for g in groups]):
        perm = [v for p in parts for v in p]          # new position i -> old vertex perm[i]
        m = {}; t = []
        for (i, j) in edges:
            l = L(lab, perm[i], perm[j])
            if l not in m: m[l] = len(m)
            t.append(m[l])
            if best is not None and t > list(best[:len(t)]): break
        else:
            tt = tuple(t)
            if best is None or tt < best: best = tt
    return (tuple(sorted(s)), best)

def extend(lab6):
    n = 6
    r = len(set(lab6.values()))
    out = []
    def rec(i, cur, nextnew):
        if i == n:
            lab = dict(lab6); lab.update({(k, 6): v for k, v in cur.items()})
            if len(set(lab.values())) > 7: return
            if not all(vertex_ok(lab, 7, x) for x in range(7)): return
            if not pairs_ok(lab, 7): return
            if not pent_ok(lab, 7, 6): return
            if not k4_ok(lab, 7, 6): return
            out.append(lab); return
        for l in range(nextnew + 1):
            cur[i] = l
            c = collections.Counter(cur.values())
            ok = len(c) <= 3 and max(c.values()) <= 3
            if ok:
                ci = collections.Counter(L(lab6, i, y) for y in range(n) if y != i); ci[l] += 1
                ok = len(ci) <= 3 and max(ci.values()) <= 3
            if ok: rec(i + 1, cur, max(nextnew, l + 1))
            del cur[i]
    rec(0, {}, r)
    return out

if __name__ == '__main__':
    P6 = pickle.load(open('patterns_n6_pent.pkl', 'rb'))
    P6 = [p for p in P6 if k4_ok(p, 6)]
    print('6-point patterns without mono K4:', len(P6), flush=True)
    t0 = time.time(); raw = 0; seen = {}
    for k, p in enumerate(P6):
        for lab in extend(p):
            raw += 1
            c = canon(lab, 7)
            if c not in seen: seen[c] = lab
        if k % 1000 == 0: print(k, raw, len(seen), f'{time.time()-t0:.0f}s', flush=True)
    print('raw extensions:', raw, ' 7-point patterns up to isomorphism:', len(seen))
    hist = collections.Counter(len(set(l.values())) for l in seen.values())
    print('r histogram:', dict(sorted(hist.items())))
    pickle.dump(list(seen.values()), open('patterns_n7.pkl', 'wb'))
    pickle.dump(P6, open('patterns_n6_noK4.pkl', 'wb'))
