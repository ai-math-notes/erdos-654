# Step 1 feasibility: count distance-label patterns on n points (n <= 7), up to vertex permutation and label
# renaming, satisfying the purely combinatorial necessary conditions for "every point has R <= 3, no 4 concyclic":
#  (a) every vertex sees at most 3 distinct labels;
#  (b) every label occurs at most 3 times at a vertex (4 equidistant points would be concyclic);
#  (c) for vertices a != b and labels (s, t), at most 2 vertices x with lab(a,x)=s, lab(b,x)=t (two circles);
#  (d) optional: no 5-subset in which every vertex sees <= 2 labels inside the subset (such a planar set is the
#      regular pentagon [Nozaki-Shinohara, Prop. 4.16], which is concyclic).
import itertools, sys, time

def canon(n, lab):
    best = None
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for perm in itertools.permutations(range(n)):
        m = {}; t = []
        for (i, j) in edges:
            a, b = perm[i], perm[j]
            l = lab[(a, b) if a < b else (b, a)]
            if l not in m: m[l] = len(m)
            t.append(m[l])
            if best is not None and t > list(best[:len(t)]): break
        else:
            tt = tuple(t)
            if best is None or tt < best: best = tt
    return best

def ok_vertex(n, lab, x):
    seen = {}
    for y in range(n):
        if y != x:
            l = lab[(min(x, y), max(x, y))]
            seen[l] = seen.get(l, 0) + 1
            if seen[l] > 3: return False
    return len(seen) <= 3

def ok_pairs(n, lab, newv):
    # condition (c) for pairs involving the new vertex as a, b, or x
    L = lambda a, b: lab[(min(a, b), max(a, b))]
    for a, b in itertools.combinations(range(n), 2):
        cnt = {}
        for x in range(n):
            if x in (a, b): continue
            if newv not in (a, b, x): continue
        # recount fully (small n): only if the new vertex is involved somewhere
        for x in range(n):
            if x in (a, b): continue
            k = (L(a, x), L(b, x)); cnt[k] = cnt.get(k, 0) + 1
            if cnt[k] > 2: return False
    return True

def ok_pentagon(n, lab, newv):
    L = lambda a, b: lab[(min(a, b), max(a, b))]
    for S in itertools.combinations(range(n), 5):
        if newv not in S: continue
        if all(len({L(x, y) for y in S if y != x}) <= 2 for x in S): return False
    return True

def extend(n, lab, use_pent):
    labels = sorted(set(lab.values())) if lab else []
    r = len(labels)
    out = []
    # labels for edges (i, n), i < n; new labels introduced in order r, r+1, ...
    def rec(i, cur, nextnew):
        if i == n:
            L2 = dict(lab); L2.update(cur)
            m = n + 1
            if not all(ok_vertex(m, L2, x) for x in range(m)): return
            if not ok_pairs(m, L2, n): return
            if use_pent and not ok_pentagon(m, L2, n): return
            out.append(L2); return
        for l in list(range(nextnew)) + [nextnew]:
            cur[(i, n)] = l
            # quick prune: vertex i and new vertex label counts
            L2 = dict(lab); L2.update(cur)
            okv = True
            for x in list(range(i + 1)) + [n]:
                seen = {}
                for y in list(range(i + 1)) + [n] if x == n else range(n + 1):
                    if y == x: continue
                    e = (min(x, y), max(x, y))
                    if e not in L2: continue
                    seen[L2[e]] = seen.get(L2[e], 0) + 1
                if len(seen) > 3 or any(c > 3 for c in seen.values()): okv = False; break
            if okv:
                rec(i + 1, cur, max(nextnew, l + 1))
            del cur[(i, n)]
    rec(0, {}, r)
    return out

if __name__ == '__main__':
    NMAX = int(sys.argv[1]); use_pent = len(sys.argv) > 2 and sys.argv[2] == 'pent'
    level = {canon(2, {(0, 1): 0}): {(0, 1): 0}}
    t0 = time.time()
    for n in range(2, NMAX):
        nxt = {}
        for lab in level.values():
            for L2 in extend(n, lab, use_pent):
                c = canon(n + 1, L2)
                if c not in nxt: nxt[c] = L2
        level = nxt
        print(f"n={n+1}: {len(level)} patterns  ({time.time()-t0:.0f}s)", flush=True)

    import collections, pickle
    hist = collections.Counter(len(set(l.values())) for l in level.values())
    print("label-count histogram (r: patterns):", dict(sorted(hist.items())))
    pickle.dump(list(level.values()), open(f"patterns_n{NMAX}_{'pent' if use_pent else 'nopent'}.pkl", "wb"))
