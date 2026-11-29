# f(7), Case B: exactly 4 collinear points p1..p4 at 0 < u < v < 1 on the x-axis (p1=0, p4=1 after scaling),
# three further points q1,q2,q3 off that line. Question: can all 7 points have R <= 3 with no 4 concyclic?
#
# Reductions (all exact):
#  * R(q) <= 3 needs two of q's four distances to the collinear points to be equal, so the foot of q is the
#    midpoint x of some pair (a,b) of collinear points.
#  * R(p1) = 3 already from p2,p3,p4 (u<v<1 distinct), so |q-p1| in {u, v, 1}: |q-p1|^2 = P[k]^2, k in {1,2,3}.
#  * Likewise |q-p4| in {1-u, 1-v, 1}: |q-p4|^2 = (1-P[l])^2, l in {0,1,2}.
#  So q = (x, +-h) with h^2 = P[k]^2 - x^2, and the p4 condition is the polynomial equation
#     E = P[k]^2 - (1-P[l])^2 + 1 - 2x = 0.
#  * Distances from p2, p3 to q are polynomial in (u, v): |q - (c,0)|^2 = P[k]^2 - 2 x c + c^2.
# Algorithm: for each multiset of 3 descriptors (pair, k, l), take the ideal of the E's; then branch on
# equalities forced by R(p2) <= 3 and R(p3) <= 3 (any point with <= 3 distinct values while the generic count
# on the current variety is > 3 must satisfy some equality that is not identically true there).
# Zero-dimensional varieties are solved numerically to 40 digits and every sign choice of the q's is checked
# against all conditions (R <= 3 for all 7 points, no 4 concyclic, distinct points, 0<u<v<1, h^2>0).
# Positive-dimensional varieties surviving all polynomial conditions are reported separately.
import itertools, sys, time
from sympy import symbols, groebner, Poly, Rational, nroots, gcd
import mpmath as mp
mp.mp.dps = 40
u, v = symbols('u v')
from sympy import Integer
P = [Integer(0), u, v, Integer(1)]
PAIRS = list(itertools.combinations(range(4), 2))
DESC = [(pr, k, l) for pr in PAIRS for k in (1, 2, 3) for l in (0, 1, 2)]

def qdata(d):
    (a, b), k, l = d
    x = (P[a] + P[b]) / 2
    r1 = P[k] ** 2
    h2 = r1 - x ** 2
    E = (P[k] ** 2 - (1 - P[l]) ** 2 + 1 - 2 * x).expand()
    return x, r1, h2, E

stats = dict(triples=0, empty=0, zerodim=0, posdim_left=0, candidates=0, branches=0)
posdim_reports = []
cands = []

def gb(polys):
    polys = [p for p in polys if p != 0]
    if not polys:
        return None          # whole plane
    return groebner(polys, u, v, order='grevlex')

def is_empty(G):
    return G is not None and list(G.exprs) == [1]

def zero_dim(G):
    return G is not None and G.is_zero_dimensional

def ident(G, expr):
    expr = expr.expand()
    if expr == 0:
        return True
    if G is None:
        return False
    return G.reduce(expr)[1] == 0

def p_values(c, qs):
    """squared distances from collinear point at coordinate c to the other 6 points"""
    vals = [(c - p) ** 2 for p in P if p is not c]
    for (x, r1, h2, E) in qs:
        vals.append(r1 - 2 * x * c + c ** 2)
    return vals

def generic_classes(G, vals):
    n = len(vals); parent = list(range(n))
    def f(i):
        while parent[i] != i: i = parent[i]
        return i
    for i in range(n):
        for j in range(i + 1, n):
            if f(i) != f(j) and ident(G, vals[i] - vals[j]):
                parent[f(i)] = f(j)
    return parent, f

def explore(polys, qs, depth=0):
    stats['branches'] += 1
    G = gb(polys)
    if is_empty(G):
        return
    if zero_dim(G):
        stats['zerodim'] += 1
        solve_check(G, qs)
        return
    for c in (u, v):   # p2 at u, p3 at v
        vals = p_values(c, qs)
        parent, f = generic_classes(G, vals)
        roots = {f(i) for i in range(len(vals))}
        if len(roots) > 3:
            for i, j in itertools.combinations(range(len(vals)), 2):
                if f(i) != f(j):
                    explore(polys + [(vals[i] - vals[j]).expand()], qs, depth + 1)
            return
    # q-stage: sign-free (squared) polynomial conditions for R(q_i) <= 3
    for i, (x, r1, h2, E) in enumerate(qs):
        line = [(h2 + (x - p) ** 2).expand() for p in P]
        parent, f = generic_classes(G, line)
        reps = [line[t] for t in sorted({f(t) for t in range(4)})]
        others = [j for j in range(len(qs)) if j != i]
        def A(j):
            xj, r1j, h2j, Ej = qs[j]
            return ((x - xj) ** 2 + h2 + h2j).expand(), (4 * h2 * h2j).expand()   # d^2 = A - 2 s Y, 4Y^2
        opts_per_j = []
        for j in others:
            Aj, Y4 = A(j)
            opts_per_j.append([((Aj - t) ** 2 - Y4).expand() for t in reps])
        if len(reps) == 3:
            for opts in opts_per_j:
                if not any(ident(G, o) for o in opts):
                    for o in opts:
                        explore(polys + [o], qs, depth + 1)
                    return
        elif len(reps) == 2 and len(others) == 2:
            (A1, Y1), (A2, Y2) = A(others[0]), A(others[1])
            eq = (((A1 - A2) ** 2 - Y1 - Y2) ** 2 - 4 * Y1 * Y2).expand()
            opts = opts_per_j[0] + opts_per_j[1] + [eq]
            if not any(ident(G, o) for o in opts):
                for o in opts:
                    explore(polys + [o], qs, depth + 1)
                return
    # remove degenerate components: saturate by u(1-u)v(1-v)(v-u) * prod h_i^2
    D = u * (1 - u) * v * (1 - v) * (v - u)
    for (x, r1, h2, E) in qs:
        D = D * h2
    tt = symbols('tt')
    Gs = groebner([p for p in polys if p != 0] + [(tt * D - 1).expand()], tt, u, v, order='lex')
    sat = [g for g in Gs.exprs if tt not in g.free_symbols]
    if sat == [1]:
        stats['sat_empty'] = stats.get('sat_empty', 0) + 1
        return
    G2 = groebner(sat, u, v, order='grevlex') if sat else None
    if G2 is not None and G2.is_zero_dimensional:
        stats['sat_zerodim'] = stats.get('sat_zerodim', 0) + 1
        solve_check(G2, qs)
        return
    stats['posdim_left'] += 1
    posdim_reports.append((sat, qs))
    sample_check(G2, qs)

def _roots(coeffs):
    coeffs = [mp.mpf(c) if not isinstance(c, mp.mpc) else c for c in coeffs]
    while coeffs and abs(coeffs[0]) < mp.mpf(10) ** -30: coeffs = coeffs[1:]
    if len(coeffs) <= 1: return []
    return mp.polyroots(coeffs, maxsteps=2000, extraprec=400)

def real_points(G):
    """numeric real solutions (u,v) of a zero-dimensional ideal (exact real roots for v, numeric for u)"""
    Gl = groebner(list(G.exprs), u, v, order='lex')
    pv = [g for g in Gl.exprs if g.free_symbols <= {v}]
    out = []
    if not pv:
        return out
    for r in Poly(pv[0], v).sqf_part().real_roots():
        v0 = mp.mpf(str(r.evalf(45)))
        if not (0 < v0 < 1): continue
        cand_u = None
        for g in Gl.exprs:
            if u in g.free_symbols:
                pu = Poly(g, u)
                coeffs = [mp.mpf(str(c.subs(v, r).evalf(45))) for c in pu.all_coeffs()]
                if all(abs(c) < mp.mpf(10) ** -30 for c in coeffs[:-1]):
                    continue        # degree in u collapses at this v: try the next generator
                cand_u = [mp.re(x) for x in _roots(coeffs) if abs(mp.im(x)) < mp.mpf(10) ** -20]
                break
        if cand_u is None:
            stats['u_unresolved'] = stats.get('u_unresolved', 0) + 1
            continue
        for u0 in cand_u:
            if 0 < u0 < v0 and all(abs(mp.mpf(str(g.subs({u: u0, v: v0}).evalf(45)))) < mp.mpf(10) ** -20 for g in Gl.exprs):
                out.append((u0, v0))
    return out

def det4(M):
    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    return sum((-1) ** j * M[0][j] * det3([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(4))

def check(u0, v0, qs):
    pts = [(mp.mpf(0), mp.mpf(0)), (u0, mp.mpf(0)), (v0, mp.mpf(0)), (mp.mpf(1), mp.mpf(0))]
    base = []
    for (x, r1, h2, E) in qs:
        xv = mp.mpf(str(x.subs({u: u0, v: v0}).evalf(45)))
        hv = mp.mpf(str(h2.subs({u: u0, v: v0}).evalf(45)))
        if hv <= mp.mpf(10) ** -25: return []
        base.append((xv, mp.sqrt(hv)))
    found = []
    for signs in itertools.product((1, -1), repeat=len(qs) - 1):
        Q = [(base[0][0], base[0][1])] + [(base[i + 1][0], s * base[i + 1][1]) for i, s in enumerate(signs)]
        X = pts + Q
        N = len(X)
        tol = mp.mpf(10) ** -25
        if any(abs(X[i][0] - X[j][0]) < tol and abs(X[i][1] - X[j][1]) < tol for i in range(N) for j in range(i)):
            continue
        ok = True
        for i in range(N):
            ds = sorted((X[i][0] - X[j][0]) ** 2 + (X[i][1] - X[j][1]) ** 2 for j in range(N) if j != i)
            cnt = 1 + sum(1 for a, b in zip(ds, ds[1:]) if b - a > tol)
            if cnt > 3: ok = False; break
        if not ok: continue
        for quad in itertools.combinations(range(N), 4):
            M = [[X[t][0] ** 2 + X[t][1] ** 2, X[t][0], X[t][1], mp.mpf(1)] for t in quad]
            if abs(det4(M)) < tol:
                col = all(abs((X[b][0] - X[a][0]) * (X[c][1] - X[a][1]) - (X[c][0] - X[a][0]) * (X[b][1] - X[a][1])) < tol
                          for a, b, c in itertools.combinations(quad, 3))
                if not col: ok = False; break
        if ok:
            found.append(X)
    return found

def sample_check(G, qs):
    # positive-dimensional survivor: test many points on it (fix u or v at rationals, solve for the other)
    exprs = list(G.exprs) if G is not None else []
    N = 97
    for fixvar, freevar in ((u, v), (v, u)):
        for k in range(1, N):
            a0 = Rational(k, N)
            sub = [e.subs(fixvar, a0) for e in exprs]
            sub = [e for e in sub if e != 0]
            if any(e.free_symbols == set() for e in sub):
                continue
            if not sub:
                bs = [Rational(m, N) for m in range(1, N)]
            else:
                g = sub[0]
                for e in sub[1:]:
                    g = gcd(g, e)
                if g.free_symbols != {freevar}:
                    continue
                bs = list(Poly(g, freevar).sqf_part().real_roots())
            for r in bs:
                a = mp.mpf(str(a0.evalf(45))); b = mp.mpf(str(r.evalf(45)))
                u0, v0 = (a, b) if fixvar == u else (b, a)
                if not (0 < u0 < v0 < 1): continue
                f = check(u0, v0, qs)
                if f:
                    stats['candidates'] += 1
                    cands.append((u0, v0, qs, f, 'FAMILY'))

def solve_check(G, qs):
    for (u0, v0) in real_points(G):
        f = check(u0, v0, qs)
        if f:
            stats['candidates'] += 1
            cands.append((u0, v0, qs, f))

if __name__ == '__main__':
    t0 = time.time()
    Q = {d: qdata(d) for d in DESC}
    NQ = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    for tri in itertools.combinations_with_replacement(DESC, NQ):
        stats['triples'] += 1
        qs = [Q[d] for d in tri]
        explore([q[3] for q in qs], qs)
        if stats['triples'] % 2000 == 0:
            print(stats, f"{time.time()-t0:.0f}s", flush=True)
    print("FINAL", stats, f"{time.time()-t0:.0f}s")
    print("candidates:", len(cands))
    for c in cands[:10]: print(c[0], c[1], c[2])
    print("positive-dimensional leftovers:", len(posdim_reports))
    import collections
    cnt = collections.Counter(str(sorted(map(str, p))) for p, qs in posdim_reports)
    for k, c in cnt.most_common(40): print(c, k)
