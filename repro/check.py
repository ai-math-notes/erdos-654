# Exact checkers (Python integers only, no floating point, no external packages).
from itertools import combinations


def d2(p, q, k):
    return (p[0] - q[0]) ** 2 + k * (p[1] - q[1]) ** 2


def R_values(P, k):
    """R(p) = number of distinct distances from p to the other points."""
    return [len({d2(p, q, k) for q in P if q is not p}) for p in P]


def collinear(a, b, c):
    # collinearity is preserved by the linear map (u, v) -> (u, sqrt(k) v), so k is irrelevant
    return (b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]) == 0


def det4(M):
    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    s = 0
    for j in range(4):
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        s += (-1) ** j * M[0][j] * det3(minor)
    return s


def concyclic4(q, k):
    """Four points lie on one circle (true Euclidean circle after (u,v)->(u, sqrt(k) v)).
    Real circles are x^2+y^2+Dx+Ey+F=0, i.e. u^2+k v^2 + D u + E' v + F = 0, so the test is
    det[u^2+kv^2, u, v, 1] = 0. A zero determinant also happens when all four are collinear,
    which is allowed by the problem and is excluded here. Three collinear points never lie on a
    circle, and if three are collinear and the fourth is not, the det is nonzero, so no extra case."""
    if det4([[u * u + k * v * v, u, v, 1] for u, v in q]) != 0:
        return False
    return not all(collinear(*t) for t in combinations(q, 3))


def analyze(P, k, need_cocircle=True):
    assert len(set(P)) == len(P), "duplicate points"
    R = R_values(P, k)
    bad = sum(concyclic4(q, k) for q in combinations(P, 4)) if need_cocircle else None
    col3 = sum(collinear(*t) for t in combinations(P, 3))
    return R, bad, col3


# ---------- two orthogonal axes ----------
def axis_concyclic_count(P):
    """Fast exact count of concyclic 4-sets for points on the two coordinate axes (origin excluded).
    Only 2+2 splits can be concyclic: points x, x' on the x-axis and y, y' on the y-axis are
    concyclic iff x*x' = y*y' (power of the origin, signed). 3+1 and 4+0 splits never are."""
    X = [p[0] for p in P if p[1] == 0]
    Y = [p[1] for p in P if p[0] == 0]
    assert len(X) + len(Y) == len(P) and 0 not in X and 0 not in Y
    from collections import Counter
    cx = Counter(a * b for a, b in combinations(X, 2))
    cy = Counter(a * b for a, b in combinations(Y, 2))
    return sum(cx[t] * cy[t] for t in cx if t in cy)


def products(S, T, same):
    """{s*t}: if same, s and t range over the same set and s = t is allowed (different copies)."""
    return {s * t for s in S for t in T}


def block_self_ok(t, BLOCKS):
    """Hypothesis for using >= 2 copies of the same block: A*A and B*B (with repetition) are disjoint."""
    A, B = BLOCKS[t]
    return not (products(A, A, True) & products(B, B, True))


def block_pair_ok(s, t, BLOCKS):
    """Hypothesis for using blocks s and t together: A_s*A_t and B_s*B_t are disjoint."""
    (A1, B1), (A2, B2) = BLOCKS[s], BLOCKS[t]
    return not (products(A1, A2, False) & products(B1, B2, False))


def combine(seq, BLOCKS):
    """Scaled union of blocks: copy number j is multiplied by lambda_j = M^(2^j), M = K^2 + 1."""
    K = max(max(max(BLOCKS[b][0]), max(BLOCKS[b][1])) for b in seq)
    M = K * K + 1
    P = []
    for j, b in enumerate(seq):
        lam = M ** (2 ** j)
        A, B = BLOCKS[b]
        P += [(s * lam * a, 0) for a in A for s in (1, -1)] + [(0, s * lam * c) for c in B for s in (1, -1)]
    return P
