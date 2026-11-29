# All configurations used in the note, in one place.
# A point is an integer pair (u, v); the real point is (u, sqrt(k) * v) with k given per config.
#   k = 1: ordinary integer Cartesian coordinates
#   k = 3: Eisenstein lattice. Lattice point a + b*omega (omega = e^{i pi/3}) is stored as (2a+b, b);
#          the real point is ((2a+b)/2, sqrt3*b/2) up to the global factor 1/2, which changes nothing.
#   k = 7: used for the n = 5, 6, 7 constructions involving sqrt7.
# Squared distance in these coordinates: du^2 + k dv^2 (a fixed positive multiple of the true one).

def eis(L):
    return [(2 * a + b, b) for a, b in L]

def axes(A, B):
    """Two orthogonal axes: (+-a, 0) for a in A, (0, +-b) for b in B. 2|A| + 2|B| points."""
    return [(s * a, 0) for a in A for s in (1, -1)] + [(0, s * b) for b in B for s in (1, -1)]

# ---- two-axis blocks (Theorem 1). m = |A| = |B|, n = 4m, claimed max R = 3m - 2
BLOCKS = {
    5:  ([11, 24, 37, 50, 63], [16, 27, 38, 49, 60]),                              # Gemini, n=20
    6:  ([8, 14, 16, 24, 64, 140], [2, 6, 18, 45, 48, 63]),                         # Claude, n=24
    7:  ([1, 8, 23, 25, 38, 75, 112], [6, 15, 18, 21, 36, 93, 180]),               # Claude, n=28
    8:  ([5, 30, 60, 85, 100, 110, 115, 120], [25, 27, 35, 81, 90, 99, 171, 252]),  # Claude, n=32
    9:  ([1, 5, 7, 26, 36, 59, 73, 182, 300], [55, 60, 75, 120, 165, 195, 235, 275, 315]),  # Claude, n=36
    11: ([1, 16, 88, 112, 142, 144, 152, 160, 184, 196, 480],
         [15, 17, 31, 47, 50, 63, 84, 118, 147, 189, 231]),                         # Claude, n=44
}
BLOCKS['8s'] = (BLOCKS[8][1], BLOCKS[8][0])   # m=8 block with the axes swapped
BLOCK_SIZE = {t: len(BLOCKS[t][0]) for t in BLOCKS}

# ---- C3-symmetric triangular-lattice configurations (Proposition 3), Eisenstein (a, b) -> eis()
TRI12_A = eis([(-3, 2), (-2, -2), (-1, 1), (-1, 3), (0, -2), (0, -1), (0, 0), (1, -4), (1, -1), (2, -1), (3, 0), (4, -3)])
TRI12_B = eis([(-4, 3), (-3, -1), (-2, 2), (-2, 4), (-1, -1), (-1, 0), (-1, 1), (0, -3), (0, 0), (1, 0), (2, 1), (3, -2)])
# n = 15, 16: stored in "scaled x3 Eisenstein" (A, B) -> (2A+B, B), same convention as eis()
C3_16 = eis([(1, -2), (0, -3), (3, -3), (0, 0), (-9, 0), (9, -12), (3, 6), (-6, 9), (-3, -9), (12, -6),
             (-12, -6), (18, -15), (-3, 15), (-18, 12), (6, -21), (15, 3)])
C3_15 = C3_16[1:]

# ---- small cases (upper-bound constructions from the erdosproblemaday AI report)
SMALL_B6 = [(3, 0), (-3, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]       # k = 7: (0, +-sqrt7)
ALETHEIA_M2 = axes([2 ** 10, 2 ** 11], [3 ** 10, 3 ** 11])            # n = 8

# (name, points, k, claimed upper bound on f(n), require no-3-collinear?)
STANDALONE = [
    ("n=5  small (B6 minus a point)", SMALL_B6[:5], 7, 3, False),
    ("n=6  small B6", SMALL_B6, 7, 3, False),
    ("n=7  small B6 + origin", SMALL_B6 + [(0, 0)], 7, 4, False),
    ("n=8  Aletheia m=2", ALETHEIA_M2, 1, 5, False),
    ("n=12 C3 triangular A", TRI12_A, 3, 7, False),
    ("n=12 C3 triangular B", TRI12_B, 3, 7, False),
    ("n=15 C3 orbit config", C3_15, 3, 9, True),
    ("n=16 C3 orbit config", C3_16, 3, 10, True),
] + [(f"n={4 * BLOCK_SIZE[t]} two-axis block m={t}", axes(*BLOCKS[t]), 1, 3 * BLOCK_SIZE[t] - 2, False)
     for t in (5, 6, 7, 8, 9, 11)]
