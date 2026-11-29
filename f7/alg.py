# Algebraic (complex) feasibility filter for label patterns on n points, run in Singular.
# Coordinates: p0=(0,0), p1=(1,0) (similarity fixed up to reflection), p_k=(x_k,y_k) for k>=2.
# Ideal I = { d(e) - d(e0) : e in class of label c, e0 = first edge of that class }.
# Then saturate by every representative value D_c (nonzero, since points are distinct) and every difference
# D_c - D_c' (distinct labels mean distinct distances). Output per pattern: 'idx status dim'.
#   status 1 = ideal is (1) after saturation  -> no complex realisation at all -> pattern impossible.
import pickle, sys, subprocess, itertools

def poly_d(i, j):
    def X(k): return '0' if k == 0 else ('1' if k == 1 else f'x{k}')
    def Y(k): return '0' if k <= 1 else f'y{k}'
    return f'(({X(i)})-({X(j)}))^2+(({Y(i)})-({Y(j)}))^2'

def script(pats, n, idxs):
    vars_ = ','.join(f'x{k},y{k}' for k in range(2, n))
    out = ['LIB "elim.lib";', 'option(redSB);', f'ring R=0,({vars_}),dp;', 'ideal I; ideal G; int k; int dd;']
    for idx in idxs:
        lab = pats[idx]
        classes = {}
        for e in sorted(lab):
            classes.setdefault(lab[e], []).append(e)
        eqs = []; reps = []
        for c, es in classes.items():
            e0 = es[0]; reps.append(poly_d(*e0))
            for e in es[1:]:
                eqs.append(f'{poly_d(*e)}-({poly_d(*e0)})')
        facs = [r for r, c in zip(reps, classes) if (0, 1) not in classes[c]] + [f'{a}-({b})' for a, b in itertools.combinations(reps, 2)]
        out.append(f'I = {",".join(eqs) if eqs else "0"};')
        out.append('G = std(I);')
        for f in facs:
            out.append(f'if (G[1] != 1) {{ G = sat(G, ideal({f})); }}')
        out.append(f'if (G[1] == 1) {{ print("{idx} 1 -1"); }} else {{ dd = dim(std(G)); print("{idx} 0 " + string(dd)); }}')
    out.append('quit;')
    return '\n'.join(out)

if __name__ == '__main__':
    fn, n, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    pats = pickle.load(open(fn, 'rb'))
    hi = min(hi, len(pats))
    open(f'/tmp/s_{n}_{lo}.sing', 'w').write(script(pats, n, range(lo, hi)))
    r = subprocess.run(['Singular', '-q', f'/tmp/s_{n}_{lo}.sing'], capture_output=True, text=True, stdin=subprocess.DEVNULL)
    sys.stdout.write(r.stdout); sys.stderr.write(r.stderr[-2000:])
