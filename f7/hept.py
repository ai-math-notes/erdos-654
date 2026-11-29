# The single 7-point pattern that survives the algebraic filter is the regular-heptagon pattern
# (3 labels, each label class a 7-cycle). Check in Singular that on EVERY complex solution of its saturated
# ideal all 35 quadruples are concyclic (sat(G, det) = (1) for each quadruple) -> excluded by "no 4 concyclic".
import pickle, itertools, subprocess, alg
from ext7 import canon
P = pickle.load(open('p7.pkl', 'rb'))
idx = [i for i, p in enumerate(P) if len(set(p.values())) == 3 and
       all(sorted(__import__('collections').Counter(alg_l for (a, b), alg_l in p.items() if x in (a, b)).values()) == [2, 2, 2] for x in range(7))]
assert len(idx) == 1
s = alg.script(P, 7, idx).replace('quit;', '')
def X(k): return '0' if k == 0 else ('1' if k == 1 else f'x{k}')
def Y(k): return '0' if k <= 1 else f'y{k}'
add = ['int allc=1; poly f; ideal T;']
for q in itertools.combinations(range(7), 4):
    rows = ','.join(f'({X(k)})^2+({Y(k)})^2,{X(k)},{Y(k)},1' for k in q)
    add.append(f'matrix M[4][4]={rows}; f=det(M); T=sat(G,ideal(f)); if (T[1]!=1) {{ allc=0; print("not forced: {q}"); }} kill M;')
add.append('print("all 35 quadruples concyclic on every solution: "+string(allc)); print("vdim="+string(vdim(std(G)))); quit;')
open('/tmp/hept.sing', 'w').write(s + '\n' + '\n'.join(add))
print(subprocess.run(['Singular', '-q', '/tmp/hept.sing'], capture_output=True, text=True, stdin=subprocess.DEVNULL).stdout)
