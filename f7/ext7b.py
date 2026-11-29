# 7-point patterns all of whose 6-point subpatterns survived the algebraic filter (o6np.txt). No pentagon rule.
import pickle, itertools, collections
import ext7
from ext7 import canon, vertex_ok, pairs_ok, k4_ok, L
P6 = pickle.load(open('p6np.pkl','rb'))
st = {int(l.split()[0]): int(l.split()[1]) for l in open('o6np.txt')}
S6 = [P6[i] for i in sorted(st) if st[i] == 0]
C6 = {canon(p, 6) for p in S6}
print('surviving 6-patterns:', len(S6))
ext7.pent_ok = lambda lab, n, v: True
def sub(lab, drop):
    keep = [x for x in range(7) if x != drop]; m = {x: i for i, x in enumerate(keep)}
    return {(m[a], m[b]): l for (a, b), l in lab.items() if drop not in (a, b)}
seen = {}; raw = 0
for p in S6:
    for lab in ext7.extend(p):
        raw += 1
        if all(canon(sub(lab, d), 6) in C6 for d in range(7)):
            c = canon(lab, 7)
            seen.setdefault(c, lab)
print('raw', raw, '7-patterns with all 6-subpatterns surviving:', len(seen))
pickle.dump(list(seen.values()), open('p7.pkl', 'wb')); pickle.dump(S6, open('S6.pkl','wb'))
