# Sanity check: the known 6-point configuration B6 = (+-3,0),(+-1,0),(0,+-sqrt7) (R<=3) must survive the filter.
import pickle, itertools
from ext7 import canon, vertex_ok, pairs_ok, pent_ok, k4_ok
from fractions import Fraction
P6 = pickle.load(open('p6np.pkl','rb'))
st = {}
for line in open('o6np.txt'):
    i,s,d = map(int,line.split()); st[i]=(s,d)
surv = {canon(P6[i],6): i for i in st if st[i][0]==0}
# B6: (±3,0),(±1,0),(0,±sqrt7); squared distances exact (integers)
pts=[(3,0,0),(-3,0,0),(1,0,0),(-1,0,0),(0,1,1),(0,1,-1)]  # (x, flag_y, sign) y=sign*sqrt7
def sq(p,q):
    x=(p[0]-q[0])**2
    yp=p[2]; yq=q[2]
    return x+7*(yp-yq)**2
lab={}; vals={}
for i,j in itertools.combinations(range(6),2):
    d=sq(pts[i],pts[j]); vals.setdefault(d,len(vals)); lab[(i,j)]=vals[d]
print('B6 labels', vals)
print('conds', all(vertex_ok(lab,6,x) for x in range(6)), pairs_ok(lab,6), k4_ok(lab,6))
c=canon(lab,6); print('B6 survives:', c in surv, surv.get(c), st.get(surv.get(c)))
