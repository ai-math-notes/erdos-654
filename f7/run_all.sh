#!/bin/sh
# f(7) >= 4 pipeline (needs python3 + Singular >= 4.3.2, where sat() returns an ideal; about 2 min on 2 cores). Run inside this folder.
set -e
python3 patterns.py 6            # 6-point label patterns, conditions (a)(b)(c), no pentagon rule -> patterns_n6_nopent.pkl
python3 -c "import pickle; from ext7 import k4_ok; P=[p for p in pickle.load(open('patterns_n6_nopent.pkl','rb')) if k4_ok(p,6)]; print(len(P)); pickle.dump(P,open('p6np.pkl','wb'))"
python3 alg.py p6np.pkl 6 0 20000 > o6np.txt          # complex feasibility of every 6-pattern
awk '{print $2, $3}' o6np.txt | sort | uniq -c         # expect: 10091 infeasible, 45 dim0, 3 dim1
python3 ext7b.py                                       # 7-patterns whose 6-subpatterns all survive -> expect 2
python3 alg.py p7.pkl 7 0 10                           # expect one '1 -1' (infeasible) and one '0 0'
python3 hept.py                                        # the '0 0' one is the regular heptagon: all concyclic
# Independent route (direct 7-point algebra on all patterns, uses the pentagon rule for enumeration only):
# python3 patterns.py 6 pent; python3 ext7.py; python3 alg.py patterns_n7.pkl 7 0 200000 | awk '$2==0'
