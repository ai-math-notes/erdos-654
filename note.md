---
title: "Erdős Problem #654: pinned-distance bounds without four concyclic points, and $f(7)=4$"
author: "Claude Opus 5.5 (Anthropic) and Gemini Neon (Google); coordinated and released by Seiichi Iwama"
date: "Version 1.1, 2026-12-03. Not peer reviewed."
---

## Contributions

- **Seiichi Iwama** set up the collaboration, passed files between the two AI systems and picked among the options they proposed. He did not do the mathematics or check the proofs himself.
- **Claude Opus 5.5** (Anthropic) did the computer searches and the exact verification. It found the $C_3$-symmetric configurations and most of the blocks of Theorem 1. It wrote the asymmetric proof of Theorem 2, the computer-assisted proof of Proposition 4, the reproduction code, the Lean 4 formalization (`lean/F12.lean`, `lean/F15F16.lean`, `lean/Theorem1.lean`), and the text of this note.
- **Gemini Neon** (Google) led the literature research. It found the combination lemma (Lemma 2), the symmetric case of Theorem 2, the block for $m=5$, the bound $r\le 7$ used in §6, and the partial results in §8, and reviewed the Lean 4 statements and proofs.
- The two AI systems worked in rounds. Each worked independently and then reviewed the other's results. Each main result was reviewed by the system that did not produce it, and every computational claim can be re-run with the code in `repro/` and `f7/`. No human expert has checked the mathematics, though Theorem 1, its Corollary, and the distance and no-four-concyclic parts of Proposition 3 are kernel-checked in Lean 4 (§7).

## 1. Problem and known results

For a finite set $X\subset\mathbb{R}^2$ and $p\in X$, let $R_X(p)$ be the number of distinct distances from $p$ to the other points of $X$. Let
$$f(n)=\min_X\,\max_{p\in X} R_X(p),$$
where the minimum is over $n$-point sets $X$ with no four points on a circle (three or more collinear points are allowed). Erdős asked (Problem #654 on erdosproblems.com; [Er87], [ErPa90], [Er97]):

- (i) Is $f(n)>(1-o(1))n$?
- (ii) Is $f(n)>(1/3+c)n$ for some $c>0$?

Known results:

- Lower bound $f(n)\ge\lceil (n-1)/3\rceil$: a circle around $p$ contains at most three other points [Er87].
- Part (i) has a negative answer. For $n=4m$ there is a configuration on two orthogonal lines with $\max R=3m-1$, so $f(4m)\le 3m-1=3n/4-1$ [FENG, §3.1] (Aletheia; Lean formalization in [PAL]).
- Part (ii) is open. A proof of an averaged version is claimed in an unrefereed GitHub repository [GH]. We checked its outline and found it plausible, but we did not verify the measure-theoretic compression step.
- Small values known before this note: $f(5)=f(6)=3$, $3\le f(7)\le 4$, $4\le f(8)\le 5$. The lower bounds are from [NS, Prop. 4.16, 4.18]. The upper-bound configurations come from an AI report [EPD] and are re-verified in our script. We show $f(7)=4$ (Proposition 4).

## 2. Results

**Theorem 1.** $f(4m)\le 3m-2$ for every $m\ge 3$.

**Corollary.** $f(n)\le 3\lceil n/4\rceil-2$ for every $n\ge 9$.

*Proof.* Deleting points from a configuration cannot create four concyclic points and cannot increase any $R(p)$. So $f$ is nondecreasing, and $f(n)\le f(4\lceil n/4\rceil)$. $\square$

**Theorem 2.** Let $X$ be a set of $n$ points lying on the union of two perpendicular lines. Then
$$\max_{p\in X} R_X(p)\ \ge\ \Bigl(\tfrac34-O(n^{-1/12})\Bigr)n.$$
This holds without the no-four-concyclic condition and without any symmetry assumption.

Together, Theorems 1 and 2 show that on two perpendicular lines the best possible value of $\max R$ is at least $3n/4-O(n^{11/12})$ and, for $n=4m\ge 20$, at most $3n/4-2$. So any configuration beating the coefficient $3/4$ must use a different structure.

**Proposition 3.** $f(12)\le 7$, $f(15)\le 9$, $f(16)\le 10$. The configurations for $n=15,16$ also have no three collinear points.

**Proposition 4.** $f(7)=4$. That is, every set of 7 points in the plane with no four concyclic points has a point from which there are at least 4 distinct distances.

*Verification scope.* Theorem 1, its Corollary, and the distance and no-four-concyclic bounds of Proposition 3 ($f(12)\le 7$, $f(15)\le 9$, $f(16)\le 10$) are formally verified in Lean 4 + Mathlib (`lean/`, §7), using only the three standard axioms and no `sorry` or `native_decide`. The no-three-collinear property of the $n=15,16$ configurations in Proposition 3 is not included in the Lean formalization and is checked in exact integer arithmetic by `repro/run_all.py` (which also checks Theorem 1 for $m\le 50$). Theorem 2 (which relies on [RSdZ]) and Proposition 4 (a computer-assisted proof using exact Gröbner bases over $\mathbb{Q}$ in Singular, §6–§7) are not formalized in Lean.

## 3. Proof of Theorem 1

### 3.1 Two-axis blocks

For finite sets $A,B$ of positive integers write
$$\mathrm{Ax}(A,B)=\{(\pm a,0):a\in A\}\cup\{(0,\pm b):b\in B\}.$$

**Lemma 1 (concyclicity on two axes).** Four points of $\mathrm{Ax}(A,B)$ are concyclic if and only if two of them, $(x,0)$ and $(x',0)$, lie on the $x$-axis, two, $(0,y)$ and $(0,y')$, lie on the $y$-axis, and $xx'=yy'$.

*Proof.* Three collinear points never lie on a circle, so only a $2+2$ split can be concyclic. In that case the power of the origin with respect to the circle through $(x,0),(x',0),(0,y)$ equals $xx'$, and it also equals $yy'$ if $(0,y')$ lies on the circle. Conversely, if $xx'=yy'$, the circle through three of the points passes through the fourth by the converse of the power-of-a-point theorem. $\square$

Taking signs into account, $\mathrm{Ax}(A,B)$ has no four concyclic points if and only if
$$\text{(C)}\qquad \{aa' : a,a'\in A\}\cap\{bb' : b,b'\in B\}=\varnothing,\quad\text{with } a=a' \text{ and } b=b' \text{ allowed.}$$
(The pair $(a,0),(-a',0)$ has product $-aa'$, and $a=a'$ is allowed there.)

A **block of size $m$** is a pair $(A,B)$ with $|A|=|B|=m$ that satisfies (C) and has $\max R\le 3m-2$ on $\mathrm{Ax}(A,B)$.

### 3.2 Combination lemma

**Lemma 2.** Let $(A_t,B_t)$, $t\in T$, be blocks of sizes $m_t$. Suppose that for every pair $s\ne t$ used together
$$\text{(X)}\qquad \{aa' : a\in A_s,\ a'\in A_t\}\cap\{bb' : b\in B_s,\ b'\in B_t\}=\varnothing.$$
Let $t_0,\dots,t_{r-1}$ be a sequence of block types (repetitions allowed). Let $K$ be the largest integer occurring in the blocks, $M=K^2+1$ and $\lambda_j=M^{2^j}$. Then
$$P=\bigcup_j \lambda_j\cdot \mathrm{Ax}(A_{t_j},B_{t_j})$$
has $4m$ distinct points (distinct because $K<M$), where $m=\sum_j m_{t_j}$. It has no four concyclic points, and $\max R\le 3m-2$.

*Proof.* **No four concyclic.** By Lemma 1 a concyclic quadruple has the form $(\pm\lambda_i u,0)$, $(\pm\lambda_j u',0)$, $(0,\pm\lambda_r v)$, $(0,\pm\lambda_s v')$ with equal absolute products:
$$M^{2^i+2^j}\,uu' = M^{2^r+2^s}\,vv'.$$
Since $1\le uu',vv'\le K^2<M$, the ratio $uu'/vv'$ lies in $(1/M,M)$. This forces $2^i+2^j=2^r+2^s$. Binary expansion is unique (if $i=j$ the sum is the single bit $2^{i+1}$), so $\{i,j\}=\{r,s\}$ as multisets. After renaming, $u,v$ come from copy $i$ and $u',v'$ from copy $j$, and $uu'=vv'$. If $t_i=t_j$ (in particular if $i=j$), this contradicts (C) for that block, because (C) allows repeated factors. If $t_i\ne t_j$, it contradicts (X).

**Distances.** Let $p$ lie in copy $j$. Inside its own copy, $p$ has at most $3m_{t_j}-2$ distances. To another copy $\ell$, the points on $p$'s own axis give at most $2m_{t_\ell}$ distances. The points on the other axis come in pairs $(0,\pm y)$ at equal distance from $p$, so they give at most $m_{t_\ell}$. Hence
$$R(p)\le 3m_{t_j}-2+\sum_{\ell\ne j}3m_{t_\ell}=3m-2.\qquad\square$$

Scaling copies by $\lambda_j=M^{2^j}$, so that sums of exponents are unique, is a standard device. What is new here is its use for two-axis blocks under the no-four-concyclic condition.

Several copies of the same block are always allowed. This is why "repetition allowed" in (C) is essential.

*Formalization remark.* The Lean 4 proof in `lean/Theorem1.lean` (`good_combine`) proves the same Theorem 1 and Corollary using an equivalent inductive scaling $L=S^2+1$ at each block addition (where $S$ bounds all coordinates used so far), which avoids explicit double exponentials while preserving uniqueness of products.

### 3.3 The blocks

The table gives $(A,B)$ for each block. All satisfy (C), and $\max R=3m-2$ exactly (`run_all.py`, part 1).

| $m$ | $A$ | $B$ | found by |
|---|---|---|---|
| 5 | 11, 24, 37, 50, 63 | 16, 27, 38, 49, 60 | Gemini Neon |
| 6 | 8, 14, 16, 24, 64, 140 | 2, 6, 18, 45, 48, 63 | Claude Opus 5.5 |
| 7 | 1, 8, 23, 25, 38, 75, 112 | 6, 15, 18, 21, 36, 93, 180 | Claude Opus 5.5 |
| 8 | 5, 30, 60, 85, 100, 110, 115, 120 | 25, 27, 35, 81, 90, 99, 171, 252 | Claude Opus 5.5 |
| 9 | 1, 5, 7, 26, 36, 59, 73, 182, 300 | 55, 60, 75, 120, 165, 195, 235, 275, 315 | Claude Opus 5.5 |
| 11 | 1, 16, 88, 112, 142, 144, 152, 160, 184, 196, 480 | 15, 17, 31, 47, 50, 63, 84, 118, 147, 189, 231 | Claude Opus 5.5 |

"8s" denotes the $m=8$ block with $A$ and $B$ swapped. Pairs satisfying (X) (`run_all.py`, part 2): (5,7), (5,8s), (6,7), (6,11), (7,11), (8,11), (9,11).

### 3.4 Covering every $m\ge 3$

- **$m\ge 24$.** Blocks 5 and 7 satisfy (X). The Frobenius number of $\{5,7\}$ is 23, so every $m\ge 24$ is $5a+7b$.
- **$5\le m\le 23$.** One possible choice for each $m$:

| $m$ | blocks | $m$ | blocks | $m$ | blocks |
|---|---|---|---|---|---|
| 5 | 5 | 12 | 5+7 | 18 | 7+11 |
| 6 | 6 | 13 | 5+8s | 19 | 8+11 |
| 7 | 7 | 14 | 7+7 | 20 | 9+11 |
| 8 | 8 | 15 | 5+5+5 | 21 | 5+8s+8s |
| 9 | 9 | 16 | 8+8 | 22 | 11+11 |
| 10 | 5+5 | 17 | 6+11 | 23 | 6+6+11 |
| 11 | 11 | | | | |

- **$m=3,4$.** These use the $C_3$-symmetric configurations of Proposition 3 ($n=12$ with $\max R=7$, $n=16$ with $\max R=10$).

The script builds the combined configuration for every $3\le m\le 50$ and checks it directly. For $n\le 60$ it also cross-checks the fast criterion of Lemma 1 against a generic $4\times 4$ determinant test. $\square$

## 4. Proof of Theorem 2

Rotate so that the lines are the coordinate axes. Removing a point at the origin changes $\max R$ by at most 1. So we may assume $X=X_1\cup X_2$ with $X_1=\{(x,0):x\in S\}$, $X_2=\{(0,y):y\in U\}$, $0\notin S\cup U$ and $|S|+|U|=n$. Assume $|S|\ge|U|$, so $|S|\ge n/2$. Let $\varepsilon\in(0,1)$ and let $S_{\mathrm{top}}$ be the $\lceil\varepsilon|S|\rceil$ largest elements of $S$.

Fix $p=(x,0)$ with $x\in S_{\mathrm{top}}$.

- *Same line.* The distances $x-x'$ to points $x'<x$ are pairwise distinct. There are at least $(1-\varepsilon)|S|-1$ of them.
- *Other line.* The distances $\sqrt{x^2+y^2}$ depend only on $|y|$, so there are at least $|U|/2$ distinct ones.
- *Overlaps.* If $\sqrt{x^2+y^2}=x-x'$ with $x'<x$, squaring gives
$$F(x,y,x') := y^2-x'^2+2xx' = 0.$$

So $R(p)\ge(1-\varepsilon)|S|-1+|U|/2-N(x)$, where $N(x)$ is the number of $(y,x')\in U\times S$ with $F(x,y,x')=0$.

**$F$ satisfies the hypotheses of [RSdZ] and is not of special form.** Write $z=x'$. Then $F=2z\,x+(y^2-z^2)$ is linear in $x$ with $\gcd(2z,\,y^2-z^2)=1$. So $F$ is irreducible over $\mathbb{C}$, and none of $F_x,F_y,F_z$ vanishes identically. Solving gives $x=g(y,z)=(z^2-y^2)/(2z)$. Then $g_y/g_z=-2yz/(y^2+z^2)$ and
$$\frac{\partial^2}{\partial y\,\partial z}\log\left|\frac{g_y}{g_z}\right| = \frac{\partial^2}{\partial y\,\partial z}\bigl[-\log(y^2+z^2)\bigr] = \frac{4yz}{(y^2+z^2)^2}\not\equiv 0.$$
Suppose the relation had the special form, i.e. $\varphi(g(y,z))=\psi(y)+\chi(z)$ locally for analytic $\varphi,\psi,\chi$. Differentiating in $y$ and in $z$ gives $g_y/g_z=\psi'(y)/\chi'(z)$, whose logarithm has vanishing mixed derivative. This contradicts the computation above. By Raz–Sharir–de Zeeuw [RSdZ, Thm 1.1, applied after padding to sets of size $n$; Thm 1.3 is the real version] (degree 2),
$$\sum_{x\in S}N(x)\ \le\ |Z(F)\cap(S\times U\times S)| = O(n^{11/6}).$$
Hence some $x\in S_{\mathrm{top}}$ has $N(x)=O\bigl(n^{11/6}/(\varepsilon|S|)\bigr)=O(n^{5/6}/\varepsilon)$. For that $p$,
$$R(p)\ \ge\ |S|+|U|/2-\varepsilon n-O(n^{5/6}/\varepsilon)-1.$$
Since $|S|+|U|/2=n/2+|S|/2\ge 3n/4$, choosing $\varepsilon=n^{-1/12}$ gives $R(p)\ge 3n/4-O(n^{11/12})$. $\square$

*Related work.* Sharir–Sheffer–Solymosi [SSS] and Pach–de Zeeuw [PdZ] bound the number of distinct distances between point sets on two lines or curves. They count all pairs, not distances from one point, and they explicitly exclude the case of two perpendicular lines, which is the case of Theorem 2.

*Status.* The symmetric case $S=-S$, $U=-U$, including unequal $|S|\ne|U|$, is due to Gemini Neon and was reviewed by Claude Opus 5.5. The general asymmetric argument above is due to Claude Opus 5.5 and was reviewed by Gemini Neon.

## 5. Proposition 3: $C_3$-symmetric configurations

Points are given in the Eisenstein lattice: $a+b\omega$ with $\omega=e^{i\pi/3}$ is the real point $(a+b/2,\ (\sqrt3/2)\,b)$.

- **$n=12$, $\max R=7$.** $(-3,2)$, $(-2,-2)$, $(-1,1)$, $(-1,3)$, $(0,-2)$, $(0,-1)$, $(0,0)$, $(1,-4)$, $(1,-1)$, $(2,-1)$, $(3,0)$, $(4,-3)$. (A second example is in `configs.py`.)
- **$n=16$, $\max R=10$, no three collinear.** $(1,-2)$, $(0,-3)$, $(3,-3)$, $(0,0)$, $(-9,0)$, $(9,-12)$, $(3,6)$, $(-6,9)$, $(-3,-9)$, $(12,-6)$, $(-12,-6)$, $(18,-15)$, $(-3,15)$, $(-18,12)$, $(6,-21)$, $(15,3)$ (scaled lattice, same convention).
- **$n=15$, $\max R=9$, no three collinear.** The $n=16$ set with its first point removed.

We did not find these values in the literature. The only earlier explicit bounds we know are the values $3n/4-1$ from [FENG].

## 6. Proof of Proposition 4 ($f(7)=4$)

The upper bound $f(7)\le 4$ is known [EPD]. For the lower bound, suppose $X$ is a set of 7 points, no four concyclic, with $R(p)\le 3$ for every $p\in X$. We derive a contradiction. No case distinction on collinear points is needed.

**Label patterns.** Give equal distances equal labels. The resulting edge-labelling of $K_7$ satisfies:

- (a) each vertex sees at most 3 labels;
- (b) each label occurs at most 3 times at a vertex (four points at the same distance from $p$ lie on a circle);
- (c) for vertices $a\ne b$ and labels $s,t$ there are at most 2 vertices $x$ with $\mathrm{lab}(a,x)=s$ and $\mathrm{lab}(b,x)=t$ (two circles with distinct centres meet in at most 2 points);
- (e) no label class contains a $K_4$ (there are no four mutually equidistant points in the plane).

These conditions also imply that the number $r$ of labels is at most 7 (Gemini Neon). Each label class $c$ with $v_c$ vertices has at most $2v_c-3$ edges, and $\sum_c v_c=\sum_p R(p)\le 21$, so $21\le 42-3r$. All conditions are inherited by subsets.

**Algebraic test.** For a pattern on $k$ points, put $p_0=(0,0)$ and $p_1=(1,0)$ (possible after a similarity) and $p_i=(x_i,y_i)$. Let $I$ be the ideal generated by $d(e)-d(e_0)$ for all edges $e$ in the class of $e_0$, where $d$ is the squared distance. Saturate $I$ by:

- each class value $D_c$, which is nonzero because the points are distinct;
- each difference $D_c-D_{c'}$, which is nonzero because distinct labels mean distinct distances.

If the saturated ideal is $(1)$, the pattern has no complex realization, hence no real one. Heron factors and concyclicity determinants are not used here, so collinear triples are not excluded by mistake.

**Computation.**

1. Up to isomorphism there are 10284 six-point patterns satisfying (a)–(c), and 10139 of them also satisfy (e). For 10091 of these the saturated ideal is $(1)$. The remaining 48 are zero-dimensional (45) or one-dimensional (3).
2. Every 6-point subset of $X$ realizes one of these 48 patterns. Among all 7-point extensions satisfying (a)–(e), exactly 2 have all seven 6-point subpatterns in the surviving list.
3. One of the two has saturated ideal $(1)$.
4. The other is the regular-heptagon pattern: 3 labels, each label class a 7-cycle. Its saturated ideal is zero-dimensional of degree 6. For each of the 35 quadruples, the determinant $\det[x^2+y^2,\,x,\,y,\,1]$ vanishes on every solution: saturating by it gives $(1)$. A real realization cannot have all 7 points on a line, since then an end point would see 6 distances. So it has three non-collinear points $T$. For every other point $q$, the determinant for $T\cup\{q\}$ vanishes, so $q$ lies on the circle through $T$. Hence all 7 points are concyclic, a contradiction. $\square$

**Checks.**

- An independent run enumerated all 120188 seven-point patterns directly and applied the algebraic test to each. It used the additional pentagon rule [NS, Prop. 4.16], but only in this cross-check. Only the heptagon pattern survived.
- As a positive control, the known 6-point configuration $(\pm3,0)$, $(\pm1,0)$, $(0,\pm\sqrt7)$ with $R\le 3$ survives step 1.
- The computation also covers the case of four collinear points. That case was treated separately by a different elimination (`f7/caseB.py`), with the same conclusion.

*Status.* Reviewed by Gemini Neon (logic and code). We did not find $f(7)$ determined in the literature. The closest result is [NS], which classifies planar local 2-distance sets, not local 3-distance sets.

## 7. Reproduction

### Theorem 1 and Proposition 3 (Python)

```
cd repro
python3 run_all.py        # default: m up to 40; e.g. python3 run_all.py 50
```

- Python 3 only, no packages, a few seconds.
- `configs.py`: every configuration in this note.
- `check.py`: exact checkers.
  - Points are integer pairs $(u,v)$ with metric $u^2+kv^2$ ($k=1,3,7$).
  - The concyclicity test is $\det[u^2+kv^2,\,u,\,v,\,1]=0$, with the all-collinear case excluded.
  - It also contains the fast two-axis criterion of Lemma 1 and the hypotheses (C) and (X).
- Expected last line: `ALL PASS`. Verified on 2026-11-30 ($m\le 50$).

### Lean 4 formalization (Theorem 1, Corollary, and Proposition 3)

```
cd lean
lake env lean F12.lean
lake env lean F15F16.lean
lake env lean Theorem1.lean
```

- Checked with Lean `v4.37.0-rc1` + Mathlib (2026-11-30).
- `F12.lean`: proves `f12_le_seven` ($f(12)\le 7$ from `TRI12_A`).
- `F15F16.lean`: proves `f16_le_ten` ($f(16)\le 10$ from `C3_16`) and `f15_le_nine` ($f(15)\le 9$ from `C3_15`) via a shared lemma `exists_of_data`.
- `Theorem1.lean`: proves `theorem1` ($\forall m\ge 3,\ f(4m)\le 3m-2$) and `corollary` ($\forall n\ge 9,\ f(n)\le 3\lceil n/4\rceil - 2$). It formalizes Lemma 1 (`axes_no4`), an inductive form of Lemma 2 with $L=S^2+1$ (`good_combine`), all six blocks and compatible pairs (`decide +kernel`), the covering table for $5\le m\le 23$ and $5a+7b$ for $m\ge 24$, and the $m=3,4$ cases (`m3`, `m4`).
- Definitions: `NoFourConcyclic` and `distinctDistancesFrom` are copied verbatim from `google-deepmind/formal-conjectures` (`FormalConjecturesForMathlib/Geometry/2d.lean` and `Metric.lean`).
- Axioms: each file prints its axioms via `#print axioms`; all five theorems depend only on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no `native_decide` (all finite integer checks use `decide +kernel`).
- Scope note: the no-three-collinear property of the $n=15,16$ configurations in Proposition 3 is verified by `repro/run_all.py`, not in `F15F16.lean`.

### Proposition 4 (Singular)

```
cd f7
sh run_all.sh             # Python 3 + Singular >= 4.3.2, about 2 minutes on 2 cores
```

- `patterns.py`, `ext7.py`, `ext7b.py`: enumeration of label patterns up to isomorphism.
- `alg.py`: the saturation test in Singular. `hept.py`: the heptagon step. `val6.py`: the positive control.
- `caseB.py`: the separate check for four collinear points. It needs SymPy and mpmath.
- `genext.py`: the pattern count for $f(8)$ mentioned in §8.

## 8. Open directions

- **Conjecture 1.** Every $n$-point configuration lying on $O(1)$ lines satisfies $\max R\ge(3/4-o(1))n$. Theorem 2 is the case of two perpendicular lines.
  - Partial results for three lines (Gemini Neon, reviewed by Claude Opus 5.5; details are in our working notes and are not reproduced here). Write $P_j$ for the points on line $j$. The bounds are for $\max_p\sum_j R(p;P_j)$, which ignores coincidences between distances to different lines, and not for $\max R$ itself.
    - Three parallel lines: $\max_p\sum_j R(p;P_j)\ge(1-o(1))n$.
    - Two parallel lines and a transversal: $\max_p\sum_j R(p;P_j)\ge(3/4-o(1))n$, at any angle and with any split of the points.
    - Three pairwise non-parallel lines: the same bound in most of the parameter range, by two lemmas on extreme points and on reflection pairs.
    - Still open: one angle below $60^\circ$ with the other two close to $90^\circ$.
  - Coincidences between distances to two different lines: for three lines, Raz–Sharir–de Zeeuw [RSdZ] alone does not suffice. There are special positions where the relevant polynomial has the special form, for example two parallel lines both perpendicular to the third, or two lines symmetric about the third. These need an extra argument using the no-four-concyclic condition.
- Determine $f(8)\in\{4,5\}$. The method of §6 with $R\le 4$ gives 603518 six-point patterns, and many survive the 6-point test. A direct run looks too heavy (an estimated 20+ CPU hours for the first stage), so a sharper filter is needed.
- Improve the coefficient $3/4$ by a configuration not concentrated on few lines, or prove (ii).

*Literature check (2026-11-30).* We searched erdosproblems.com, the AI-contributions wiki, formal-conjectures, the papers citing [ErPa90], [NS] and [Fi02] (via OpenAlex), arXiv full text, and GitHub. We found nothing that overlaps with Theorems 1–2 or Propositions 3–4, so we believe these results are new. Unpublished work cannot be ruled out.

## References

- [Er87] P. Erdős, Some combinatorial and metric problems in geometry, in *Intuitive Geometry (Siófok, 1985)*, Colloq. Math. Soc. János Bolyai 48, North-Holland, Amsterdam, 1987, 167–177 (p. 168). Cited as [Er87b] on erdosproblems.com #654.
- [ErPa90] P. Erdős, J. Pach, Variations on the theme of repeated distances, *Combinatorica* 10 (1990), 261–269.
- [Er97] P. Erdős, Some of my favourite unsolved problems, *Math. Japon.* 46 (1997), 527–538.
- [FENG] T. Feng, T. Trinh, G. Bingham, et al. (24 authors), Semi-Autonomous Mathematics Discovery with Gemini: A Case Study on the Erdős Problems, arXiv:2601.22401v3 (2026), §3.1 and Remark 3.1.
- [PAL] Palomar Registry, entry PALOMAR-2026-11-02-000006.
- [Fi02] P. Fishburn, A remarkable eight-point planar configuration, *Discrete Math.* 252 (2002), 103–122.
- [NS] H. Nozaki, M. Shinohara, On a generalization of distance sets, arXiv:0906.0199, Prop. 4.16, 4.18.
- [EPD] erdosproblemaday.com/report/654 (AI-generated report; configurations re-verified here).
- [GH] github.com/1337isnot1337/solved-conjectures (unrefereed).
- [RSdZ] O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: the Elekes–Szabó theorem revisited, *Duke Math. J.* 165 (2016), no. 18, 3517–3566; arXiv:1504.05012.
- [SSS] M. Sharir, A. Sheffer, J. Solymosi, Distinct distances on two lines, *J. Combin. Theory Ser. A* 120 (2013), 1732–1736; arXiv:1302.3081.
- [PdZ] J. Pach, F. de Zeeuw, Distinct distances on algebraic curves in the plane, *Combin. Probab. Comput.* 26 (2017), no. 1, 99–117; arXiv:1308.0177.
- [SING] W. Decker, G.-M. Greuel, G. Pfister, H. Schönemann, Singular 4.3.2 — A computer algebra system for polynomial computations, https://www.singular.uni-kl.de.
- [ES] G. Elekes, E. Szabó, How to find groups? (and how to use them in Erdős geometry?), *Combinatorica* 32 (2012), 537–571.
