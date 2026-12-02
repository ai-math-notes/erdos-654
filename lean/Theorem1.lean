import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Erdős #654: Theorem 1 and its corollary

Theorem 1 of the note (github.com/ai-math-notes/erdos-654): for every `m ≥ 3` there are `4m`
points in the plane, no four on a circle, such that every point has at most `3m - 2` distinct
distances to the others. Corollary: for `n ≥ 9`, `f(n) ≤ 3⌈n/4⌉ - 2`.

Structure, following §3 of the note:
* `main_generic`: integer points with an embedding into `ℝ²`; turns integer checks into the
  statement about `NoFourConcyclic` and `distinctDistancesFrom`.
* `m = 3, 4`: the C₃-symmetric triangular-lattice sets (as in `F12.lean`, `F15F16.lean`).
* `axes_no4` (Lemma 1): on two axes, four concyclic points need a 2+2 split with `xx' = yy'`.
* `good_combine` (Lemma 2, in an inductive form): a block scaled by `L = S² + 1`, where `S`
  bounds everything so far, can be added. The note scales by `M^(2^j)`; any sufficiently fast
  growth works, and the inductive form is easier to formalize.
* `blk_*`, `ok_X`: the six blocks and the compatible pairs, checked by `decide +kernel`.
* `cover`: every `m ≥ 5` is a sum of compatible block sizes (table for `m ≤ 23`, `5a + 7b`
  beyond).

`NoFourConcyclic` and `distinctDistancesFrom` are copied from google-deepmind/formal-conjectures.
-/

open EuclideanGeometry Finset

namespace Erdos654T1

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

noncomputable def distinctDistancesFrom {X : Type*} [MetricSpace X] [DecidableEq X]
    (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

/-! ### A generic criterion -/

open Classical in
theorem main_generic (e : ℤ × ℤ → ℝ²) (D : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hD : ∀ p q, dist (e p) (e q) = Real.sqrt (D p q))
    (S : Finset (ℤ × ℤ)) (k : ℕ)
    (hpos : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < D p q)
    (h4 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∀ (o : ℝ²) (r : ℝ),
      dist (e a) o = r → dist (e b) o = r → dist (e c) o = r → dist (e d) o = r → False)
    (hdist : ∀ p ∈ S, ((S.erase p).image (D · p)).card ≤ k) :
    ∃ A : Finset ℝ², A.card = S.card ∧ NoFourConcyclic (A : Set ℝ²) ∧
      ∀ x ∈ A, distinctDistancesFrom A x ≤ k := by
  have hinj : Set.InjOn e (S : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    by_contra hne
    have h : (0 : ℝ) < D p q := by exact_mod_cast hpos p hp q hq hne
    have h0 : dist (e p) (e q) = 0 := by rw [hpq, dist_self]
    rw [hD, Real.sqrt_eq_zero'] at h0
    linarith
  have ne : ∀ p q : ℤ × ℤ, e p ≠ e q → p ≠ q := fun p q h hpq => h (congrArg e hpq)
  refine ⟨S.image e, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro T hT h4' hcos
    obtain ⟨o, r, hor⟩ := hcos
    have hfin : T.Finite := (S.image e).finite_toSet.subset hT
    have hF : hfin.toFinset.card = 3 + 1 := by rw [← Set.ncard_eq_toFinset_card T hfin, h4']
    obtain ⟨a, t, hat, hins, ht⟩ := Finset.card_eq_succ.mp hF
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht
    have mem : ∀ w ∈ (insert a {x, y, z} : Finset ℝ²), w ∈ T := fun w hw => by
      rw [hins] at hw; exact hfin.mem_toFinset.mp hw
    have inA : ∀ w ∈ (insert a {x, y, z} : Finset ℝ²), ∃ q ∈ S, e q = w := fun w hw => by
      have := hT (mem w hw); simpa using this
    have ma := mem a (by simp); have mx := mem x (by simp)
    have my := mem y (by simp); have mz := mem z (by simp)
    obtain ⟨qa, hqa, rfl⟩ := inA a (by simp)
    obtain ⟨qx, hqx, rfl⟩ := inA x (by simp)
    obtain ⟨qy, hqy, rfl⟩ := inA y (by simp)
    obtain ⟨qz, hqz, rfl⟩ := inA z (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
    exact h4 qa hqa qx hqx qy hqy qz hqz (ne _ _ hat.1) (ne _ _ hat.2.1) (ne _ _ hat.2.2)
      (ne _ _ hxy) (ne _ _ hxz) (ne _ _ hyz) o r (hor _ ma) (hor _ mx) (hor _ my) (hor _ mz)
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    unfold distinctDistancesFrom
    calc _ ≤ (((S.erase p).image (D · p)).image (fun z : ℤ => Real.sqrt z)).card := by
          apply Finset.card_le_card
          intro d hd
          simp only [Finset.mem_image, Finset.mem_erase] at hd ⊢
          obtain ⟨u, ⟨hu, q, hq, rfl⟩, rfl⟩ := hd
          exact ⟨D q p, ⟨q, ⟨fun h => hu (congrArg e h), hq⟩, rfl⟩, (hD q p).symm⟩
      _ ≤ ((S.erase p).image (D · p)).card := Finset.card_image_le
      _ ≤ k := hdist p hp

/-! ### Triangular-lattice embedding (n = 12, 16) -/

def sqd3 (p q : ℤ × ℤ) : ℤ := (p.1 - q.1) ^ 2 + 3 * (p.2 - q.2) ^ 2

def det3 (p q s : ℤ × ℤ) : ℤ := p.1 * (q.2 - s.2) - p.2 * (q.1 - s.1) + (q.1 * s.2 - q.2 * s.1)

def nrm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 3 * p.2 ^ 2

def K (a b c d : ℤ × ℤ) : ℤ :=
  det3 b c d * nrm a - det3 a c d * nrm b + det3 a b d * nrm c - det3 a b c * nrm d

noncomputable def ι3 (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), Real.sqrt 3 * p.2]

lemma dist_sq_ι3 (p : ℤ × ℤ) (o : ℝ²) :
    dist (ι3 p) o ^ 2 = ((p.1 : ℝ) - o 0) ^ 2 + (Real.sqrt 3 * p.2 - o 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp [ι3]

lemma dist_ι3 (p q : ℤ × ℤ) : dist (ι3 p) (ι3 q) = Real.sqrt (sqd3 p q) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_ι3]
  congr 1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [ι3, sqd3, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination ((p.2 : ℝ) - q.2) ^ 2 * h3

lemma key_real (x1 y1 x2 y2 x3 y3 x4 y4 o0 o1 r s : ℝ) (hs : s ^ 2 = 3)
    (e1 : (x1 - o0) ^ 2 + (s * y1 - o1) ^ 2 = r ^ 2)
    (e2 : (x2 - o0) ^ 2 + (s * y2 - o1) ^ 2 = r ^ 2)
    (e3 : (x3 - o0) ^ 2 + (s * y3 - o1) ^ 2 = r ^ 2)
    (e4 : (x4 - o0) ^ 2 + (s * y4 - o1) ^ 2 = r ^ 2) :
    (x2 * (y3 - y4) - y2 * (x3 - x4) + (x3 * y4 - y3 * x4)) * (x1 ^ 2 + 3 * y1 ^ 2)
      - (x1 * (y3 - y4) - y1 * (x3 - x4) + (x3 * y4 - y3 * x4)) * (x2 ^ 2 + 3 * y2 ^ 2)
      + (x1 * (y2 - y4) - y1 * (x2 - x4) + (x2 * y4 - y2 * x4)) * (x3 ^ 2 + 3 * y3 ^ 2)
      - (x1 * (y2 - y3) - y1 * (x2 - x3) + (x2 * y3 - y2 * x3)) * (x4 ^ 2 + 3 * y4 ^ 2) = 0 := by
  linear_combination
    (x2 * (y3 - y4) - y2 * (x3 - x4) + (x3 * y4 - y3 * x4)) * e1
    - (x1 * (y3 - y4) - y1 * (x3 - x4) + (x3 * y4 - y3 * x4)) * e2
    + (x1 * (y2 - y4) - y1 * (x2 - x4) + (x2 * y4 - y2 * x4)) * e3
    - (x1 * (y2 - y3) - y1 * (x2 - x3) + (x2 * y3 - y2 * x3)) * e4
    - ((x2 * (y3 - y4) - y2 * (x3 - x4) + (x3 * y4 - y3 * x4)) * y1 ^ 2
      - (x1 * (y3 - y4) - y1 * (x3 - x4) + (x3 * y4 - y3 * x4)) * y2 ^ 2
      + (x1 * (y2 - y4) - y1 * (x2 - x4) + (x2 * y4 - y2 * x4)) * y3 ^ 2
      - (x1 * (y2 - y3) - y1 * (x2 - x3) + (x2 * y3 - y2 * x3)) * y4 ^ 2) * hs

lemma not_cospherical4 (a b c d : ℤ × ℤ) (o : ℝ²) (r : ℝ)
    (ha : dist (ι3 a) o = r) (hb : dist (ι3 b) o = r) (hc : dist (ι3 c) o = r)
    (hd : dist (ι3 d) o = r) (hK : K a b c d ≠ 0) : False := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : ∀ p : ℤ × ℤ, dist (ι3 p) o = r →
      ((p.1 : ℝ) - o 0) ^ 2 + (Real.sqrt 3 * p.2 - o 1) ^ 2 = r ^ 2 := by
    intro p hp; rw [← dist_sq_ι3, hp]
  have hR := key_real _ _ _ _ _ _ _ _ _ _ _ _ h3 (e a ha) (e b hb) (e c hc) (e d hd)
  apply hK
  have : (K a b c d : ℝ) = 0 := by
    rw [← hR]; simp only [K, det3, nrm]; push_cast; ring
  exact_mod_cast this

theorem of_tri (S : Finset (ℤ × ℤ)) (k : ℕ)
    (hpos : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < sqd3 p q)
    (hdist : ∀ p ∈ S, ((S.erase p).image (sqd3 · p)).card ≤ k)
    (hK : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → K a b c d ≠ 0) :
    ∃ A : Finset ℝ², A.card = S.card ∧ NoFourConcyclic (A : Set ℝ²) ∧
      ∀ x ∈ A, distinctDistancesFrom A x ≤ k :=
  main_generic ι3 sqd3 dist_ι3 S k hpos
    (fun a ha b hb c hc d hd h1 h2 h3 h4 h5 h6 o r ea eb ec ed =>
      not_cospherical4 a b c d o r ea eb ec ed (hK a ha b hb c hc d hd h1 h2 h3 h4 h5 h6)) hdist

/-! ### Two axes: Lemma 1 -/

def sqd1 (p q : ℤ × ℤ) : ℤ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

noncomputable def ι1 (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

lemma dist_sq_ι1 (p : ℤ × ℤ) (o : ℝ²) :
    dist (ι1 p) o ^ 2 = ((p.1 : ℝ) - o 0) ^ 2 + ((p.2 : ℝ) - o 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp [ι1]

lemma dist_ι1 (p q : ℤ × ℤ) : dist (ι1 p) (ι1 q) = Real.sqrt (sqd1 p q) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_ι1]
  congr 1
  simp only [ι1, sqd1, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

lemma sqd1_pos (p q : ℤ × ℤ) (h : p ≠ q) : 0 < sqd1 p q := by
  unfold sqd1
  rcases lt_or_eq_of_le (add_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2))) with h' | h'
  · exact h'
  · exfalso; apply h
    have h1 : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (by linarith) (by linarith)

/-- Points `(±a, 0)` for `a ∈ A` and `(0, ±b)` for `b ∈ B`. -/
def axZ (A B : Finset ℕ) : Finset (ℤ × ℤ) :=
  A.image (fun a : ℕ => ((a : ℤ), (0 : ℤ))) ∪ A.image (fun a : ℕ => (-(a : ℤ), (0 : ℤ))) ∪
    B.image (fun b : ℕ => ((0 : ℤ), (b : ℤ))) ∪ B.image (fun b : ℕ => ((0 : ℤ), -(b : ℤ)))

lemma mem_axZ {A B : Finset ℕ} {p : ℤ × ℤ} :
    p ∈ axZ A B ↔ (p.2 = 0 ∧ p.1.natAbs ∈ A) ∨ (p.1 = 0 ∧ p.2.natAbs ∈ B) := by
  obtain ⟨x, y⟩ := p
  simp only [axZ, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro (((⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) | ⟨b, hb, rfl, rfl⟩) | ⟨b, hb, rfl, rfl⟩)
    · left; simpa using ha
    · left; simpa using ha
    · right; simpa using hb
    · right; simpa using hb
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rcases Int.natAbs_eq x with hx | hx
      · exact Or.inl (Or.inl (Or.inl ⟨_, h, hx.symm, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨_, h, hx.symm, rfl⟩))
    · rcases Int.natAbs_eq y with hy | hy
      · exact Or.inl (Or.inr ⟨_, h, rfl, hy.symm⟩)
      · exact Or.inr ⟨_, h, rfl, hy.symm⟩

lemma root_pair {u v s c : ℝ} (huv : u ≠ v) (hu : u ^ 2 - 2 * s * u + c = 0)
    (hv : v ^ 2 - 2 * s * v + c = 0) : u + v = 2 * s ∧ u * v = c := by
  have h : (u - v) * (u + v - 2 * s) = 0 := by linear_combination hu - hv
  have hs : u + v = 2 * s := by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) huv
    · linarith
  exact ⟨hs, by have : v = 2 * s - u := by linarith
                subst this; linear_combination -hu⟩

/-- Lemma 1 (one direction): if no product `a a'` equals a product `b b'`, the two-axis set has
no four concyclic points. -/
lemma axes_no4 (A B : Finset ℕ) (hB : ∀ b ∈ B, 0 < b)
    (hC : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a * a' ≠ b * b')
    (Q : Finset (ℤ × ℤ)) (hQ : Q ⊆ axZ A B) (h4 : Q.card = 4) (o : ℝ²) (r : ℝ)
    (hcirc : ∀ p ∈ Q, dist (ι1 p) o = r) : False := by
  set c : ℝ := o 0 ^ 2 + o 1 ^ 2 - r ^ 2
  have eq : ∀ p ∈ Q, ((p.1 : ℝ) - o 0) ^ 2 + ((p.2 : ℝ) - o 1) ^ 2 = r ^ 2 := by
    intro p hp; rw [← dist_sq_ι1, hcirc p hp]
  -- points on the x-axis and on the y-axis
  set Qx := Q.filter (fun p => p.2 = 0)
  set Qy := Q.filter (fun p => p.2 ≠ 0)
  have hxy : Qx.card + Qy.card = 4 := by
    rw [← h4]; exact Finset.card_filter_add_card_filter_not _
  have xeq : ∀ p ∈ Qx, (p.1 : ℝ) ^ 2 - 2 * o 0 * p.1 + c = 0 ∧ p.2 = 0 := by
    intro p hp
    obtain ⟨hp, h2⟩ := Finset.mem_filter.mp hp
    have := eq p hp; rw [h2] at this; push_cast at this
    exact ⟨by simp only [c]; linear_combination this, h2⟩
  have yeq : ∀ p ∈ Qy, (p.2 : ℝ) ^ 2 - 2 * o 1 * p.2 + c = 0 ∧ p.1 = 0 := by
    intro p hp
    obtain ⟨hp, h2⟩ := Finset.mem_filter.mp hp
    have h1 : p.1 = 0 := by
      rcases mem_axZ.mp (hQ hp) with h | h
      · exact absurd h.1 h2
      · exact h.1
    have := eq p hp; rw [h1] at this; push_cast at this
    exact ⟨by simp only [c]; linear_combination this, h1⟩
  -- at most two points on each axis
  have x_le : Qx.card ≤ 2 := by
    by_contra hlt
    obtain ⟨p, hp, q, hq, s, hs, hpq, hps, hqs⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hlt)
    have d : ∀ {p q : ℤ × ℤ}, p ∈ Qx → q ∈ Qx → p ≠ q → (p.1 : ℝ) ≠ q.1 := by
      intro p q hp hq hpq h
      apply hpq; exact Prod.ext (by exact_mod_cast h) (by rw [(xeq p hp).2, (xeq q hq).2])
    have h1 := root_pair (d hp hq hpq) (xeq p hp).1 (xeq q hq).1
    have h2 := root_pair (d hp hs hps) (xeq p hp).1 (xeq s hs).1
    exact d hq hs hqs (by linarith [h1.1, h2.1])
  have y_le : Qy.card ≤ 2 := by
    by_contra hlt
    obtain ⟨p, hp, q, hq, s, hs, hpq, hps, hqs⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hlt)
    have d : ∀ {p q : ℤ × ℤ}, p ∈ Qy → q ∈ Qy → p ≠ q → (p.2 : ℝ) ≠ q.2 := by
      intro p q hp hq hpq h
      apply hpq; exact Prod.ext (by rw [(yeq p hp).2, (yeq q hq).2]) (by exact_mod_cast h)
    have h1 := root_pair (d hp hq hpq) (yeq p hp).1 (yeq q hq).1
    have h2 := root_pair (d hp hs hps) (yeq p hp).1 (yeq s hs).1
    exact d hq hs hqs (by linarith [h1.1, h2.1])
  -- so exactly two on each axis, and the products agree
  obtain ⟨p, q, hpq, hPx⟩ := Finset.card_eq_two.mp (show Qx.card = 2 by omega)
  obtain ⟨s, t, hst, hPy⟩ := Finset.card_eq_two.mp (show Qy.card = 2 by omega)
  have hp : p ∈ Qx := by rw [hPx]; simp
  have hq : q ∈ Qx := by rw [hPx]; simp
  have hs : s ∈ Qy := by rw [hPy]; simp
  have ht : t ∈ Qy := by rw [hPy]; simp
  have dx : (p.1 : ℝ) ≠ q.1 := fun h =>
    hpq (Prod.ext (by exact_mod_cast h) (by rw [(xeq p hp).2, (xeq q hq).2]))
  have dy : (s.2 : ℝ) ≠ t.2 := fun h =>
    hst (Prod.ext (by rw [(yeq s hs).2, (yeq t ht).2]) (by exact_mod_cast h))
  have e1 := (root_pair dx (xeq p hp).1 (xeq q hq).1).2
  have e2 := (root_pair dy (yeq s hs).1 (yeq t ht).1).2
  have hZ : p.1 * q.1 = s.2 * t.2 := by exact_mod_cast e1.trans e2.symm
  have hN : p.1.natAbs * q.1.natAbs = s.2.natAbs * t.2.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hZ]
  have mA : ∀ w ∈ Qx, w.1.natAbs ∈ A := fun w hw => by
    rcases mem_axZ.mp (hQ (Finset.mem_filter.mp hw).1) with h | h
    · exact h.2
    · exact absurd (hB _ h.2) (by rw [(xeq w hw).2]; simp)
  have mB : ∀ w ∈ Qy, w.2.natAbs ∈ B := fun w hw => by
    rcases mem_axZ.mp (hQ (Finset.mem_filter.mp hw).1) with h | h
    · exact absurd h.1 (Finset.mem_filter.mp hw).2
    · exact h.2
  exact hC _ (mA p hp) _ (mA q hq) _ (mB s hs) _ (mB t ht) hN

theorem of_axes (A B : Finset ℕ) (k : ℕ) (hB : ∀ b ∈ B, 0 < b)
    (hC : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a * a' ≠ b * b')
    (hdist : ∀ p ∈ axZ A B, (((axZ A B).erase p).image (sqd1 · p)).card ≤ k) :
    ∃ P : Finset ℝ², P.card = (axZ A B).card ∧ NoFourConcyclic (P : Set ℝ²) ∧
      ∀ x ∈ P, distinctDistancesFrom P x ≤ k := by
  refine main_generic ι1 sqd1 dist_ι1 (axZ A B) k (fun p _ q _ h => sqd1_pos p q h) ?_ hdist
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd o r ea eb ec ed
  refine axes_no4 A B hB hC {a, b, c, d} ?_ ?_ o r ?_
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

lemma card_axZ (A B : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    (axZ A B).card = 2 * A.card + 2 * B.card := by
  unfold axZ
  have i1 : Function.Injective (fun a : ℕ => ((a : ℤ), (0 : ℤ))) := fun a b h => by
    simpa using congrArg Prod.fst h
  have i2 : Function.Injective (fun a : ℕ => (-(a : ℤ), (0 : ℤ))) := fun a b h => by
    simpa using congrArg Prod.fst h
  have i3 : Function.Injective (fun b : ℕ => ((0 : ℤ), (b : ℤ))) := fun a b h => by
    simpa using congrArg Prod.snd h
  have i4 : Function.Injective (fun b : ℕ => ((0 : ℤ), -(b : ℤ))) := fun a b h => by
    simpa using congrArg Prod.snd h
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2, Finset.card_image_of_injective _ i3,
    Finset.card_image_of_injective _ i4]
  · ring
  · rw [Finset.disjoint_left]; intro p hp hq
    simp only [Finset.mem_image] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp; obtain ⟨b, hb, hb'⟩ := hq
    simp only [Prod.mk.injEq] at hb'; have := hA a ha; omega
  · rw [Finset.disjoint_left]; intro p hp hq
    simp only [Finset.mem_union, Finset.mem_image] at hp hq
    obtain ⟨b, hb, rfl⟩ := hq
    rcases hp with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ <;> simp only [Prod.mk.injEq] at h <;>
      have := hB b hb <;> omega
  · rw [Finset.disjoint_left]; intro p hp hq
    simp only [Finset.mem_union, Finset.mem_image] at hp hq
    obtain ⟨b, hb, rfl⟩ := hq
    rcases hp with (⟨a, ha, h⟩ | ⟨a, ha, h⟩) | ⟨a, ha, h⟩ <;> simp only [Prod.mk.injEq] at h <;>
      first | (have := hA a ha; omega) | (have := hB b hb; omega)

/-! ### Counting distances on two axes -/

lemma axZ_union (A A' B B' : Finset ℕ) : axZ (A ∪ A') (B ∪ B') = axZ A B ∪ axZ A' B' := by
  ext p; simp only [Finset.mem_union, mem_axZ]; tauto

/-- From a point on the x-axis, a two-axis set `Ax(A, B)` shows at most `2|A| + |B|` distances. -/
lemma card_dist_x (A B : Finset ℕ) (p : ℤ × ℤ) (hp : p.2 = 0) :
    ((axZ A B).image (sqd1 · p)).card ≤ 2 * A.card + B.card := by
  unfold axZ
  simp only [Finset.image_union, Finset.image_image]
  have h : (B.image ((sqd1 · p) ∘ fun b : ℕ => ((0 : ℤ), -(b : ℤ)))) =
      B.image ((sqd1 · p) ∘ fun b : ℕ => ((0 : ℤ), (b : ℤ))) := by
    congr 1; funext b; simp [sqd1, hp]
  rw [h, Finset.union_assoc _ (B.image _), Finset.union_self]
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have := Finset.card_image_le (s := A) (f := (sqd1 · p) ∘ fun a : ℕ => ((a : ℤ), (0 : ℤ)))
  have := Finset.card_image_le (s := A) (f := (sqd1 · p) ∘ fun a : ℕ => (-(a : ℤ), (0 : ℤ)))
  have := Finset.card_image_le (s := B) (f := (sqd1 · p) ∘ fun b : ℕ => ((0 : ℤ), (b : ℤ)))
  omega

/-- From a point on the y-axis, at most `|A| + 2|B|` distances. -/
lemma card_dist_y (A B : Finset ℕ) (p : ℤ × ℤ) (hp : p.1 = 0) :
    ((axZ A B).image (sqd1 · p)).card ≤ A.card + 2 * B.card := by
  unfold axZ
  simp only [Finset.image_union, Finset.image_image]
  have h : (A.image ((sqd1 · p) ∘ fun a : ℕ => (-(a : ℤ), (0 : ℤ)))) =
      A.image ((sqd1 · p) ∘ fun a : ℕ => ((a : ℤ), (0 : ℤ))) := by
    congr 1; funext a; simp [sqd1, hp]
  rw [h, Finset.union_self]
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have := Finset.card_image_le (s := A) (f := (sqd1 · p) ∘ fun a : ℕ => ((a : ℤ), (0 : ℤ)))
  have := Finset.card_image_le (s := B) (f := (sqd1 · p) ∘ fun b : ℕ => ((0 : ℤ), (b : ℤ)))
  have := Finset.card_image_le (s := B) (f := (sqd1 · p) ∘ fun b : ℕ => ((0 : ℤ), -(b : ℤ)))
  omega

lemma card_dist_axis (A B : Finset ℕ) (m : ℕ) (hA : A.card = m) (hB : B.card = m)
    (p : ℤ × ℤ) (hp : p.1 = 0 ∨ p.2 = 0) : ((axZ A B).image (sqd1 · p)).card ≤ 3 * m := by
  rcases hp with hp | hp
  · have := card_dist_y A B p hp; omega
  · have := card_dist_x A B p hp; omega

/-! ### Scaling -/

def scl (L : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := ((L : ℤ) * p.1, (L : ℤ) * p.2)

lemma axZ_scale (L : ℕ) (A B : Finset ℕ) :
    axZ (A.image (L * ·)) (B.image (L * ·)) = (axZ A B).image (scl L) := by
  have e1 : ((fun a : ℕ => ((a : ℤ), (0 : ℤ))) ∘ (L * ·)) =
      scl L ∘ (fun a : ℕ => ((a : ℤ), (0 : ℤ))) := by funext a; simp [scl]
  have e2 : ((fun a : ℕ => (-(a : ℤ), (0 : ℤ))) ∘ (L * ·)) =
      scl L ∘ (fun a : ℕ => (-(a : ℤ), (0 : ℤ))) := by funext a; simp [scl]
  have e3 : ((fun b : ℕ => ((0 : ℤ), (b : ℤ))) ∘ (L * ·)) =
      scl L ∘ (fun b : ℕ => ((0 : ℤ), (b : ℤ))) := by funext a; simp [scl]
  have e4 : ((fun b : ℕ => ((0 : ℤ), -(b : ℤ))) ∘ (L * ·)) =
      scl L ∘ (fun b : ℕ => ((0 : ℤ), -(b : ℤ))) := by funext a; simp [scl]
  unfold axZ
  simp only [Finset.image_union, Finset.image_image, e1, e2, e3, e4]

lemma scl_inj {L : ℕ} (hL : 0 < L) : Function.Injective (scl L) := by
  intro p q h
  simp only [scl, Prod.mk.injEq] at h
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  exact Prod.ext (mul_left_cancel₀ hL' h.1) (mul_left_cancel₀ hL' h.2)

lemma sqd1_scl (L : ℕ) (p q : ℤ × ℤ) : sqd1 (scl L p) (scl L q) = (L : ℤ) ^ 2 * sqd1 p q := by
  simp only [sqd1, scl]; ring

lemma dist_scale {L : ℕ} (hL : 0 < L) (A B : Finset ℕ) (k : ℕ)
    (h : ∀ p ∈ axZ A B, (((axZ A B).erase p).image (sqd1 · p)).card ≤ k) :
    ∀ p ∈ axZ (A.image (L * ·)) (B.image (L * ·)),
      (((axZ (A.image (L * ·)) (B.image (L * ·))).erase p).image (sqd1 · p)).card ≤ k := by
  rw [axZ_scale]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  rw [← Finset.image_erase (scl_inj hL), Finset.image_image]
  have : ((sqd1 · (scl L q)) ∘ scl L) = (fun z => (L : ℤ) ^ 2 * z) ∘ (sqd1 · q) := by
    funext x; simp [sqd1_scl]
  rw [this, ← Finset.image_image]
  exact Finset.card_image_le.trans (h q hq)

/-! ### Blocks -/

/-- The six blocks of Theorem 1 and the swapped `m = 8` block: indices 0..6 are
`5, 6, 7, 8, 8s, 9, 11`. -/
def bA : Fin 7 → Finset ℕ
  | 0 => {11, 24, 37, 50, 63}
  | 1 => {8, 14, 16, 24, 64, 140}
  | 2 => {1, 8, 23, 25, 38, 75, 112}
  | 3 => {5, 30, 60, 85, 100, 110, 115, 120}
  | 4 => {25, 27, 35, 81, 90, 99, 171, 252}
  | 5 => {1, 5, 7, 26, 36, 59, 73, 182, 300}
  | 6 => {1, 16, 88, 112, 142, 144, 152, 160, 184, 196, 480}

def bB : Fin 7 → Finset ℕ
  | 0 => {16, 27, 38, 49, 60}
  | 1 => {2, 6, 18, 45, 48, 63}
  | 2 => {6, 15, 18, 21, 36, 93, 180}
  | 3 => {25, 27, 35, 81, 90, 99, 171, 252}
  | 4 => {5, 30, 60, 85, 100, 110, 115, 120}
  | 5 => {55, 60, 75, 120, 165, 195, 235, 275, 315}
  | 6 => {15, 17, 31, 47, 50, 63, 84, 118, 147, 189, 231}

def sz (t : Fin 7) : ℕ := (bA t).card

/-- Products across two blocks never agree (for `t = t'` this is condition (C) of the block). -/
def X (t t' : Fin 7) : Prop :=
  ∀ u ∈ bA t', ∀ x ∈ bA t, ∀ v ∈ bB t', ∀ y ∈ bB t, u * x ≠ v * y

instance (t t' : Fin 7) : Decidable (X t t') := by unfold X; infer_instance

lemma X_symm {t t' : Fin 7} (h : X t t') : X t' t := by
  intro u hu x hx v hv y hy e
  exact h x hx u hu y hy v hv (by rw [mul_comm x, mul_comm y]; exact e)

lemma blk_bound : ∀ t, (∀ u ∈ bA t, 1 ≤ u ∧ u ≤ 480) ∧ (∀ v ∈ bB t, 1 ≤ v ∧ v ≤ 480) := by
  decide +kernel

lemma blk_card : ∀ t, (bB t).card = sz t ∧ 1 ≤ sz t := by decide +kernel

lemma blk_dist : ∀ t, ∀ p ∈ axZ (bA t) (bB t),
    (((axZ (bA t) (bB t)).erase p).image (sqd1 · p)).card ≤ 3 * sz t - 2 := by
  decide +kernel

/-- Pairs of blocks that may be combined: each block with itself, and the pairs
(5,7), (5,8s), (6,7), (6,11), (7,11), (8,11), (9,11). -/
def okb (t t' : Fin 7) : Bool :=
  t == t' || [(0, 2), (0, 4), (1, 2), (1, 6), (2, 6), (3, 6), (5, 6)].contains (t, t') ||
    [(0, 2), (0, 4), (1, 2), (1, 6), (2, 6), (3, 6), (5, 6)].contains (t', t)

lemma ok_X : ∀ t t', okb t t' = true → X t t' := by decide +kernel

/-! ### Combining blocks -/

/-- `(A, B)` gives a valid two-axis configuration with `4m` points and `max R ≤ 3m - 2`, and can
still be combined with every block type in `T`. -/
structure Good (A B : Finset ℕ) (m : ℕ) (T : List (Fin 7)) : Prop where
  posA : ∀ a ∈ A, 0 < a
  posB : ∀ b ∈ B, 0 < b
  cardA : A.card = m
  cardB : B.card = m
  one_le : 1 ≤ m
  condC : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a * a' ≠ b * b'
  dist : ∀ p ∈ axZ A B, (((axZ A B).erase p).image (sqd1 · p)).card ≤ 3 * m - 2
  cross : ∀ t ∈ T, ∀ u ∈ bA t, ∀ x ∈ A, ∀ v ∈ bB t, ∀ y ∈ B, u * x ≠ v * y

lemma good_block (t : Fin 7) (T : List (Fin 7)) (hT : ∀ t'' ∈ T, X t t'') :
    Good (bA t) (bB t) (sz t) T where
  posA a ha := ((blk_bound t).1 a ha).1
  posB b hb := ((blk_bound t).2 b hb).1
  cardA := rfl
  cardB := (blk_card t).1
  one_le := (blk_card t).2
  condC a ha a' ha' b hb b' hb' := ok_X t t (by simp [okb]) a ha a' ha' b hb b' hb'
  dist := blk_dist t
  cross t'' ht'' := hT t'' ht''

lemma uniq {L i j P Q : ℕ} (hP1 : 1 ≤ P) (hPL : P < L) (hQ1 : 1 ≤ Q) (hQL : Q < L)
    (h : L ^ i * P = L ^ j * Q) : i = j ∧ P = Q := by
  have hL : 0 < L := by omega
  have key : ∀ {i j P Q : ℕ}, 1 ≤ Q → P < L → i < j → L ^ i * P < L ^ j * Q := by
    intro i j P Q hQ hP hij
    calc L ^ i * P < L ^ i * L := Nat.mul_lt_mul_of_pos_left hP (pow_pos hL _)
      _ = L ^ (i + 1) := (pow_succ _ _).symm
      _ ≤ L ^ j := Nat.pow_le_pow_right hL hij
      _ ≤ L ^ j * Q := Nat.le_mul_of_pos_right _ hQ
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (key hQ1 hPL hij).ne
  · exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hL _) h⟩
  · exact absurd h.symm (key hP1 hQL hij).ne

lemma rep {A Ab : Finset ℕ} {L S : ℕ} (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ S)
    (hAb : ∀ u ∈ Ab, 1 ≤ u ∧ u ≤ S) {z : ℕ} (hz : z ∈ A ∪ Ab.image (L * ·)) :
    ∃ e w, z = L ^ e * w ∧ 1 ≤ w ∧ w ≤ S ∧ ((e = 0 ∧ w ∈ A) ∨ (e = 1 ∧ w ∈ Ab)) := by
  rcases Finset.mem_union.mp hz with h | h
  · exact ⟨0, z, by simp, (hA z h).1, (hA z h).2, Or.inl ⟨rfl, h⟩⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
    exact ⟨1, u, by simp, (hAb u hu).1, (hAb u hu).2, Or.inr ⟨rfl, hu⟩⟩

def Sc (A B : Finset ℕ) : ℕ := A.sup id + B.sup id + 480

def Lc (A B : Finset ℕ) : ℕ := Sc A B * Sc A B + 1

lemma good_combine {A B : Finset ℕ} {m : ℕ} {T T' : List (Fin 7)} (G : Good A B m T)
    (t : Fin 7) (ht : t ∈ T) (hT' : ∀ t'' ∈ T', t'' ∈ T ∧ X t t'') :
    Good (A ∪ (bA t).image (Lc A B * ·)) (B ∪ (bB t).image (Lc A B * ·)) (m + sz t) T' := by
  set S := Sc A B with hSdef
  set L := Lc A B with hLdef
  have hS480 : 480 ≤ S := by simp [hSdef, Sc]
  have hSL : S * S < L := by simp [hLdef, Lc, ← hSdef]
  have hL : 0 < L := by omega
  have hSlt : S < L := lt_of_le_of_lt (Nat.le_mul_self S) hSL
  have hAS : ∀ x ∈ A, 1 ≤ x ∧ x ≤ S := fun x hx => ⟨G.posA x hx, by
    have := Finset.le_sup (f := id) hx; simp only [id] at this; simp only [hSdef, Sc]; omega⟩
  have hBS : ∀ x ∈ B, 1 ≤ x ∧ x ≤ S := fun x hx => ⟨G.posB x hx, by
    have := Finset.le_sup (f := id) hx; simp only [id] at this; simp only [hSdef, Sc]; omega⟩
  have hAbS : ∀ u ∈ bA t, 1 ≤ u ∧ u ≤ S := fun u hu =>
    ⟨((blk_bound t).1 u hu).1, by have := ((blk_bound t).1 u hu).2; omega⟩
  have hBbS : ∀ u ∈ bB t, 1 ≤ u ∧ u ≤ S := fun u hu =>
    ⟨((blk_bound t).2 u hu).1, by have := ((blk_bound t).2 u hu).2; omega⟩
  have inj : Function.Injective (L * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hL h
  have cA : (A ∪ (bA t).image (L * ·)).card = m + sz t := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ inj, G.cardA]; · rfl
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    have := (hAS _ hx).2; have := (hAbS u hu).1
    have : L ≤ L * u := Nat.le_mul_of_pos_right _ this
    omega
  have cB : (B ∪ (bB t).image (L * ·)).card = m + sz t := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ inj, G.cardB,
      (blk_card t).1]
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    have := (hBS _ hx).2; have := (hBbS u hu).1
    have : L ≤ L * u := Nat.le_mul_of_pos_right _ this
    omega
  refine ⟨?_, ?_, cA, cB, by have := G.one_le; omega, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, w, rfl, hw1, -, -⟩ := rep hAS hAbS ha
    exact Nat.mul_pos (pow_pos hL _) hw1
  · intro b hb
    obtain ⟨e, w, rfl, hw1, -, -⟩ := rep hBS hBbS hb
    exact Nat.mul_pos (pow_pos hL _) hw1
  · intro a ha a' ha' b hb b' hb' h
    obtain ⟨e1, w1, rfl, h11, h1S, hw1⟩ := rep hAS hAbS ha
    obtain ⟨e2, w2, rfl, h21, h2S, hw2⟩ := rep hAS hAbS ha'
    obtain ⟨f1, v1, rfl, k11, k1S, hv1⟩ := rep hBS hBbS hb
    obtain ⟨f2, v2, rfl, k21, k2S, hv2⟩ := rep hBS hBbS hb'
    have h' : L ^ (e1 + e2) * (w1 * w2) = L ^ (f1 + f2) * (v1 * v2) := by
      rw [pow_add, pow_add]; linarith [h]
    have hP := uniq (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      (lt_of_le_of_lt (Nat.mul_le_mul h1S h2S) hSL)
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      (lt_of_le_of_lt (Nat.mul_le_mul k1S k2S) hSL) h'
    obtain ⟨he, hP⟩ := hP
    rcases hw1 with ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ <;> rcases hw2 with ⟨rfl, hw2⟩ | ⟨rfl, hw2⟩ <;>
      rcases hv1 with ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩ <;> rcases hv2 with ⟨rfl, hv2⟩ | ⟨rfl, hv2⟩ <;>
      first
      | omega
      | exact G.condC _ hw1 _ hw2 _ hv1 _ hv2 hP
      | exact ok_X t t (by simp [okb]) _ hw1 _ hw2 _ hv1 _ hv2 hP
      | exact G.cross t ht _ hw1 _ hw2 _ hv1 _ hv2 (by linarith [hP])
      | exact G.cross t ht _ hw1 _ hw2 _ hv2 _ hv1 (by linarith [hP])
      | exact G.cross t ht _ hw2 _ hw1 _ hv1 _ hv2 (by linarith [hP])
      | exact G.cross t ht _ hw2 _ hw1 _ hv2 _ hv1 (by linarith [hP])
  · rw [axZ_union]
    intro p hp
    have hax : p.1 = 0 ∨ p.2 = 0 := by
      rcases mem_axZ.mp (axZ_union A _ B _ ▸ hp) with h | h
      · exact Or.inr h.1
      · exact Or.inl h.1
    have dV := dist_scale hL (bA t) (bB t) _ (blk_dist t)
    have cV := card_dist_axis ((bA t).image (L * ·)) ((bB t).image (L * ·)) (sz t)
      (Finset.card_image_of_injective _ inj)
      (by rw [Finset.card_image_of_injective _ inj, (blk_card t).1]) p hax
    have cU := card_dist_axis A B m G.cardA G.cardB p hax
    have h1 := G.one_le; have h2 := (blk_card t).2
    rw [Finset.erase_union_distrib, Finset.image_union]
    refine (Finset.card_union_le _ _).trans ?_
    rcases Finset.mem_union.mp hp with hp | hp
    · have a1 := G.dist p hp
      have a2 : (((axZ ((bA t).image (L * ·)) ((bB t).image (L * ·))).erase p).image
          (sqd1 · p)).card ≤ 3 * sz t :=
        (Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))).trans cV
      omega
    · have a1 : (((axZ A B).erase p).image (sqd1 · p)).card ≤ 3 * m :=
        (Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))).trans cU
      have a2 := dV p hp
      omega
  · intro t'' ht'' u hu x hx v hv y hy h
    obtain ⟨hT, hX⟩ := hT' t'' ht''
    obtain ⟨u1, hu1⟩ := (blk_bound t'').1 u hu
    obtain ⟨v1, hv1⟩ := (blk_bound t'').2 v hv
    obtain ⟨e, w, rfl, hw1, hwS, hw⟩ := rep hAS hAbS hx
    obtain ⟨f, z, rfl, hz1, hzS, hz⟩ := rep hBS hBbS hy
    have h' : L ^ e * (u * w) = L ^ f * (v * z) := by linarith [h]
    have b1 : u * w < L := lt_of_le_of_lt (Nat.mul_le_mul (by omega : u ≤ S) hwS) hSL
    have b2 : v * z < L := lt_of_le_of_lt (Nat.mul_le_mul (by omega : v ≤ S) hzS) hSL
    obtain ⟨he, hP⟩ := uniq (Nat.mul_pos (by omega) hw1) b1 (Nat.mul_pos (by omega) hz1) b2 h'
    rcases hw with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
    · exact G.cross t'' hT u hu w hw v hv z hz hP
    · omega
    · omega
    · exact hX u hu w hw v hv z hz hP

lemma chain : ∀ (l : List (Fin 7)), l ≠ [] → l.Pairwise (fun a b => okb a b = true) →
    ∀ T : List (Fin 7), (∀ t ∈ l, ∀ t'' ∈ T, X t t'') → ∃ A B, Good A B (l.map sz).sum T
  | [], h, _, _, _ => absurd rfl h
  | [t], _, _, T, hT => ⟨_, _, by simpa using good_block t T (hT t (by simp))⟩
  | t :: t2 :: rest, _, hp, T, hT => by
    rw [List.pairwise_cons] at hp
    obtain ⟨A, B, G⟩ := chain (t2 :: rest) (List.cons_ne_nil _ _) hp.2 (t :: T) (by
      intro t' ht' t'' ht''
      rcases List.mem_cons.mp ht'' with rfl | ht''
      · exact X_symm (ok_X _ _ (hp.1 t' ht'))
      · exact hT t' (List.mem_cons_of_mem _ ht') t'' ht'')
    refine ⟨A ∪ (bA t).image (Lc A B * ·), B ∪ (bB t).image (Lc A B * ·), ?_⟩
    have := good_combine (T' := T) G t List.mem_cons_self
      (fun t'' h => ⟨List.mem_cons_of_mem _ h, hT t List.mem_cons_self t'' h⟩)
    simpa [List.map_cons, List.sum_cons, add_comm] using this

lemma exists57 : ∀ m, 24 ≤ m → ∃ a b, 5 * a + 7 * b = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m ≤ 28
    · interval_cases m
      · exact ⟨2, 2, rfl⟩
      · exact ⟨5, 0, rfl⟩
      · exact ⟨1, 3, rfl⟩
      · exact ⟨4, 1, rfl⟩
      · exact ⟨0, 4, rfl⟩
    · obtain ⟨a, b, hab⟩ := ih (m - 5) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩

lemma cover : ∀ m, 5 ≤ m → ∃ l : List (Fin 7), l ≠ [] ∧
    l.Pairwise (fun a b => okb a b = true) ∧ (l.map sz).sum = m := by
  intro m hm
  by_cases h : m ≤ 23
  · interval_cases m
    · exact ⟨[0], by decide, by decide, by decide +kernel⟩
    · exact ⟨[1], by decide, by decide, by decide +kernel⟩
    · exact ⟨[2], by decide, by decide, by decide +kernel⟩
    · exact ⟨[3], by decide, by decide, by decide +kernel⟩
    · exact ⟨[5], by decide, by decide, by decide +kernel⟩
    · exact ⟨[0, 0], by decide, by decide, by decide +kernel⟩
    · exact ⟨[6], by decide, by decide, by decide +kernel⟩
    · exact ⟨[0, 2], by decide, by decide, by decide +kernel⟩
    · exact ⟨[0, 4], by decide, by decide, by decide +kernel⟩
    · exact ⟨[2, 2], by decide, by decide, by decide +kernel⟩
    · exact ⟨[0, 0, 0], by decide, by decide, by decide +kernel⟩
    · exact ⟨[3, 3], by decide, by decide, by decide +kernel⟩
    · exact ⟨[1, 6], by decide, by decide, by decide +kernel⟩
    · exact ⟨[2, 6], by decide, by decide, by decide +kernel⟩
    · exact ⟨[3, 6], by decide, by decide, by decide +kernel⟩
    · exact ⟨[5, 6], by decide, by decide, by decide +kernel⟩
    · exact ⟨[0, 4, 4], by decide, by decide, by decide +kernel⟩
    · exact ⟨[6, 6], by decide, by decide, by decide +kernel⟩
    · exact ⟨[1, 1, 6], by decide, by decide, by decide +kernel⟩
  · obtain ⟨a, b, hab⟩ := exists57 m (by omega)
    have s0 : sz 0 = 5 := by decide +kernel
    have s2 : sz 2 = 7 := by decide +kernel
    refine ⟨List.replicate a 0 ++ List.replicate b 2, ?_, ?_, ?_⟩
    · intro hl
      rw [List.append_eq_nil_iff, List.replicate_eq_nil_iff, List.replicate_eq_nil_iff] at hl
      omega
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr (by decide)),
        List.pairwise_replicate.mpr (Or.inr (by decide)), ?_⟩
      intro x hx y hy
      rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; decide
    · simp [List.sum_replicate, s0, s2]; omega

/-! ### The C₃ configurations for m = 3, 4 -/

def L12 : List (ℤ × ℤ) :=
  [(-4, 2), (-6, -2), (-1, 1), (1, 3), (-2, -2), (-1, -1), (0, 0), (-2, -4), (1, -1), (3, -1),
    (6, 0), (5, -3)]

def L16 : List (ℤ × ℤ) :=
  [(0, -2), (-3, -3), (3, -3), (0, 0), (-18, 0), (6, -12), (12, 6), (-3, 9), (-15, -9), (18, -6),
    (-30, -6), (21, -15), (9, 15), (-24, 12), (-9, -21), (33, 3)]

/-- `of_tri` with the four-point check done over a list (lighter for the kernel). -/
theorem of_tri_list (L : List (ℤ × ℤ)) (n k : ℕ) (hn : L.toFinset.card = n)
    (hpos : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → 0 < sqd3 p q)
    (hdist : ∀ p ∈ L.toFinset, ((L.toFinset.erase p).image (sqd3 · p)).card ≤ k)
    (hK : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → K a b c d ≠ 0) :
    ∃ A : Finset ℝ², A.card = n ∧ NoFourConcyclic (A : Set ℝ²) ∧
      ∀ x ∈ A, distinctDistancesFrom A x ≤ k := by
  rw [← hn]
  exact of_tri L.toFinset k (by simpa using hpos) hdist (by simpa using hK)

/-- Boolean form of the four-point check. -/
def okK (L : List (ℤ × ℤ)) : Bool :=
  L.all fun a => L.all fun b => L.all fun c => L.all fun d =>
    a == b || a == c || a == d || b == c || b == d || c == d || K a b c d != 0

lemma of_okK {L : List (ℤ × ℤ)} (h : okK L = true) : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → K a b c d ≠ 0 := by
  intro a ha b hb c hc d hd h1 h2 h3 h4 h5 h6
  simp only [okK, List.all_eq_true] at h
  have := h a ha b hb c hc d hd
  simpa [h1, h2, h3, h4, h5, h6] using this

lemma L12_card : L12.toFinset.card = 12 := by decide +kernel
lemma L12_pos : ∀ p ∈ L12, ∀ q ∈ L12, p ≠ q → 0 < sqd3 p q := by decide +kernel
lemma L12_dist : ∀ p ∈ L12.toFinset, ((L12.toFinset.erase p).image (sqd3 · p)).card ≤ 7 := by
  decide +kernel
lemma L12_K : ∀ a ∈ L12, ∀ b ∈ L12, ∀ c ∈ L12, ∀ d ∈ L12,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → K a b c d ≠ 0 :=
  of_okK (by decide +kernel)

lemma L16_card : L16.toFinset.card = 16 := by decide +kernel
lemma L16_pos : ∀ p ∈ L16, ∀ q ∈ L16, p ≠ q → 0 < sqd3 p q := by decide +kernel
lemma L16_dist : ∀ p ∈ L16.toFinset, ((L16.toFinset.erase p).image (sqd3 · p)).card ≤ 10 := by
  decide +kernel
lemma L16_K : ∀ a ∈ L16, ∀ b ∈ L16, ∀ c ∈ L16, ∀ d ∈ L16,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → K a b c d ≠ 0 :=
  of_okK (by decide +kernel)

open Classical in
theorem m3 : ∃ A : Finset ℝ², A.card = 12 ∧ NoFourConcyclic (A : Set ℝ²) ∧
    ∀ x ∈ A, distinctDistancesFrom A x ≤ 7 :=
  of_tri_list L12 12 7 L12_card L12_pos L12_dist L12_K

open Classical in
theorem m4 : ∃ A : Finset ℝ², A.card = 16 ∧ NoFourConcyclic (A : Set ℝ²) ∧
    ∀ x ∈ A, distinctDistancesFrom A x ≤ 10 :=
  of_tri_list L16 16 10 L16_card L16_pos L16_dist L16_K

/-! ### Theorem 1 and the corollary -/

open Classical in
/-- **Theorem 1.** For every `m ≥ 3` there are `4m` points in the plane, no four on a circle,
such that every point has at most `3m - 2` distinct distances to the others. -/
theorem theorem1 (m : ℕ) (hm : 3 ≤ m) :
    ∃ A : Finset ℝ², A.card = 4 * m ∧ NoFourConcyclic (A : Set ℝ²) ∧
      ∀ x ∈ A, distinctDistancesFrom A x ≤ 3 * m - 2 := by
  rcases (show m = 3 ∨ m = 4 ∨ 5 ≤ m by omega) with rfl | rfl | h5
  · exact m3
  · exact m4
  · obtain ⟨l, hl, hp, hs⟩ := cover m h5
    obtain ⟨A, B, G⟩ := chain l hl hp [] (by simp)
    rw [hs] at G
    obtain ⟨P, hP, h4, hd⟩ := of_axes A B (3 * m - 2) G.posB G.condC G.dist
    refine ⟨P, ?_, h4, hd⟩
    rw [hP, card_axZ A B G.posA G.posB, G.cardA, G.cardB]; ring

open Classical in
/-- **Corollary.** For every `n ≥ 9` there are `n` points in the plane, no four on a circle,
such that every point has at most `3⌈n/4⌉ - 2` distinct distances to the others
(`⌈n/4⌉ = (n + 3) / 4`). -/
theorem corollary (n : ℕ) (hn : 9 ≤ n) :
    ∃ A : Finset ℝ², A.card = n ∧ NoFourConcyclic (A : Set ℝ²) ∧
      ∀ x ∈ A, distinctDistancesFrom A x ≤ 3 * ((n + 3) / 4) - 2 := by
  obtain ⟨P, hP, h4, hd⟩ := theorem1 ((n + 3) / 4) (by omega)
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq (show n ≤ P.card by omega)
  refine ⟨Q, hQ, fun T hT => h4 T (hT.trans (by exact_mod_cast hQP)), fun x hx => ?_⟩
  refine le_trans ?_ (hd x (hQP hx))
  unfold distinctDistancesFrom
  exact Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset_erase _ hQP))

#print axioms theorem1
#print axioms corollary

end Erdos654T1
