import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Erdős #654: f(12) ≤ 7

An explicit set of 12 points in the plane, no four on a circle, such that every point has at
most 7 distinct distances to the others. The points are the C₃-symmetric triangular-lattice
configuration `TRI12_A` of the note (github.com/ai-math-notes/erdos-654), written in coordinates
(u, √3·v) with integers u, v. `NoFourConcyclic` and `distinctDistancesFrom` are copied from
google-deepmind/formal-conjectures.
-/

open EuclideanGeometry Finset

namespace Erdos654F12

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- As in formal-conjectures (`FormalConjecturesForMathlib/Geometry/2d.lean`). -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

/-- As in formal-conjectures (`FormalConjecturesForMathlib/Geometry/Metric.lean`). -/
noncomputable def distinctDistancesFrom {X : Type*} [MetricSpace X] [DecidableEq X]
    (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)

/-! ### Integer data -/

/-- Squared distance between the points `(u, √3 v)` and `(u', √3 v')`. -/
def sqd (p q : ℤ × ℤ) : ℤ := (p.1 - q.1) ^ 2 + 3 * (p.2 - q.2) ^ 2

/-- `det [[p.1, p.2, 1], [q.1, q.2, 1], [s.1, s.2, 1]]`. -/
def det3 (p q s : ℤ × ℤ) : ℤ := p.1 * (q.2 - s.2) - p.2 * (q.1 - s.1) + (q.1 * s.2 - q.2 * s.1)

def nrm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 3 * p.2 ^ 2

/-- Up to the factor √3, the 4×4 determinant `det [x²+y², x, y, 1]` of the four points. -/
def K (a b c d : ℤ × ℤ) : ℤ :=
  det3 b c d * nrm a - det3 a c d * nrm b + det3 a b d * nrm c - det3 a b c * nrm d

def S : Finset (ℤ × ℤ) :=
  {(-4, 2), (-6, -2), (-1, 1), (1, 3), (-2, -2), (-1, -1), (0, 0), (-2, -4), (1, -1), (3, -1),
    (6, 0), (5, -3)}

lemma S_card : S.card = 12 := by decide +kernel

lemma S_sqd_pos : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 0 < sqd p q := by decide +kernel

lemma S_dist : ∀ p ∈ S, ((S.erase p).image (sqd · p)).card ≤ 7 := by decide +kernel

lemma S_K : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → K a b c d ≠ 0 := by decide +kernel

/-! ### Geometry -/

noncomputable def ι (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), Real.sqrt 3 * p.2]

lemma dist_sq_ι (p : ℤ × ℤ) (o : ℝ²) :
    dist (ι p) o ^ 2 = ((p.1 : ℝ) - o 0) ^ 2 + (Real.sqrt 3 * p.2 - o 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp [ι]

lemma dist_ι (p q : ℤ × ℤ) : dist (ι p) (ι q) = Real.sqrt (sqd p q) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_ι]
  congr 1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [ι, sqd, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  linear_combination ((p.2 : ℝ) - q.2) ^ 2 * h3

/-- Four points satisfying the circle equation make the determinant vanish. -/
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
    (ha : dist (ι a) o = r) (hb : dist (ι b) o = r) (hc : dist (ι c) o = r)
    (hd : dist (ι d) o = r) (hK : K a b c d ≠ 0) : False := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : ∀ p : ℤ × ℤ, dist (ι p) o = r →
      ((p.1 : ℝ) - o 0) ^ 2 + (Real.sqrt 3 * p.2 - o 1) ^ 2 = r ^ 2 := by
    intro p hp; rw [← dist_sq_ι, hp]
  have hR := key_real _ _ _ _ _ _ _ _ _ _ _ _ h3 (e a ha) (e b hb) (e c hc) (e d hd)
  apply hK
  have : (K a b c d : ℝ) = 0 := by
    rw [← hR]; simp only [K, det3, nrm]; push_cast; ring
  exact_mod_cast this

/-! ### Main theorem -/

open Classical in
theorem f12_le_seven :
    ∃ A : Finset ℝ², A.card = 12 ∧ NoFourConcyclic (A : Set ℝ²) ∧
      ∀ x ∈ A, distinctDistancesFrom A x ≤ 7 := by
  have hinj : Set.InjOn ι (S : Set (ℤ × ℤ)) := by
    intro p hp q hq hpq
    by_contra hne
    have h : (0 : ℝ) < sqd p q := by exact_mod_cast S_sqd_pos p hp q hq hne
    have h0 : dist (ι p) (ι q) = 0 := by rw [hpq, dist_self]
    rw [dist_ι, Real.sqrt_eq_zero'] at h0
    linarith
  have ne : ∀ p q : ℤ × ℤ, ι p ≠ ι q → p ≠ q := fun p q h hpq => h (congrArg ι hpq)
  refine ⟨S.image ι, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, S_card]
  · intro T hT h4 hcos
    obtain ⟨o, r, hor⟩ := hcos
    have hfin : T.Finite := (S.image ι).finite_toSet.subset hT
    have hF : hfin.toFinset.card = 3 + 1 := by rw [← Set.ncard_eq_toFinset_card T hfin, h4]
    obtain ⟨a, t, hat, hins, ht⟩ := Finset.card_eq_succ.mp hF
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht
    have mem : ∀ w ∈ (insert a {x, y, z} : Finset ℝ²), w ∈ T := fun w hw => by
      rw [hins] at hw; exact hfin.mem_toFinset.mp hw
    have inA : ∀ w ∈ (insert a {x, y, z} : Finset ℝ²), ∃ q ∈ S, ι q = w := fun w hw => by
      have := hT (mem w hw); simpa using this
    have ma := mem a (by simp); have mx := mem x (by simp)
    have my := mem y (by simp); have mz := mem z (by simp)
    obtain ⟨qa, hqa, rfl⟩ := inA a (by simp)
    obtain ⟨qx, hqx, rfl⟩ := inA x (by simp)
    obtain ⟨qy, hqy, rfl⟩ := inA y (by simp)
    obtain ⟨qz, hqz, rfl⟩ := inA z (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
    exact not_cospherical4 qa qx qy qz o r (hor _ ma) (hor _ mx) (hor _ my) (hor _ mz)
      (S_K qa hqa qx hqx qy hqy qz hqz (ne _ _ hat.1) (ne _ _ hat.2.1) (ne _ _ hat.2.2)
        (ne _ _ hxy) (ne _ _ hxz) (ne _ _ hyz))
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    unfold distinctDistancesFrom
    calc _ ≤ (((S.erase p).image (sqd · p)).image (fun z : ℤ => Real.sqrt z)).card := by
          apply Finset.card_le_card
          intro d hd
          simp only [Finset.mem_image, Finset.mem_erase] at hd ⊢
          obtain ⟨u, ⟨hu, q, hq, rfl⟩, rfl⟩ := hd
          exact ⟨sqd q p, ⟨q, ⟨fun h => hu (congrArg ι h), hq⟩, rfl⟩, (dist_ι q p).symm⟩
      _ ≤ ((S.erase p).image (sqd · p)).card := Finset.card_image_le
      _ ≤ 7 := S_dist p hp

#print axioms f12_le_seven

end Erdos654F12
