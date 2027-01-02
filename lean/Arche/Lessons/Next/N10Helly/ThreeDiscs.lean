import Mathlib.Analysis.Normed.Affine.AddTorsor
import Arche.Lessons.Next.N10Helly.SharedB

/-! Certificate for `geo.helly.eg-three-discs`: three discs of which any two meet. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N10Helly.ThreeDiscs
open Metric Set
open SharedB

/-- The centres `a`, `b`, `c`, the point `z` and the weights. -/
def a : Plane := !₂[0, 0]
def b : Plane := !₂[1.8, 0]
def c : Plane := !₂[0.9, 1.5]
def z : Plane := !₂[0.9, 0.48]
def centre : Fin 3 → Plane := ![a, b, c]
def weight : Fin 3 → ℝ := ![0.34, 0.34, 0.32]

/-- The identity for the squares of the distances. -/
lemma identity (x : Plane) : 0.34 * dist x a ^ 2 + 0.34 * dist x b ^ 2 + 0.32 * dist x c ^ 2 =
    1.0404 + dist x z ^ 2 := by
  simp only [dist_sq, a, b, c, z]; simp; ring

/-- The three discs have no common point. -/
lemma none : closedBall a 1 ∩ closedBall b 1 ∩ closedBall c 1 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨⟨ha, hb⟩, hc⟩
  have sq {w : Plane} (h : x ∈ closedBall w 1) : dist x w ^ 2 ≤ 1 :=
    pow_le_one₀ dist_nonneg (mem_closedBall.1 h)
  linarith [identity x, sq ha, sq hb, sq hc, sq_nonneg (dist x z)]

/-- Two discs with the radius `1` whose centres have a distance of at most `2` meet in the middle. -/
lemma meet {v w : Plane} (h : dist v w ≤ 2) : (closedBall v 1 ∩ closedBall w 1).Nonempty := by
  refine ⟨midpoint ℝ v w, ?_, ?_⟩
  · rw [mem_closedBall, dist_midpoint_left, Real.norm_ofNat]; linarith
  · rw [mem_closedBall, dist_midpoint_right, Real.norm_ofNat]; linarith

lemma dist_ab : dist a b = 1.8 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]; simp [a, b]

lemma dist_ac : dist a c = √3.06 := by
  rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), dist_sq, Real.sq_sqrt (by norm_num)]
  simp [a, c]; norm_num

lemma dist_bc : dist b c = √3.06 := by
  rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), dist_sq, Real.sq_sqrt (by norm_num)]
  simp [b, c]; norm_num

lemma root_lt : √3.06 < 1.75 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The function `g_s` for the point `s`. -/
def g (s x : Plane) : ℝ := 1 - dist x s ^ 2 + dist x z ^ 2

/-- The squares of `x` cancel, so `g_s` is affine. -/
def wall (s : Plane) : Plane →ᵃ[ℝ] ℝ :=
  (((2 * (s 0 - z 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (2 * (s 1 - z 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Plane →L[ℝ] ℝ) :
      Plane →ₗ[ℝ] ℝ).toAffineMap +
    AffineMap.const ℝ Plane (1 - (s 0 ^ 2 + s 1 ^ 2) + (z 0 ^ 2 + z 1 ^ 2))

lemma wall_apply (s x : Plane) : wall s x = g s x := by
  simp [g, dist_sq, wall]; ring

lemma smul_apply' (r : ℝ) (f : Plane →ᵃ[ℝ] ℝ) (x : Plane) : (r • f) x = r * f x := rfl

/-- `z` is the only centre of a disc with a radius of at most `1.02` that contains `a`, `b`, `c`. -/
lemma smallest {w : Plane} {r : ℝ} (ha : a ∈ closedBall w r) (hb : b ∈ closedBall w r)
    (hc : c ∈ closedBall w r) : 1.02 ≤ r ∧ (r = 1.02 → w = z) := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.1 ha)
  have sq {s : Plane} (h : s ∈ closedBall w r) : dist w s ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 h) 2
  have k : 1.0404 + dist w z ^ 2 ≤ r ^ 2 := by linarith [identity w, sq ha, sq hb, sq hc]
  refine ⟨?_, fun h => ?_⟩
  · refine (sq_le_sq₀ (by norm_num) hr).1 ?_
    linarith [sq_nonneg (dist w z)]
  · rw [h] at k
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg (dist w z)]))

/-- `geo.helly.eg-three-discs`. The distances of the centres, and any two of the discs meet; the
identity and that the three discs have no common point; the three functions `g_s`, which are affine,
are at least `0` on the discs and have the weighted sum `-0.0404`, and after the division by `0.0404`
they are a proof as in `geo.helly.many-walls`; `z` is the average of the centres with the weights and
the centre of the smallest disc that contains them, with the radius `1.02`. -/
theorem three_discs :
    (dist a b = 1.8 ∧ dist a c = √3.06 ∧ dist b c = √3.06 ∧ √3.06 < 1.75) ∧
    ((closedBall a 1 ∩ closedBall b 1).Nonempty ∧ (closedBall a 1 ∩ closedBall c 1).Nonempty ∧
      (closedBall b 1 ∩ closedBall c 1).Nonempty) ∧
    (∀ x, 0.34 * dist x a ^ 2 + 0.34 * dist x b ^ 2 + 0.32 * dist x c ^ 2 =
      1.0404 + dist x z ^ 2) ∧
    closedBall a 1 ∩ closedBall b 1 ∩ closedBall c 1 = ∅ ∧
    ((∀ i, ∃ f : Plane →ᵃ[ℝ] ℝ, ∀ x, f x = g (centre i) x) ∧
      (∀ i, ∀ x ∈ closedBall (centre i) 1, 0 ≤ g (centre i) x) ∧
      (∀ x, ∑ i, weight i * g (centre i) x = -0.0404) ∧
      ∃ f : Fin 3 → Plane →ᵃ[ℝ] ℝ, (∀ i x, f i x = weight i * g (centre i) x / 0.0404) ∧
        (∀ i, ∀ x ∈ closedBall (centre i) 1, 0 ≤ f i x) ∧ ∀ x, ∑ i, f i x = -1) ∧
    (∑ i, weight i = 1 ∧ ∑ i, weight i • centre i = z) ∧
    ((dist z a = 1.02 ∧ dist z b = 1.02 ∧ dist z c = 1.02) ∧
      ∀ w r, a ∈ closedBall w r → b ∈ closedBall w r → c ∈ closedBall w r →
        1.02 ≤ r ∧ (r = 1.02 → w = z)) := by
  have small := root_lt
  have nonneg (i : Fin 3) (x : Plane) (hx : x ∈ closedBall (centre i) 1) : 0 ≤ g (centre i) x := by
    have : dist x (centre i) ^ 2 ≤ 1 := pow_le_one₀ dist_nonneg (mem_closedBall.1 hx)
    unfold g; linarith [sq_nonneg (dist x z)]
  have sum (x : Plane) : ∑ i, weight i * g (centre i) x = -0.0404 := by
    simp only [Fin.sum_univ_three, weight, centre, Matrix.cons_val, g]
    linarith [identity x]
  have pos (i : Fin 3) : 0 ≤ weight i := by fin_cases i <;> norm_num [weight]
  refine ⟨⟨dist_ab, dist_ac, dist_bc, small⟩,
    ⟨meet (by rw [dist_ab]; norm_num), meet (by rw [dist_ac]; linarith),
      meet (by rw [dist_bc]; linarith)⟩, identity, none,
    ⟨fun i => ⟨wall _, wall_apply _⟩, nonneg, sum,
      fun i => (weight i / 0.0404) • wall (centre i), fun i x => ?_, fun i x hx => ?_, fun x => ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun w r => smallest⟩
  · rw [smul_apply', wall_apply]; ring
  · rw [smul_apply', wall_apply]
    exact mul_nonneg (div_nonneg (pos i) (by norm_num)) (nonneg i x hx)
  · have : ∑ i, ((weight i / 0.0404) • wall (centre i)) x =
        (∑ i, weight i * g (centre i) x) / 0.0404 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_apply', wall_apply]; ring
    rw [this, sum]; norm_num
  · simp only [Fin.sum_univ_three, weight, Matrix.cons_val]; norm_num
  · refine plane_ext ?_ ?_ <;> simp [Fin.sum_univ_three, weight, centre, a, b, c, z] <;> norm_num
  all_goals
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq]
    simp [a, b, c, z]; norm_num

end Arche.Lessons.Next.N10Helly.ThreeDiscs
