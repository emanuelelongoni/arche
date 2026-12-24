import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
The cross product in the Euclidean space `ℝ³`, its derivative, polar coordinates in the plane
perpendicular to a unit vector, and the shape of the curve `r + e⟨d, x⟩ = p`.
-/

open Set Matrix
open scoped RealInnerProductSpace

namespace Arche.Lessons.Mechanics.Vectors

/-- The Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cross product `a × b`. -/
def cross (a b : E3) : E3 := WithLp.toLp 2 (a.ofLp ⨯₃ b.ofLp)

lemma cross_zero' (a b : E3) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [cross, cross_apply]
lemma cross_one' (a b : E3) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [cross, cross_apply]
lemma cross_two' (a b : E3) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [cross, cross_apply]

lemma inner_eq (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

lemma ext3 {a b : E3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i
  fin_cases i <;> assumption

/-- `a × (b × c) = ⟨a, c⟩b - ⟨a, b⟩c`. -/
lemma cross_cross (a b c : E3) : cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  apply ext3 <;> simp [cross_zero', cross_one', cross_two', inner_eq] <;> ring

lemma cross_swap (a b : E3) : cross a b = -cross b a := by
  apply ext3 <;> simp [cross_zero', cross_one', cross_two', mul_comm]

lemma cross_self (a : E3) : cross a a = 0 := by
  apply ext3 <;> simp [cross_zero', cross_one', cross_two', mul_comm]

lemma cross_smul (a b : E3) (s : ℝ) : cross a (s • b) = s • cross a b := by
  apply ext3 <;> simp [cross_zero', cross_one', cross_two'] <;> ring

lemma smul_cross (a b : E3) (s : ℝ) : cross (s • a) b = s • cross a b := by
  apply ext3 <;> simp [cross_zero', cross_one', cross_two'] <;> ring

lemma cross_add (a b c : E3) : cross a (b + c) = cross a b + cross a c := by
  apply ext3 <;> simp [cross_zero', cross_one', cross_two'] <;> ring

/-- The product `⟨a, b × c⟩` does not change if the three vectors are turned round. -/
lemma triple (a b c : E3) : ⟪a, cross b c⟫ = ⟪b, cross c a⟫ := by
  simp only [inner_eq, cross_zero', cross_one', cross_two']
  ring

lemma inner_cross_left (a b : E3) : ⟪a, cross a b⟫ = 0 := by
  rw [triple, triple, cross_self, inner_zero_right]

lemma inner_cross_right (a b : E3) : ⟪b, cross a b⟫ = 0 := by
  rw [cross_swap, inner_neg_right, inner_cross_left, neg_zero]

/-- `|a × b| = |a||b|` for perpendicular vectors. -/
lemma norm_cross {a b : E3} (h : ⟪a, b⟫ = 0) : ‖cross a b‖ = ‖a‖ * ‖b‖ := by
  have : ‖cross a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, triple, triple, cross_swap, cross_cross, h]
    simp [inner_smul_right]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp this

lemma hasDerivWithinAt_coord {a : ℝ → E3} {a' : E3} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt a a' I t ↔ ∀ i, HasDerivWithinAt (fun s => a s i) (a' i) I t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  rw [hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i => ?_
  congr! 1

/-- The product rule for the cross product. -/
lemma hasDerivWithinAt_cross {a b : ℝ → E3} {a' b' : E3} {I : Set ℝ} {t : ℝ}
    (ha : HasDerivWithinAt a a' I t) (hb : HasDerivWithinAt b b' I t) :
    HasDerivWithinAt (fun s => cross (a s) (b s)) (cross a' (b t) + cross (a t) b') I t := by
  rw [hasDerivWithinAt_coord] at ha hb ⊢
  have d : ∀ i j, HasDerivWithinAt (fun s => a s i * b s j - a s j * b s i)
      (a' i * b t j + a t i * b' j - (a' j * b t i + a t j * b' i)) I t := fun i j =>
    ((ha i).mul (hb j)).sub ((ha j).mul (hb i))
  intro i
  fin_cases i
  · refine ((d 1 2).congr (fun s _ => cross_zero' _ _) (cross_zero' _ _)).congr_deriv ?_
    simp [cross_zero']
    ring
  · refine ((d 2 0).congr (fun s _ => cross_one' _ _) (cross_one' _ _)).congr_deriv ?_
    simp [cross_one']
    ring
  · refine ((d 0 1).congr (fun s _ => cross_two' _ _) (cross_two' _ _)).congr_deriv ?_
    simp [cross_two']
    ring

/-- The derivative of the unit vector: `(x/|x|)' = (x × x') × x / |x|³`. -/
lemma hasDerivWithinAt_unit {x : ℝ → E3} {v : E3} {I : Set ℝ} {t : ℝ} (nz : x t ≠ 0)
    (dx : HasDerivWithinAt x v I t) : HasDerivWithinAt (fun s => ‖x s‖⁻¹ • x s)
      ((‖x t‖ ^ 3)⁻¹ • cross (cross (x t) v) (x t)) I t := by
  have hr : ‖x t‖ ≠ 0 := norm_ne_zero_iff.mpr nz
  have dn : HasDerivWithinAt (fun s => ‖x s‖) (⟪x t, v⟫ / ‖x t‖) I t := by
    have h := dx.norm_sq.sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    exact h.congr_deriv (by field_simp)
  refine ((dn.inv hr).smul dx).congr_deriv ?_
  rw [cross_swap (cross (x t) v), cross_cross, real_inner_self_eq_norm_sq]
  ext i
  simp
  field_simp
  ring

/-! ### Polar coordinates -/

section
variable {ν d : E3} (hν : ‖ν‖ = 1) (hd : ‖d‖ = 1) (perp : ⟪ν, d⟫ = 0)
include hν hd perp

/-- In the plane perpendicular to `ν` the vectors `d` and `ν × d` are a frame. -/
lemma frame {x : E3} (hx : ⟪ν, x⟫ = 0) : x = ⟪d, x⟫ • d + ⟪cross ν d, x⟫ • cross ν d := by
  have a : cross d x = ⟪ν, cross d x⟫ • ν := by
    have h : cross ν (cross ν (cross d x)) = 0 := by
      rw [cross_cross ν d x, hx, perp]
      apply ext3 <;> simp [cross_zero', cross_one', cross_two']
    rw [cross_cross, real_inner_self_eq_norm_sq, hν] at h
    simpa using (sub_eq_zero.mp h).symm
  have b : ⟪ν, cross d x⟫ = ⟪cross ν d, x⟫ := by
    rw [triple, triple, real_inner_comm]
  have c := cross_cross d d x
  rw [a, b, cross_smul, cross_swap d ν, real_inner_self_eq_norm_sq, hd] at c
  rw [smul_neg, one_pow, one_smul] at c
  rw [show ⟪cross ν d, x⟫ • cross ν d = -(⟪d, x⟫ • d - x) by rw [← c, neg_neg], neg_sub, add_sub_cancel]

lemma polar {x : E3} (hx : ⟪ν, x⟫ = 0) :
    ∃ θ : ℝ, x = ‖x‖ • (Real.cos θ • d + Real.sin θ • cross ν d) := by
  let z : ℂ := ⟨⟪d, x⟫, ⟪cross ν d, x⟫⟩
  have hz : ‖z‖ = ‖x‖ := by
    have : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq]
      have := congrArg (fun y => ⟪y, x⟫) (frame hν hd perp hx)
      simp only [inner_add_left, real_inner_smul_left] at this
      exact this.symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  refine ⟨z.arg, ?_⟩
  rw [smul_add, smul_smul, smul_smul, ← hz, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact frame hν hd perp hx

end

/-! ### Conics with a focus at `0` -/

variable {d x : E3} {e p : ℝ}

/-- For `e < 1` the points lie on an ellipse with the foci `0` and `f`. -/
lemma ellipse (hd : ‖d‖ = 1) (he : 0 ≤ e) (hp : 0 < p) (h1 : e < 1)
    (h : ‖x‖ + e * ⟪d, x⟫ = p) :
    let a := p / (1 - e ^ 2)
    let f := (-(2 * a * e)) • d
    ‖f‖ < 2 * a ∧ ‖x‖ + ‖x - f‖ = 2 * a := by
  intro a f
  have h2 : 0 < 1 - e ^ 2 := by nlinarith
  have ha : 0 < a := div_pos hp h2
  have hap : a * (1 - e ^ 2) = p := div_mul_cancel₀ _ h2.ne'
  constructor
  · rw [norm_smul, hd, mul_one, norm_neg, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · have low : ‖x‖ ≤ 2 * a := by
      have := (abs_le.mp ((abs_real_inner_le_norm d x).trans_eq (by rw [hd, one_mul]))).1
      have : ‖x‖ * (1 - e) ≤ a * (1 + e) * (1 - e) := by nlinarith
      have := le_of_mul_le_mul_right this (by linarith)
      nlinarith
    have : ‖x - f‖ ^ 2 = (2 * a - ‖x‖) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hd, real_inner_smul_right, real_inner_comm, mul_one,
        Real.norm_eq_abs, sq_abs]
      linear_combination 4 * a * h - 4 * a * hap
    rw [(sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp this]
    ring

/-- For `e > 1` the points lie on one branch of a hyperbola with the foci `0` and `f`. -/
lemma hyperbola (hd : ‖d‖ = 1) (hp : 0 < p) (h1 : 1 < e) (h : ‖x‖ + e * ⟪d, x⟫ = p) :
    let a := p / (e ^ 2 - 1)
    let f := (2 * a * e) • d
    2 * a < ‖f‖ ∧ ‖x - f‖ - ‖x‖ = 2 * a := by
  intro a f
  have h2 : 0 < e ^ 2 - 1 := by nlinarith
  have ha : 0 < a := div_pos hp h2
  have hap : a * (e ^ 2 - 1) = p := div_mul_cancel₀ _ h2.ne'
  constructor
  · rw [norm_smul, hd, mul_one, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · have : ‖x - f‖ ^ 2 = (2 * a + ‖x‖) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hd, real_inner_smul_right, real_inner_comm, mul_one,
        Real.norm_eq_abs, sq_abs]
      linear_combination (-4 * a) * h + 4 * a * hap
    rw [(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp this]
    ring

end Arche.Lessons.Mechanics.Vectors
