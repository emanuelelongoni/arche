import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
A calculated answer is the exact answer to a nearby problem (`lin.numeric.nearby`,
`lin.numeric.residual`). Matrices over `ℝ` or `ℂ` carry the operator norm, columns the
Euclidean length, and `act A x` is the column `A x`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Nearby

open Matrix
open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The matrix `A` applied to the column `x`, where columns carry the Euclidean length. -/
noncomputable def act (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 m :=
  toEuclideanLin A x

omit [Fintype m] in
lemma act_apply (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    act A x i = ∑ j, A i j * x j := rfl

omit [Fintype m] in
lemma act_add (A B : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    act (A + B) x = act A x + act B x := by simp [act]

omit [Fintype m] in
lemma act_sub_right (A : Matrix m n 𝕜) (x y : EuclideanSpace 𝕜 n) :
    act A (x - y) = act A x - act A y := by simp [act]

omit [Fintype m] in
lemma act_smul (A : Matrix m n 𝕜) (c : 𝕜) (x : EuclideanSpace 𝕜 n) :
    act A (c • x) = c • act A x := by simp [act]

omit [Fintype m] in
lemma act_zero (A : Matrix m n 𝕜) : act A 0 = 0 := by simp [act]

/-- The operator norm bounds the stretching of each column. -/
lemma act_le (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) : ‖act A x‖ ≤ ‖A‖ * ‖x‖ :=
  l2_opNorm_mulVec A x.ofLp

/-- The operator norm is the smallest such bound. -/
lemma norm_le (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖act A x‖ ≤ C * ‖x‖) :
    ‖A‖ ≤ C := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

lemma inv_act {A : Matrix n n 𝕜} (hA : IsUnit A) (x : EuclideanSpace 𝕜 n) :
    act A⁻¹ (act A x) = x := by
  apply (WithLp.ofLp_injective 2)
  change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA), one_mulVec]

lemma act_inv {A : Matrix n n 𝕜} (hA : IsUnit A) (x : EuclideanSpace 𝕜 n) :
    act A (act A⁻¹ x) = x := by
  apply (WithLp.ofLp_injective 2)
  change A *ᵥ (A⁻¹ *ᵥ x.ofLp) = x.ofLp
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA), one_mulVec]

/-- A square matrix is invertible exactly if it sends only `0` to `0`. -/
lemma isUnit_iff (A : Matrix n n 𝕜) : IsUnit A ↔ ∀ z, act A z = 0 → z = 0 := by
  constructor
  · intro h z hz
    rw [← inv_act h z, hz, act_zero]
  · intro h
    rw [← mulVec_injective_iff_isUnit]
    intro x y hxy
    have := h (WithLp.toLp 2 (x - y)) (by
      apply (WithLp.ofLp_injective 2)
      change A *ᵥ (x - y) = 0
      rw [mulVec_sub]
      exact sub_eq_zero.mpr hxy)
    exact sub_eq_zero.mp (congrArg WithLp.ofLp this)

/-- Step 1 of `lin.numeric.nearby.proof`: `A + E` is invertible. -/
lemma step1 {A E : Matrix n n 𝕜} (hA : IsUnit A) {ε : ℝ} (hE : ‖E‖ ≤ ε * ‖A‖)
    (small : ε * (‖A‖ * ‖A⁻¹‖) < 1) : IsUnit (A + E) := by
  rw [isUnit_iff]
  intro z hz
  rw [act_add] at hz
  have e : z = -act A⁻¹ (act E z) := by
    have := congrArg (act A⁻¹) (eq_neg_of_add_eq_zero_left hz)
    rw [inv_act hA] at this
    exact this.trans (by simp [act])
  have b : ‖z‖ ≤ ε * (‖A‖ * ‖A⁻¹‖) * ‖z‖ := by
    calc ‖z‖ = ‖act A⁻¹ (act E z)‖ := (congrArg norm e).trans (norm_neg _)
      _ ≤ ‖A⁻¹‖ * (‖E‖ * ‖z‖) := (act_le _ _).trans (by gcongr; exact act_le _ _)
      _ ≤ ‖A⁻¹‖ * (ε * ‖A‖ * ‖z‖) := by gcongr
      _ = _ := by ring
  by_contra h
  have p := norm_pos_iff.mpr h
  nlinarith

/-- **`lin.numeric.nearby.proof`.** If `A x = b ≠ 0` and `(A + E) y = b + e` with changes of
relative size at most `ε`, and `ε κ < 1` for `κ = ‖A‖ ‖A⁻¹‖`, then `A + E` is invertible and
the relative error of `y` is at most `2 ε κ / (1 - ε κ)`. -/
theorem nearby {A E : Matrix n n 𝕜} (hA : IsUnit A) {x y b e : EuclideanSpace 𝕜 n} {ε : ℝ}
    (hx : act A x = b) (hb : b ≠ 0) (hy : act (A + E) y = b + e) (hε : 0 ≤ ε)
    (hE : ‖E‖ ≤ ε * ‖A‖) (he : ‖e‖ ≤ ε * ‖b‖) (small : ε * (‖A‖ * ‖A⁻¹‖) < 1) :
    IsUnit (A + E) ∧
      ‖y - x‖ / ‖x‖ ≤ 2 * ε * (‖A‖ * ‖A⁻¹‖) / (1 - ε * (‖A‖ * ‖A⁻¹‖)) := by
  refine ⟨step1 hA hE small, ?_⟩
  -- Step 2: `y - x = A⁻¹ (e - E y)`
  have diff : y - x = act A⁻¹ (e - act E y) := by
    rw [← inv_act hA (y - x), act_sub_right A, hx]
    rw [act_add] at hy
    congr 1
    rw [eq_sub_of_add_eq hy]
    abel
  have bx : ‖b‖ ≤ ‖A‖ * ‖x‖ := hx ▸ act_le A x
  have first : ‖y - x‖ ≤ ‖A⁻¹‖ * (ε * ‖b‖ + ε * ‖A‖ * ‖y‖) := by
    rw [diff]
    refine (act_le _ _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add he ((act_le E y).trans ?_))
    gcongr
  have second : ‖y - x‖ ≤ ε * (‖A‖ * ‖A⁻¹‖) * (‖x‖ + ‖y‖) := by
    refine first.trans ?_
    calc ‖A⁻¹‖ * (ε * ‖b‖ + ε * ‖A‖ * ‖y‖)
        ≤ ‖A⁻¹‖ * (ε * (‖A‖ * ‖x‖) + ε * ‖A‖ * ‖y‖) := by gcongr
      _ = _ := by ring
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hb (by rw [← hx, act_zero])
  have px : 0 < ‖x‖ := norm_pos_iff.mpr x0
  set κ := ‖A‖ * ‖A⁻¹‖ with hκ
  have κ0 : 0 ≤ κ := by positivity
  set r := ‖y - x‖ / ‖x‖ with hr
  have rx : ‖y - x‖ = r * ‖x‖ := by rw [hr]; field_simp
  have ny : ‖y‖ ≤ (1 + r) * ‖x‖ := by
    have := norm_add_le (y - x) x
    rw [sub_add_cancel, rx] at this
    linarith
  have third : r ≤ ε * κ * (2 + r) := by
    refine le_of_mul_le_mul_right ?_ px
    calc r * ‖x‖ ≤ ε * κ * (‖x‖ + ‖y‖) := rx ▸ second
      _ ≤ ε * κ * (‖x‖ + (1 + r) * ‖x‖) := by gcongr
      _ = _ := by ring
  rw [le_div_iff₀ (by linarith)]
  linarith

omit [Fintype m] in
/-- The rank-one matrix `r y*` sends `z` to `(y* z) r`. -/
lemma act_rankOne (r : EuclideanSpace 𝕜 m) (y z : EuclideanSpace 𝕜 n) :
    act (vecMulVec r.ofLp (star y.ofLp)) z = (inner 𝕜 y z) • r := by
  ext i
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [vecMulVec_apply]
  ring

omit [Fintype m] in
lemma act_smul_left (A : Matrix m n 𝕜) (c : 𝕜) (x : EuclideanSpace 𝕜 n) :
    act (c • A) x = c • act A x := by simp [act]

/-- The numbers `ε ≥ 0` for which `y` solves exactly a system that differs from `A x = b` by
changes of relative size at most `ε`. -/
def Allowed (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) : Set ℝ :=
  {ε | 0 ≤ ε ∧ ∃ (E : Matrix m n 𝕜) (e : EuclideanSpace 𝕜 m),
    act (A + E) y = b + e ∧ ‖E‖ ≤ ε * ‖A‖ ∧ ‖e‖ ≤ ε * ‖b‖}

/-- **`lin.numeric.residual.proof`.** For `b ≠ 0` the smallest allowed `ε` is
`‖b - A y‖ / (‖A‖ ‖y‖ + ‖b‖)`. -/
theorem residual (A : Matrix m n 𝕜) {b : EuclideanSpace 𝕜 m} (hb : b ≠ 0)
    (y : EuclideanSpace 𝕜 n) :
    IsLeast (Allowed A b y) (‖b - act A y‖ / (‖A‖ * ‖y‖ + ‖b‖)) := by
  have pb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  set r := b - act A y with hr
  set N := ‖A‖ * ‖y‖ + ‖b‖ with hN
  have pN : 0 < N := by positivity
  constructor
  · -- Step 2: the number is reached
    refine ⟨by positivity, ?_⟩
    let e : EuclideanSpace 𝕜 m := -((‖b‖ / N : ℝ) : 𝕜) • r
    have ne : ‖e‖ = ‖r‖ / N * ‖b‖ := by
      rw [norm_smul, norm_neg, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      ring
    by_cases y0 : y = 0
    · refine ⟨0, e, ?_, by rw [norm_zero]; positivity, ne.le⟩
      have Nb : N = ‖b‖ := by simp [hN, y0]
      have rb : r = b := by simp [hr, y0, act_zero]
      have eb : e = -b := by
        simp only [e, Nb, rb, div_self pb.ne', RCLike.ofReal_one, neg_smul, one_smul]
      rw [y0, act_zero, eb, add_neg_cancel]
    · have py : 0 < ‖y‖ := norm_pos_iff.mpr y0
      let c : ℝ := ‖A‖ * ‖y‖ / N * (1 / ‖y‖ ^ 2)
      let E : Matrix m n 𝕜 := (c : 𝕜) • vecMulVec r.ofLp (star y.ofLp)
      have Ey : act E y = ((‖A‖ * ‖y‖ / N : ℝ) : 𝕜) • r := by
        rw [act_smul_left, act_rankOne, smul_smul, inner_self_eq_norm_sq_to_K]
        congr 1
        rw [← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
        congr 1
        simp only [c]
        field_simp
      have share : act E y - e = r := by
        simp only [e]
        rw [Ey, neg_smul, sub_neg_eq_add, ← add_smul, ← RCLike.ofReal_add, ← add_div, ← hN,
          div_self pN.ne', RCLike.ofReal_one, one_smul]
      refine ⟨E, e, ?_, ?_, ne.le⟩
      · rw [act_add, sub_eq_iff_eq_add.mp share, hr]
        abel
      · refine norm_le _ (by positivity) fun z => ?_
        have cs : ‖act (vecMulVec r.ofLp (star y.ofLp)) z‖ ≤ ‖r‖ * ‖y‖ * ‖z‖ := by
          rw [act_rankOne, norm_smul]
          calc _ ≤ ‖y‖ * ‖z‖ * ‖r‖ := by gcongr; exact norm_inner_le_norm y z
            _ = _ := by ring
        rw [act_smul_left, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        calc _ ≤ c * (‖r‖ * ‖y‖ * ‖z‖) := by gcongr
          _ = _ := by simp only [c]; field_simp
  · -- Step 1: no smaller number will do
    rintro ε ⟨hε, E, e, h, hE, he⟩
    have re : r = act E y - e := by
      rw [act_add] at h
      rw [hr, eq_sub_of_add_eq h]
      abel
    rw [div_le_iff₀ pN]
    calc ‖r‖ ≤ ‖act E y‖ + ‖e‖ := re ▸ norm_sub_le _ _
      _ ≤ ε * ‖A‖ * ‖y‖ + ε * ‖b‖ := by
        gcongr
        exact (act_le _ _).trans (by gcongr)
      _ = ε * N := by rw [hN]; ring

end Arche.Lessons.Next.C4Numeric.Nearby
