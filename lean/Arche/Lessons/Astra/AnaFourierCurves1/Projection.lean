import Arche.Lessons.Astra.AnaFourierCurves1.Shared

namespace Arche.Lessons.Astra.AnaFourierCurves1.Projection
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries

variable {d : ℕ}

/-- The order of the inner product in Lean is conjugate-linear first. -/
def a (v : H d) (n : Z d) := inner ℂ (mFourierLp 2 n) v

lemma coord {v : H d} {f : T d → ℂ} (e : v =ᵐ[volume] f) : a v = mFourierCoeff f := by
  ext1 n
  rw [a,L2.inner_def,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards [e,coeFn_mFourierLp 2 n] with x hx h
  rw [h,hx,RCLike.inner_apply',mFourier_neg,smul_eq_mul]

lemma coe_embed (g : CSpace d) : (embed g : T d → ℂ) =ᵐ[volume] g :=
  ContinuousMap.coeFn_toLp volume g

lemma pairing {v w : H d} {f g : T d → ℂ} (hf : v =ᵐ[volume] f) (hg : w =ᵐ[volume] g) :
    inner ℂ w v = ∫ x, f x * conj (g x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x h k
  rw [h,k,RCLike.inner_apply]

lemma energy {v : H d} {f : T d → ℂ} (hf : v =ᵐ[volume] f) :
    ‖v‖^2 = ∫ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal]
  have h := pairing hf hf
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.mul_conj',Complex.ofReal_pow] at h ⊢
  exact h

lemma wave_sum (s : Finset (Z d)) (c : Z d → ℂ) :
    embed (poly s c) = ∑ n ∈ s, c n • mFourierLp 2 n := by
  rw [poly, map_sum]
  exact Finset.sum_congr rfl fun n _ => map_smul _ _ _

/-- Orthonormality here is the product integral of the one-dimensional
characters, as in Mathlib's proof of orthonormal_mFourier. -/
theorem square (s : Finset (Z d)) (c : Z d → ℂ) :
    ‖embed (poly s c)‖^2 = ∑ n ∈ s, ‖c n‖^2 := by
  have h := orthonormal_mFourier.inner_sum c c s
  rw [← wave_sum,inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow,Complex.ofReal_sum,Complex.conj_mul'] at h ⊢
  exact h

lemma perpendicular (v : H d) (s : Finset (Z d)) (c : Z d → ℂ) :
    inner ℂ (embed (poly s c)) (v - embed (poly s (a v))) = 0 := by
  rw [wave_sum,wave_sum,sum_inner]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [inner_smul_left,inner_sub_right,orthonormal_mFourier.inner_right_sum (a v) hn]
  simp [a]

/-- Step 2. Pythagoras applied to the projection and the residual. -/
theorem remainder (v : H d) (s : Finset (Z d)) :
    ‖v - embed (poly s (a v))‖^2 = ‖v‖^2 - ∑ n ∈ s, ‖a v n‖^2 := by
  have e := norm_add_sq (𝕜 := ℂ) (embed (poly s (a v))) (v - embed (poly s (a v)))
  rw [add_sub_cancel,perpendicular,square,map_zero] at e
  linarith

theorem best (v : H d) (s : Finset (Z d)) (c : Z d → ℂ) :
    ‖v - embed (poly s (a v))‖ ≤ ‖v - embed (poly s c)‖ := by
  let u := embed (poly s (a v))
  let w := embed (poly s c)
  have e := norm_add_sq (𝕜 := ℂ) (u - w) (v - u)
  rw [inner_sub_left,perpendicular,perpendicular,sub_zero,map_zero,
    show u - w + (v-u) = v-w by abel] at e
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖v-u‖^2 ≤ ‖v-w‖^2
  linarith [sq_nonneg ‖u-w‖]

lemma bound (v : H d) (s : Finset (Z d)) : ∑ n ∈ s, ‖a v n‖^2 ≤ ‖v‖^2 :=
  sub_nonneg.mp ((remainder v s) ▸ (sq_nonneg ‖v - embed (poly s (a v))‖))

lemma bessel (v : H d) : Summable (fun n => ‖a v n‖^2) ∧ (∑' n, ‖a v n‖^2) ≤ ‖v‖^2 :=
  ⟨summable_of_sum_le (fun _ => sq_nonneg _) (bound v),
   Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (bound v)⟩

theorem contraction (v : H d) (N : ℕ) : ‖embed (avg (a v) N)‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [avg,square]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (bound v (box d N))
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (norm_wt N n)) _

lemma sub (v w : H d) (N : ℕ) :
    embed (avg (a v) N) - embed (avg (a w) N) = embed (avg (a (v-w)) N) := by
  rw [← map_sub]
  congr 1
  ext1 x
  simp only [sub_apply,avg,poly_apply,a,inner_sub_right,mul_sub,sub_mul,Finset.sum_sub_distrib]
end
end Arche.Lessons.Astra.AnaFourierCurves1.Projection

