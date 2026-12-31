import Arche.Lessons.Astra.AnaFourierCurves1.Mean

namespace Arche.Lessons.Astra.AnaFourierCurves1.Indicators
noncomputable section
open _root_.MeasureTheory Set Filter Topology UnitAddTorus ComplexConjugate
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaFourierCurves1.Shared
open Arche.Lessons.FourierSeries
open Projection
variable {d : ℕ}

lemma symmetric (N : ℕ) (n : Z d) : conj (wt N n) = wt N (-n) := by
  simp [wt, Fejer.w]

lemma real_coeff {g : T d → ℂ} (h : ∀ y, conj (g y) = g y) (n : Z d) :
    conj (mFourierCoeff g n) = mFourierCoeff g (-n) := by
  rw [mFourierCoeff,← integral_conj,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,smul_eq_mul,map_mul,h,← mFourier_neg]

/-- Opposite frequencies have conjugate coefficients and equal weights.
Pairing the finite sum by n ↦ -n handles the zero mode as well. -/
lemma real_avg {g : T d → ℂ} (h : ∀ y, conj (g y) = g y) (N : ℕ) (x : T d) :
    (avg (mFourierCoeff g) N x).im = 0 := by
  have neg (n : Z d) (e : n ∈ box d N) : -n ∈ box d N := by simpa [mem_box] using e
  rw [← Complex.conj_eq_iff_im, avg, poly_apply,map_sum]
  refine Finset.sum_bij' (fun n _ => -n) (fun n _ => -n) neg neg
    (fun n _ => neg_neg n) (fun n _ => neg_neg n) ?_
  intro n _
  rw [map_mul,map_mul,symmetric,real_coeff h,← mFourier_neg]

/-- The same mean-square approximation used in Step 3, with the
unmodified input as a representative of its L² class. -/
theorem error {g : T d → ℂ} (h : MemLp g 2 volume) :
    Tendsto (fun N => ∫ y, ‖g y - avg (mFourierCoeff g) N y‖^2) atTop (𝓝 0) := by
  let v : H d := h.toLp g
  have e : v =ᵐ[volume] g := h.coeFn_toLp
  have t := ((tendsto_const_nhds (x := v)).sub (Mean.fejer v)).norm.pow 2
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at t
  refine t.congr fun N => ?_
  rw [coord e]
  exact energy ((Lp.coeFn_sub _ _).trans (e.sub (coe_embed _)))
end
end Arche.Lessons.Astra.AnaFourierCurves1.Indicators

