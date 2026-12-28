import Arche.Lessons.FourierPointwise.Shared
import Arche.Lessons.FourierSeries.Bessel

open Filter Topology
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.Pointwise
open Arche.Lessons.FourierPointwise.Shared
open Arche.Lessons.FourierSeries.Bessel

lemma sines (x : ℝ) : ∃ b : ℝ, ∀ N : ℕ,
    ‖∑ n ∈ Finset.range N, Real.sin (2 * π * ((n:ℝ)+1) * x)‖ ≤ b := by
  let z := wave 1 x
  have hz : ‖z‖ = 1 := wave_norm _ _
  have ident (n : ℕ) : Real.sin (2 * π * ((n:ℝ)+1) * x) = (z^(n+1)).im := by
    have pw (k : ℕ) : z^k = wave k x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,ih,show z = wave 1 x from rfl, wave_mul]; simp
    rw [pw,wave_trig]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
    push_cast
    rfl
  by_cases h : z = 1
  · exact ⟨0,fun N => by simp [ident,h]⟩
  refine ⟨2 / ‖z-1‖, fun N => ?_⟩
  simp_rw [ident, pow_succ]
  rw [← Complex.im_sum,Real.norm_eq_abs]
  apply (Complex.abs_im_le_norm _).trans
  rw [← Finset.sum_mul, geom_sum_eq h, norm_mul, hz, mul_one, norm_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by rw [norm_pow,hz,one_pow,norm_one]; norm_num)) (norm_nonneg _)

lemma converges (x : ℝ) : ∃ l : ℝ, Tendsto (fun N : ℕ =>
    ∑ n ∈ Finset.range N, Real.sin (2 * π * ((n:ℝ)+1) * x) / √((n:ℝ)+1)) atTop (𝓝 l) := by
  have mono : Antitone (fun n : ℕ => (√((n:ℝ)+1))⁻¹) := by
    intro m n h
    dsimp only
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))
  have lim : Tendsto (fun n : ℕ => (√((n:ℝ)+1))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (show Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop from
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  obtain ⟨b,hb⟩ := sines x
  simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using cauchySeq_tendsto_of_complete
    (mono.cauchySeq_series_mul_of_tendsto_zero_of_bounded lim hb)

lemma impossible (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1)
    (pos : ∀ n : ℕ, 0 < n → coeff f n = 1 / (2 * Complex.I * (√(n:ℝ) : ℂ))) : False := by
  let g : F := ⟨hp.lift, continuous_quot_lift _ hf⟩
  have h : Summable (fun n : ℕ => ‖coeff f n‖ ^ 2) := by
    refine ((bessel g).1.comp_injective (Nat.cast_injective (R := ℤ))).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [show a g (n:ℤ) = coeff f n from (bridge g n).symm]
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine ((h.mul_left 4).comp_injective Nat.succ_injective).congr fun n => ?_
  simp only [Function.comp_apply,pos _ (Nat.succ_pos _),norm_div,norm_one,norm_mul,
    Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ ↑(n+1 : ℕ))]
  ring

theorem certificate :
    (∀ x : ℝ, ∃ l : ℝ, Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, Real.sin (2 * π * ((n:ℝ)+1) * x) / √((n:ℝ)+1)) atTop (𝓝 l)) ∧
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧ coeff f 0 = 0 ∧
      ∀ n : ℕ, 0 < n →
        coeff f n = 1 / (2 * Complex.I * (√(n:ℝ) : ℂ)) ∧
        coeff f (-(n:ℤ)) = -1 / (2 * Complex.I * (√(n:ℝ) : ℂ)) := by
  refine ⟨converges, ?_⟩
  rintro ⟨f,hf,hp,_,h⟩
  exact impossible f hf hp (fun n hn => (h n hn).1)

end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.Pointwise
