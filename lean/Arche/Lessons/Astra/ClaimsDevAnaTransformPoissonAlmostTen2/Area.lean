import Arche.Lessons.Transform.InversionCommuting

open MeasureTheory Filter Real FourierTransform
open scoped FourierTransform SchwartzMap Real
open Arche.Lessons.Transform.InversionCommuting (bell bellSchwartz)
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Area

abbrev S := 𝓢(ℝ, ℂ)
def samples (f : S) := ∑' n : ℤ, f n
def area (f : S) := ∫ x, f x
def exactArea (f : S) := samples f = area f

lemma summable (f : S) : Summable (fun n : ℤ => f n) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

lemma poisson (f : S) : samples f = samples (𝓕 f) := by
  simpa [samples] using f.tsum_eq_tsum_fourier 0

lemma at_zero (f : S) : area f = 𝓕 f 0 := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp [area]

lemma criterion (f : S) :
    exactArea f ↔ (∑' k : ℤ, if k = 0 then 0 else 𝓕 f k) = 0 := by
  rw [exactArea, poisson, at_zero, samples, (summable (𝓕 f)).tsum_eq_add_tsum_ite 0]
  simp

lemma all_nonzero (f : S) (h : ∀ k : ℤ, k ≠ 0 → 𝓕 f k = 0) : exactArea f := by
  rw [exactArea, poisson, at_zero, samples, tsum_eq_single 0 (fun k hk => h k hk)]
  simp

lemma away (f : S) (h : ∀ ξ : ℝ, 1 ≤ |ξ| → 𝓕 f ξ = 0) : exactArea f := by
  apply all_nonzero
  intro k hk
  apply h
  have p : 1 ≤ |k| := by have := abs_pos.mpr hk; omega
  exact_mod_cast p

lemma difference (f g : S) (h : ∀ x, f x = g x - g (x - 1)) :
    samples f = 0 ∧ area f = 0 := by
  have sm : Summable (fun n : ℤ => g ((n:ℝ) - 1)) := by
    simpa [Function.comp_def] using (summable g).comp_injective (Equiv.subRight (1:ℤ)).injective
  have e : (∑' n : ℤ, g ((n:ℝ) - 1)) = ∑' n : ℤ, g n := by
    simpa using (Equiv.subRight (1:ℤ)).tsum_eq fun n => g n
  constructor
  · simp_rw [samples, h, (summable g).tsum_sub sm, e, sub_self]
  · simp_rw [area, h, integral_sub g.integrable (g.integrable.comp_sub_right 1),
      integral_sub_right_eq_self, sub_self]

/-- A narrow bump centered at any prescribed nonzero integer. -/
lemma gap_witness (m : ℤ) (hm : m ≠ 0) :
    ∃ f : S, (∀ ξ : ℝ, |ξ| ≤ 1/2 → 𝓕 f ξ = 0) ∧
      (∀ k : ℤ, 𝓕 f k = if k = m then 1 else 0) ∧
      samples f = 1 ∧ area f = 0 := by
  let b : ContDiffBump (m:ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let B : S := (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have val (x : ℝ) : B x = (b x : ℂ) := rfl
  have low (ξ : ℝ) (hξ : |ξ| ≤ 1/2) : B ξ = 0 := by
    rw [val, Complex.ofReal_eq_zero]
    apply b.zero_of_le_dist
    have d : 1 ≤ |(m:ℝ)| := by exact_mod_cast (show 1 ≤ |m| by have := abs_pos.mpr hm; omega)
    rw [Real.dist_eq, abs_sub_comm]
    change 1/2 ≤ _
    linarith [abs_sub_abs_le_abs_sub (m:ℝ) ξ]
  have lattice (k : ℤ) : B k = if k = m then 1 else 0 := by
    rw [val]
    split_ifs with h
    · subst k
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      simp
    · rw [Complex.ofReal_eq_zero]
      apply b.zero_of_le_dist
      rw [Real.dist_eq]
      have d : 1 ≤ |(k:ℝ)-m| := by exact_mod_cast (show 1 ≤ |k-m| by have := abs_pos.mpr (sub_ne_zero.mpr h); omega)
      exact le_trans (by change (1/2:ℝ) ≤ 1; norm_num) d
  refine ⟨𝓕⁻ B, ?_⟩
  rw [poisson, at_zero, fourier_fourierInv_eq]
  refine ⟨low, lattice, ?_, low 0 (by norm_num)⟩
  simp [samples, lattice]

lemma gaussian :
    ∃ f : S, ⇑f = bell ∧ Function.Even (⇑f) ∧ area f = 1 ∧
      ∃ s : ℝ, 1 < s ∧ samples f = s := by
  obtain ⟨f,hf⟩ := bellSchwartz
  have a : area f = 1 := by
    rw [area,hf]
    unfold bell
    have hp : 0 < (π:ℂ).re := by simpa using Real.pi_pos
    rw [integral_gaussian_complex hp, div_self (by exact_mod_cast Real.pi_ne_zero)]
    simp
  refine ⟨f,hf,?_,a, ∑' n : ℤ, ‖f n‖,?_,?_⟩
  · intro x
    rw [hf]
    simp [bell]
  · have l := (summable f).norm.sum_le_tsum ({0,1} : Finset ℤ) (fun _ _ => norm_nonneg _)
    refine lt_of_lt_of_le ?_ l
    simp [hf,bell,Complex.exp_ne_zero]
  · rw [Complex.ofReal_tsum, samples]
    apply tsum_congr
    intro n
    rw [hf, bell, norm_cexp_neg_mul_sq, Complex.ofReal_re]
    push_cast
    rfl

theorem exactly_the_area :
    (∀ f : S, area f = 𝓕 f 0 ∧ samples f = samples (𝓕 f) ∧
      (exactArea f ↔ (∑' k : ℤ, if k = 0 then 0 else 𝓕 f k) = 0)) ∧
    (∀ f : S, (∀ ξ : ℝ, 1 ≤ |ξ| → 𝓕 f ξ = 0) → exactArea f) ∧
    (∀ f : S, (∀ k : ℤ, k ≠ 0 → 𝓕 f k = 0) → exactArea f) ∧
    (∃ f : S, (∀ ξ : ℝ, |ξ| ≤ 1/2 → 𝓕 f ξ = 0) ∧
      samples f = 1 ∧ area f = 0 ∧ ¬ exactArea f) ∧
    (∀ f g : S, (∀ x, f x = g x - g (x - 1)) → samples f = 0 ∧ area f = 0 ∧ exactArea f) ∧
    (∃ f : S, ⇑f = bell ∧ Function.Even (⇑f) ∧ area f = 1 ∧ ¬ exactArea f ∧
      ∃ s : ℝ, 1 < s ∧ samples f = s) := by
  refine ⟨fun f => ⟨at_zero f, poisson f, criterion f⟩, away, all_nonzero, ?_, ?_, ?_⟩
  · obtain ⟨f,g,_,s,a⟩ := gap_witness 1 one_ne_zero
    exact ⟨f,g,s,a,by simp [exactArea,s,a]⟩
  · intro f g h
    obtain ⟨s,a⟩ := difference f g h
    exact ⟨s,a,s.trans a.symm⟩
  · obtain ⟨f,hf,e,a,s,hs,w⟩ := gaussian
    refine ⟨f,hf,e,a,?_,s,hs,w⟩
    rw [exactArea,w,a]
    exact_mod_cast hs.ne'

end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen2.Area
