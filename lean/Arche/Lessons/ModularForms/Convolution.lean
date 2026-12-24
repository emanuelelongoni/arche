import Mathlib
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries ArithmeticFunction Finset
open scoped MatrixGroups ArithmeticFunction.sigma
namespace Arche.Lessons.ModularForms.Convolution

-- The constant term determines a form in these weights. Use the cited
-- structure theorem's division by Δ and negative-weight vanishing.
private lemma identified {k : ℤ} (hk : k < 12) (f g : ModularForm 𝒮ℒ k)
    (h : (qExpansion 1 f).coeff 0 = (qExpansion 1 g).coeff 0) : f = g := by
  have hc : (qExpansion 1 (f - g)).coeff 0 = 0 := by
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      map_sub, h, sub_self]
  let F := toCuspForm (f - g) hc
  have hz := levelOne_neg_weight_eq_zero (show k - 12 < 0 by omega)
    (CuspForm.discriminantEquiv F)
  apply sub_eq_zero.mp
  ext z
  have he := ModularForm.discriminant_mul_discriminantEquiv_apply F z
  rw [hz, Pi.zero_apply, mul_zero] at he
  exact he.symm

private lemma splitProduct (p q : PowerSeries ℂ) (n : ℕ) (hn : 0 < n) :
    (p*q).coeff n = p.coeff 0 * q.coeff n + p.coeff n * q.coeff 0 +
      ∑ m ∈ Ico 1 n, p.coeff m * q.coeff (n-m) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j), sum_range_succ,
    ← sum_range_add_sum_Ico _ hn, range_one, sum_singleton, tsub_zero, tsub_self]
  ring

private lemma coeff4 (m : ℕ) :
    (qExpansion 1 E₄).coeff m = if m = 0 then 1 else 240 * (σ 3 m : ℂ) := by
  rw [show E₄ = E (k := 4) (by decide) from rfl, E_qExpansion_coeff _ (by decide)]
  norm_num

private lemma b8 : bernoulli 8 = -1/30 := by
  rw [bernoulli, bernoulli'_def 8]
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  norm_num [sum_range_succ, Nat.choose, h7]

private lemma coeff6 (m : ℕ) :
    (qExpansion 1 E₆).coeff m = if m = 0 then 1 else -504 * (σ 5 m : ℂ) := by
  rw [show E₆ = E (k := 6) (by decide) from rfl, E_qExpansion_coeff _ (by decide)]
  norm_num

private lemma coeff10 (m : ℕ) :
    (qExpansion 1 (E (k := 10) (by decide))).coeff m =
      if m = 0 then 1 else -264 * (σ 9 m : ℂ) := by
  have b10 : bernoulli 10 = 5/66 := by
    have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
    have h9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
    have hb := b8
    rw [bernoulli] at hb
    norm_num at hb
    rw [bernoulli, bernoulli'_def 10]
    norm_num [sum_range_succ, Nat.choose, h7, h9, hb]
  rw [E_qExpansion_coeff _ (by decide), b10]
  norm_num

/-- x.nt.modforms.convolution.solution. Compare the weight-ten coefficients. -/
theorem convolution (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Ico 1 n, (σ 3 m : ℚ) * σ 5 (n-m)) =
      (11 * (σ 9 n : ℚ) - 21 * σ 5 n + 10 * σ 3 n) / 5040 := by
  have he : E (k := 10) (by decide) = E₄.mul E₆ := by
    apply identified (by decide)
    rw [coeff10, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul]
    simp [coeff4, coeff6]
  have h := coeff10 n
  rw [he, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, splitProduct _ _ n hn,
    coeff4, coeff6, coeff4, coeff6] at h
  simp [hn.ne'] at h
  have interior :
      (∑ m ∈ Ico 1 n, (qExpansion 1 E₄).coeff m * (qExpansion 1 E₆).coeff (n-m)) =
      240*(-504) * ∑ m ∈ Ico 1 n, (σ 3 m : ℂ) * σ 5 (n-m) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    rw [coeff4, coeff6, ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  rw [interior] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast
  linear_combination -h / 120960

/-- x.nt.modforms.convolution.solution, the check at two. -/
theorem checkTwo :
    (∑ m ∈ Ico 1 2, (σ 3 m : ℚ) * σ 5 (2-m)) = 1 ∧
    (11 * (σ 9 2 : ℚ) - 21 * σ 5 2 + 10 * σ 3 2) / 5040 = 1 := by
  norm_num [show Ico 1 2 = ({1} : Finset ℕ) by decide, sigma_apply]

end Arche.Lessons.ModularForms.Convolution



