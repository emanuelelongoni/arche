import Mathlib
open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries ArithmeticFunction Finset
open scoped MatrixGroups ArithmeticFunction.sigma
namespace Arche.Lessons.ModularForms.SigmaSeven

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

private lemma coeff8 (m : ℕ) :
    (qExpansion 1 (E (k := 8) (by decide))).coeff m =
      if m = 0 then 1 else 480 * (σ 7 m : ℂ) := by
  rw [E_qExpansion_coeff _ (by decide), b8]
  norm_num

/-- nt.modforms.sigma-seven.proof. Identify the two normalized weight-eight
forms, separate the endpoints of the Cauchy product and divide by 480. -/
theorem sigmaSeven (n : ℕ) (hn : 0 < n) :
    σ 7 n = σ 3 n + 120 * ∑ m ∈ Ico 1 n, σ 3 m * σ 3 (n-m) := by
  have he : E (k := 8) (by decide) = E₄.mul E₄ := by
    apply identified (by decide)
    rw [coeff8, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul]
    simp [coeff4]
  have h := coeff8 n
  rw [he, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, splitProduct _ _ n hn,
    coeff4, coeff4, ite_eq_right hn.ne', ite_eq_left rfl, ite_eq_right hn.ne'] at h
  have interior :
      (∑ m ∈ Ico 1 n, (qExpansion 1 E₄).coeff m * (qExpansion 1 E₄).coeff (n-m)) =
      240^2 * ∑ m ∈ Ico 1 n, (σ 3 m : ℂ) * σ 3 (n-m) := by
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    rw [coeff4, coeff4, ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  rw [interior] at h
  apply Nat.cast_injective (R := ℂ)
  push_cast
  linear_combination -h / 480


end Arche.Lessons.ModularForms.SigmaSeven



