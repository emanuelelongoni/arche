/-
Copyright (c) 2025 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
import Mathlib
-- Row differentiation and regrouping adapted from Mathlib's
-- NumberTheory.ModularForms.EisensteinSeries.QExpansion.
namespace Arche.Lessons.ModularForms.Eisenstein
noncomputable section
open scoped MatrixGroups
open Set Metric TopologicalSpace Function Filter Complex ArithmeticFunction
  ModularForm EisensteinSeries

open scoped Real Nat ArithmeticFunction.sigma Topology

open UpperHalfPlane hiding I

local notation "ℍₒ" => upperHalfPlaneSet

def lattice (k : ℕ) (z : ℍ) := ∑' v, eisSummand k v z

open Matrix in
/-- nt.modforms.eisenstein.proof, step 1. Reindex the lattice. -/
lemma transform (k : ℕ) (A : SL(2, ℤ)) (z : ℍ) :
    lattice k (A • z) = denom A z ^ k * lattice k z := by
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun v => v ᵥ* A
      invFun := fun v => v ᵥ* (A⁻¹ : SL(2, ℤ))
      left_inv := fun v => by simp [vecMul_vecMul, mul_adjugate, A.det_coe]
      right_inv := fun v => by simp [vecMul_vecMul, adjugate_mul, A.det_coe] }
  unfold lattice
  simp_rw [eisSummand_SL2_apply, zpow_natCast, tsum_mul_left]
  exact congrArg (_ * ·) (e.tsum_eq (fun v => eisSummand k v z))

lemma scale {k : ℕ} (hk : 3 ≤ k) :
    lattice k = ⇑((2 * riemannZeta k : ℂ) • E hk) := by
  funext z
  change (∑' v, eisSummand k v z) = 2 * riemannZeta k * E hk z
  rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    show E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply, smul_eq_mul]
  ring

private lemma iteratedDerivWithin_cexp_aux (k m : ℕ) (p : ℝ) {S : Set ℂ} (hs : IsOpen S) :
    EqOn (iteratedDerivWithin k (fun s : ℂ ↦ cexp (2 * π * I * m * s / p)) S)
    (fun s ↦ (2 * π * I * m / p) ^ k * cexp (2 * π * I * m * s / p)) S := by
  apply EqOn.trans (iteratedDerivWithin_of_isOpen hs)
  intro x hx
  have : (fun s ↦ cexp (2 * π * I * m * s / p)) = fun s ↦ cexp (((2 * π * I * m) / p) * s) := by
    ext z
    ring_nf
  simp only [this, iteratedDeriv_cexp_const_mul]
  ring_nf

private lemma iteratedDerivWithin_tsum_exp_aux_eq {k : ℕ} (hk : 1 ≤ k) (z : ℍ) :
    iteratedDerivWithin k (fun z ↦ ((π * I) -
    (2 * π * I) * ∑' n : ℕ, cexp (2 * π * I * z) ^ n)) ℍₒ z =
    -(2 * π * I) ^ (k + 1) * ∑' n : ℕ, n ^ k * cexp (2 * π * I * z) ^ n := by
  have : iteratedDerivWithin k (fun z ↦ ((π * I) -
    (2 * π * I) * ∑' n : ℕ, cexp (2 * π * I * z) ^ n)) ℍₒ z =
    -(2 * π * I) * ∑' n : ℕ, iteratedDerivWithin k (fun s : ℂ ↦ cexp (2 * π * I * s) ^ n) ℍₒ z := by
    rw [iteratedDerivWithin_const_sub hk, iteratedDerivWithin_fun_neg,
      iteratedDerivWithin_const_mul (by simpa using z.coe_im_pos)
        (isOpen_upperHalfPlaneSet.uniqueDiffOn)]
    · simp only [iteratedDerivWithin_tsum_cexp_eq, neg_mul]
    · exact (contDiffOn_tsum_cexp k).contDiffWithinAt (by simpa using z.coe_im_pos)
  have h : -(2 * π * I * (2 * π * I) ^ k) * ∑' (n : ℕ), n ^ k * cexp (2 * π * I * z) ^ n =
        -(2 * π * I) * ∑' n : ℕ, (2 * π * I * n) ^ k * cexp (2 * π * I * z) ^ n := by
    simp_rw [← tsum_mul_left]
    congr
    ext y
    ring
  simp only [this, neg_mul, pow_succ', h, neg_inj, mul_eq_mul_left_iff, mul_eq_zero,
    OfNat.ofNat_ne_zero, ofReal_eq_zero, Real.pi_ne_zero, or_self, I_ne_zero, or_false]
  congr
  ext n
  have := exp_nsmul' (p := 1) (a := 2 * π * I) (n := n)
  simp_rw [div_one] at this
  simpa [this, UpperHalfPlane.coe] using
    iteratedDerivWithin_cexp_aux k n 1 isOpen_upperHalfPlaneSet z.coe_im_pos

/-- This is one key identity relating infinite series to q-expansions which shows that
`∑' n, 1 / (z + n) ^ (k + 1) = ((-2 π I) ^ (k + 1) / k !) * ∑' n, n ^ k q ^n` where
`q = cexp (2 π I z)`. -/
theorem row {k : ℕ} (hk : 1 ≤ k) (z : ℍ) :
    ∑' n : ℤ, 1 / ((z : ℂ) + n) ^ (k + 1) = ((-2 * π * I) ^ (k + 1) / k !) *
    ∑' n : ℕ, n ^ k * cexp (2 * π * I * z) ^ n := by
  have : (-1) ^ k * k ! * ∑' n : ℤ, 1 / ((z : ℂ) + n) ^ (k + 1) =
    -(2 * π * I) ^ (k + 1) * ∑' n : ℕ, n ^ k * cexp (2 * π * I * z) ^ n := by
    rw [← iteratedDerivWithin_tsum_exp_aux_eq hk z,
      ← iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hk (by simpa using z.coe_im_pos)]
    exact iteratedDerivWithin_congr (fun x hx ↦ by (simpa using pi_mul_cot_pi_q_exp ⟨x, hx⟩))
      (by simpa using z.coe_im_pos)
  simp_rw [(eq_inv_mul_iff_mul_eq₀ (by simp [Nat.factorial_ne_zero])).mpr this, ← tsum_mul_left]
  congr
  ext n
  rw [show (-2 * π * I) ^ (k + 1) = (-1) ^ (k + 1) * (2 * π * I) ^ (k + 1) by rw [← neg_pow]; ring]
  field_simp
  ring_nf
  simp [Nat.mul_two]

theorem row_pnat {k : ℕ} (hk : 1 ≤ k) (z : ℍ) :
    ∑' n : ℤ, 1 / ((z : ℂ) + n) ^ (k + 1) = ((-2 * π * I) ^ (k + 1) / k !) *
    ∑' n : ℕ+, n ^ k * cexp (2 * π * I * z) ^ (n : ℕ) := by
  rw [row hk z, ← tsum_zero_pnat_eq_tsum_nat]
  · simp [show k ≠ 0 by grind]
  · apply (summable_pow_mul_cexp k 1 z).congr
    simp

lemma byRows {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (z : ℍ) :
    ∑' v, eisSummand k v z = 2 * riemannZeta k + 2 * ((-2 * π * I) ^ k / (k - 1)!) *
    ∑' (n : ℕ+), σ (k - 1) n * cexp (2 * π * I * z) ^ (n : ℕ) := by
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq, finTwoArrowEquiv_symm_apply,
    Summable.tsum_prod (summable_prod_eisSummand hk z),
    tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦ ?h₁)
      (by simpa using (summable_prod_eisSummand hk z).prod)]
  case h₁ =>
    nth_rewrite 1 [← tsum_comp_neg]
    exact tsum_congr fun y ↦ by simp [eisSummand, ← neg_add _ (y : ℂ), -neg_add_rev, hk2.neg_pow]
  have H (b : ℕ+) := row_pnat (k := k - 1) (by grind)
    ⟨b * z, by simpa using z.coe_im_pos⟩
  simp_rw [show k - 1 + 1 = k by grind, one_div] at H
  simp only [neg_mul] at H
  rw [nsmul_eq_mul, mul_assoc]
  congr
  · simp [eisSummand, two_mul_riemannZeta_eq_tsum_int_inv_pow_of_even (by grind) hk2]
  · suffices ∑' (m : ℕ+) (n : ℕ+), (n : ℕ) ^ (k - 1) * cexp (2 * π * I * (m * z)) ^ (n : ℕ) =
        ∑' (m : ℕ+) (n : ℕ+), (n : ℕ) ^ (k - 1) * cexp (2 * π * I * z) ^ (m * n : ℕ) by
      simp [eisSummand, H, tsum_mul_left,
        ← tsum_prod_pow_eq_tsum_sigma (k - 1) (norm_exp_two_pi_I_lt_one z), this]
    simp_rw [← Complex.exp_natCast_mul]
    exact tsum_congr₂ (fun m n ↦ by push_cast; ring_nf)

lemma normalizedRows {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (z : ℍ) :
    E hk z = 1 + (riemannZeta k)⁻¹ * (-2 * π * I) ^ k / (k - 1)! *
    ∑' n : ℕ+, σ (k - 1) n * cexp (2 * π * I * z) ^ (n : ℤ) := by
  rw [show E hk z = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k z from rfl,
    eisensteinSeriesSIF_apply 0 k z, eisensteinSeries]
  have HE1 := byRows hk hk2 z
  have HE2 := tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z
  have z2 : riemannZeta k ≠ 0 := riemannZeta_ne_zero_of_one_lt_re <| by norm_cast; grind
  simp [eisSummand, eisensteinSeries, ← inv_mul_eq_iff_eq_mul₀ z2] at HE1 HE2 ⊢
  grind

private lemma eisensteinSeries_coeff_identity {k : ℕ} (hk2 : Even k) (hkn0 : k ≠ 0) :
    (riemannZeta k)⁻¹ * (-2 * π * I) ^ k / (k - 1)! = -(2 * k / bernoulli k) := by
  have h2 : k = 2 * (k / 2 - 1 + 1) := by grind
  set m := k / 2 - 1
  rw [h2, Nat.cast_mul 2 (m + 1), Nat.cast_two, riemannZeta_two_mul_nat (show m + 1 ≠ 0 by grind),
    show (2 * (m + 1))! = 2 * (m + 1) * (2 * m + 1)! by grind [Nat.factorial_succ],
    show 2 * (m + 1) - 1 = 2 * m + 1 by grind, mul_pow, mul_pow, pow_mul I, I_sq]
  norm_cast
  simp [field]
  grind


def series (k : ℕ) (z : ℍ) :=
  ∑' n : ℕ+, σ (k-1) n * cexp (2 * π * I * z) ^ (n : ℕ)

/-- nt.modforms.eisenstein.proof. Absolute summability, the modular form,
its value at infinity, normalization, and the divisor expansion. -/
theorem expansion {k : ℕ} (hk : 4 ≤ k) (he : Even k) :
    (∀ z, Summable (eisSummand k · z)) ∧
    (∃ F : ModularForm 𝒮ℒ k, ⇑F = lattice k) ∧
    Tendsto (lattice k) atImInfty (𝓝 (2 * riemannZeta k)) ∧
    ∀ z, lattice k z / (2 * riemannZeta k) = E (by omega : 3 ≤ k) z ∧
      E (by omega : 3 ≤ k) z = 1 - (2 * k / bernoulli k) * series k z := by
  have h : 3 ≤ k := by omega
  have hx (z : ℍ) : E h z = 1 - (2 * k / bernoulli k) * series k z := by
    rw [normalizedRows h he z, eisensteinSeries_coeff_identity he (by omega)]
    simp [series, sub_eq_add_neg]
  have hs : Tendsto (series k) atImInfty (𝓝 0) := by
    have hsum (z : ℍ) : HasSum
        (fun n : ℕ => (σ (k-1) n : ℂ) • Periodic.qParam 1 z ^ n) (series k z) := by
      have hh := summable_sigma_mul_cexp_pow (k := k) (by omega) z
      unfold series
      have ht := hh.hasSum
      rw [← tsum_zero_pnat_eq_tsum_nat hh] at ht
      simpa [Periodic.qParam] using ht
    simpa using (UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion
      (c := fun n => (σ (k-1) n : ℂ)) one_pos hsum)
  have hl : Tendsto (⇑(E h)) atImInfty (𝓝 1) := by
    rw [funext hx]
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
      (hs.const_mul (2 * k / (bernoulli k : ℂ)))
  refine ⟨summable_eisSummand h, ⟨_, (scale h).symm⟩, ?_, fun z => ⟨?_, hx z⟩⟩
  · rw [scale h]
    simpa only [mul_one] using! hl.const_mul (2 * riemannZeta k)
  · have hn : riemannZeta k ≠ 0 := riemannZeta_ne_zero_of_one_lt_re <| by norm_cast; grind
    rw [scale h]
    change 2 * riemannZeta k * E h z / _ = _
    field_simp

/-- nt.modforms.eisenstein.proof, the three specializations. -/
theorem examples (z : ℍ) :
    E₄ z = 1 + 240 * series 4 z ∧ E₆ z = 1 - 504 * series 6 z ∧
    E (k := 8) (by decide) z = 1 + 480 * series 8 z := by
  have b8 : bernoulli 8 = -1/30 := by
    rw [bernoulli, bernoulli'_def 8]
    have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.choose, h7]
  have h (k : ℕ) (a : 4 ≤ k) (b : Even k) := ((expansion a b).2.2.2 z).2
  change E (k := 4) _ z = _ ∧ E (k := 6) _ z = _ ∧ _
  rw [h 4 (by decide) (by decide), h 6 (by decide) (by decide), h 8 (by decide) (by decide)]
  norm_num [b8]

end
end Arche.Lessons.ModularForms.Eisenstein
