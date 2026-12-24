import Mathlib
import Arche.Lessons.ModularForms.EisensteinTwo
open Function Complex SlashInvariantForm Filter ModularForm ModularGroup EisensteinSeries
open UpperHalfPlane hiding I
open scoped MatrixGroups Real Topology
noncomputable section
namespace Arche.Lessons.ModularForms.Delta
local notation "Δ" => ModularForm.discriminant

def P (z : ℂ) := ModularForm.eta z ^ 24
def J (z : ℂ) := -z⁻¹
def R (z : ℂ) := z ^ 12 * P z

lemma hol (z : ℍ) : DifferentiableAt ℂ P z :=
  (differentiableAt_eta_of_mem_upperHalfPlaneSet z.coe_im_pos).pow 24

lemma nz (z : ℍ) : P z ≠ 0 := pow_ne_zero _ (eta_ne_zero z.coe_im_pos)

lemma logarithm (z : ℍ) : logDeriv P z = 2 * π * I * E2 z := by
  unfold P
  rw [logDeriv_fun_pow (differentiableAt_eta_of_mem_upperHalfPlaneSet z.coe_im_pos),
    logDeriv_eta_eq_E2 z]
  push_cast
  ring

lemma jval (z : ℍ) : J z = ↑(S • z) := by rw [modular_S_smul]; simp [J]

lemma compareLogs (z : ℍ) : logDeriv (P ∘ J) z = logDeriv R z := by
  have hj : HasDerivAt J ((z : ℂ)^2)⁻¹ (z : ℂ) := by
    simpa only [neg_div, one_div, neg_neg, id_eq] using! ((hasDerivAt_id' (z : ℂ)).inv z.ne_zero).neg
  have hp : DifferentiableAt ℂ P (J z) := by rw [jval]; exact hol _
  rw [logDeriv_comp hp hj.differentiableAt, hj.deriv, jval, logarithm,
    (EisensteinTwo.transformation z).2.2]
  unfold R
  rw [logDeriv_fun_mul (f := fun u : ℂ => u^12) (g := P) (z : ℂ) (pow_ne_zero _ z.ne_zero) (nz z) (by fun_prop) (hol z),
    logDeriv_pow, logarithm]
  have hz := z.ne_zero
  push_cast
  field_simp
  ring

/-- nt.modforms.delta.proof. Equal logarithmic derivatives and evaluation at i. -/
theorem inversion (z : ℍ) : Δ (S • z) = (z : ℂ)^12 * Δ z := by
  have h : ∃ c : ℂ, c ≠ 0 ∧ upperHalfPlaneSet.EqOn (P ∘ J) (c • R) := by
    rw [← logDeriv_eqOn_iff]
    · exact fun w hw => compareLogs ⟨w,hw⟩
    · intro w hw
      have hp : DifferentiableAt ℂ P (J w) := by
        rw [jval ⟨w,hw⟩]
        exact hol _
      exact (hp.comp w (show DifferentiableAt ℂ J w by
        unfold J; fun_prop (disch := exact ne_zero ⟨w,hw⟩))).differentiableWithinAt
    · exact fun w hw => ((show DifferentiableAt ℂ (fun u : ℂ => u^12) w by
        fun_prop).mul (hol ⟨w,hw⟩)).differentiableWithinAt
    · exact isOpen_upperHalfPlaneSet
    · exact Convex.isPreconnected (convex_halfSpace_im_gt 0)
    · exact fun w hw => mul_ne_zero (pow_ne_zero _ (ne_zero ⟨w,hw⟩)) (nz ⟨w,hw⟩)
    · intro w hw
      rw [comp_apply, jval ⟨w,hw⟩]
      exact nz _
  obtain ⟨c, -, hc⟩ := h
  have hi := hc (show I ∈ upperHalfPlaneSet by simp)
  have he : J I = I := by simp [J]
  simp only [comp_apply, he, Pi.smul_apply, smul_eq_mul, R,
    show Complex.I^12 = 1 by rw [show 12 = 4*3 by decide, pow_mul,I_pow_four,one_pow], one_mul] at hi
  have hc1 : c = 1 := mul_right_cancel₀ (nz ⟨I, by simp⟩) (by simpa using hi.symm)
  have hv := hc z.coe_im_pos
  rw [comp_apply, jval, hc1, one_smul] at hv
  exact hv

lemma translation : (Δ ∣[(12 : ℤ)] T) = Δ := by
  ext z
  rw [SL_slash_apply, denom, modular_T_smul]
  simp [discriminant_eq_q_prod, eta_q, Periodic.qParam, ← exp_periodic (2 * π * I * z)]
  ring_nf

lemma slashS : (Δ ∣[(12 : ℤ)] S) = Δ := by
  ext z
  rw [SL_slash_apply, inversion, denom_S]
  have hz := z.ne_zero
  norm_num
  field_simp

/-- nt.modforms.delta.proof. Nonvanishing and cuspidality of the product. -/
theorem cusp : (∀ z, Δ z ≠ 0) ∧ ∃ f : CuspForm 𝒮ℒ 12, ⇑f = Δ := by
  refine ⟨nz, ⟨{ toFun := Δ, slash_action_eq' := ?_, holo' := ?_, zero_at_cusps' := ?_ }, rfl⟩⟩
  · rintro _ ⟨A,rfl⟩
    exact slash_action_generators_SL2Z slashS translation A
  · rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := P) (fun w hw => (hol ⟨w,hw⟩).differentiableWithinAt) ?_
    intro w hw
    rw [comp_apply, ofComplex_apply_of_im_pos hw]
    rfl
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z slashS translation]
    exact discriminant_isZeroAtImInfty

open Polynomial
local notation "B" => Metric.ball (0 : ℂ) 1

def part (s : Finset ℕ) : ℤ[X] := X * (∏ i ∈ s, (1 - X^(i+1)))^24

def prodFun (w : ℂ) := ∏' i : ℕ, (1 - w^(i+1))

lemma fixed (f : ℂ → ℂ) :
    TendstoLocallyUniformlyOn (fun _ : Finset ℕ => f) f atTop B := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun _ _ _ => by simpa

lemma limitPow (m : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s : Finset ℕ => fun w : ℂ => (∏ i ∈ s, (1 - w^(i+1)))^m)
      (fun w => prodFun w ^ m) atTop B := by
  induction m with
  | zero => simpa using fixed (fun _ => 1)
  | succ m ih =>
    simp_rw [pow_succ]
    have hc : ContinuousOn prodFun B := differentiableOn_tprod_one_sub_pow.continuousOn
    exact ih.mul₀ multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
      (hc.pow m) hc

lemma limitPart :
    TendstoLocallyUniformlyOn (fun s => fun w : ℂ => aeval w (part s))
      (cuspFunction 1 Δ) atTop B := by
  have hc : ContinuousOn prodFun B := differentiableOn_tprod_one_sub_pow.continuousOn
  have h := (fixed (fun w => w)).mul₀ (limitPow 24) continuousOn_id (hc.pow 24)
  simp only [part, map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
  apply h.congr_right
  intro w hw
  rw [discriminant_cuspFunction_eqOn hw]
  exact congrArg (w * ·) ((multipliable_one_sub_pow (by simpa using hw)).tprod_pow 24).symm

lemma derivatives (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s => fun w : ℂ => aeval w (derivative^[n] (part s)))
      (iteratedDeriv n (cuspFunction 1 Δ)) atTop B := by
  induction n with
  | zero => simpa using limitPart
  | succ n ih =>
    have h := ih.deriv (Eventually.of_forall fun s =>
      (Polynomial.differentiable_aeval _).differentiableOn) Metric.isOpen_ball
    rw [iteratedDeriv_succ]
    have hder (p : ℤ[X]) : deriv (fun w : ℂ => aeval w p) = fun w => aeval w (derivative p) :=
      funext fun _ => Polynomial.deriv_aeval _
    simpa only [iterate_succ_apply', comp_def, hder] using h

lemma stable (n : ℕ) (s : Finset ℕ) (hs : Finset.range n ⊆ s) :
    (part s).coeff n = (part (Finset.range n)).coeff n := by
  have aux (p : ℤ[X]) (i : ℕ) (hi : n ≤ i) (m : ℕ) :
      (p * (1-X^(i+1))^m).coeff n = p.coeff n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
        ite_eq_right (by omega), sub_zero, ih]
  have tail (t : Finset ℕ) (ht : ∀ i ∈ t, n ≤ i) :
      (part (Finset.range n) * (∏ i ∈ t, (1-X^(i+1)))^24).coeff n =
        (part (Finset.range n)).coeff n := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, mul_comm (1 - _), mul_pow, ← mul_assoc,
        aux _ i (ht i (by simp))]
      exact ih fun j hj => ht j (by simp [hj])
  unfold part
  rw [← Finset.prod_sdiff hs, mul_comm (∏ i ∈ s \ Finset.range n, _), mul_pow, ← mul_assoc]
  exact tail _ (fun i hi => Nat.le_of_not_gt fun h =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr h))

/-- nt.modforms.delta.proof. Every Fourier coefficient equals a stabilized
coefficient of a finite product over the integers. -/
theorem integral (n : ℕ) :
    (qExpansion 1 Δ).coeff n = ((part (Finset.range n)).coeff n : ℂ) := by
  have h := (derivatives n).tendsto_at (Metric.mem_ball_self (x := (0 : ℂ)) one_pos)
  rw [qExpansion_coeff]
  refine tendsto_nhds_unique (h.const_mul _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (Finset.range n)] with s hs
  rw [← coeff_zero_eq_aeval_zero', coeff_iterate_derivative, zero_add, stable n s hs,
      Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

private lemma firstThree (p : ℤ[X]) (h : p.coeff 0 = 1) (u : p.coeff 1 = -1)
    (v : p.coeff 2 = -1) (m : ℕ) :
    (p^m).coeff 0 = 1 ∧ (p^m).coeff 1 = -(m : ℤ) ∧
    2 * (p^m).coeff 2 = (m : ℤ)^2 - 3*m := by
  induction m with
  | zero => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ]
    norm_num [coeff_mul, Finset.Nat.antidiagonal_succ, ih.1, ih.2.1, h, u, v]
    nlinarith [ih.2.2]

/-- nt.modforms.delta.proof. The initial three coefficients. -/
theorem initial : (qExpansion 1 Δ).coeff 1 = 1 ∧ (qExpansion 1 Δ).coeff 2 = -24 ∧
    (qExpansion 1 Δ).coeff 3 = 252 := by
  have H := firstThree (∏ i ∈ Finset.range 3, (1 - (X : ℤ[X])^(i+1)))
    (by simp [Finset.prod_range_succ, coeff_mul, Polynomial.coeff_one, coeff_X])
    (by simp [Finset.prod_range_succ, coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_one, coeff_X])
    (by simp [Finset.prod_range_succ, coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_one, coeff_X]) 24
  rw [integral, integral, integral, ← stable 1 (Finset.range 3) (by decide),
    ← stable 2 (Finset.range 3) (by decide)]
  unfold part
  rw [coeff_X_mul, coeff_X_mul, coeff_X_mul, H.1, H.2.1]
  norm_num
  have h := H.2.2
  norm_num at h
  exact_mod_cast (show _ = (252 : ℤ) by omega)

end Arche.Lessons.ModularForms.Delta






