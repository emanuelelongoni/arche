import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Root
open Polynomial Filter Topology
noncomputable section

def P : ℝ[X] := ∏ i ∈ Finset.range 20, (X - C ((i:ℝ) + 1))

lemma coeff : P.coeff 19 = -210 := by
  have hd : P.natDegree = 20 := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C]
    simp
  have he := nextCoeff_of_natDegree_pos (p := P) (by omega)
  rw [hd] at he
  rw [← show P.nextCoeff = P.coeff 19 from he]
  unfold P
  rw [Monic.nextCoeff_prod _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [nextCoeff_X_sub_C]
  norm_num [Finset.sum_range_succ]

lemma atRoot : P.eval 16 = 0 ∧ P.derivative.eval 16 = Nat.factorial 15 * (Nat.factorial 4 : ℝ) := by
  unfold P
  rw [← Finset.prod_erase_mul _ _ (show 15 ∈ Finset.range 20 by decide)]
  simp only [derivative_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    derivative_sub, derivative_X, derivative_C, eval_one, eval_zero]
  norm_num
  rw [eval_prod, show (Finset.range 20).erase 15 =
    {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19} by decide]
  norm_num [Finset.prod_insert, Nat.factorial]

def errorAt (t : ℝ) := -P.eval t / t^19

theorem certificate :
    P.coeff 19 = -210 ∧
    ∃ z : ℝ → ℝ, z 0 = 16 ∧
      (∀ᶠ e in 𝓝 0, DifferentiableAt ℝ z e ∧ P.eval (z e) + e * (z e)^19 = 0) ∧
      deriv z 0 = -(16^19 / (Nat.factorial 15 * (Nat.factorial 4 : ℝ))) ∧
      |deriv z 0| = 16^19 / (Nat.factorial 15 * (Nat.factorial 4 : ℝ)) ∧
      2.40*10^9 < |deriv z 0| ∧ |deriv z 0| < 2.41*10^9 := by
  have h0 : errorAt 16 = 0 := by simp [errorAt, atRoot.1]
  have hc : ContDiffAt ℝ 1 errorAt 16 := by
    unfold errorAt
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    fun_prop (disch := norm_num)
  let d : ℝ := -(Nat.factorial 15 * (Nat.factorial 4 : ℝ)) / 16^19
  have dn : d ≠ 0 := by norm_num [d,Nat.factorial]
  have hd : HasStrictDerivAt errorAt d 16 := by
    apply hc.hasStrictDerivAt _ one_ne_zero
    convert (P.hasDerivAt 16).neg.div ((hasDerivAt_id' (16:ℝ)).pow 19) (by norm_num) using 1
    · rfl
    norm_num [atRoot.1,atRoot.2,d,Nat.factorial]
  let z := hd.localInverse errorAt d 16 dn
  have hz : z 0 = 16 := by
    rw [← h0]
    exact (hd.eventually_left_inverse dn).self_of_nhds
  have dz : HasStrictDerivAt z d⁻¹ 0 := h0 ▸ hd.to_localInverse dn
  have cz : ContDiffAt ℝ 1 z 0 := by
    rw [← h0]
    exact hc.to_localInverse (hd.hasStrictFDerivAt_equiv dn).hasFDerivAt one_ne_zero
  refine ⟨coeff, z, hz, ?_, ?_⟩
  · have hr : ∀ᶠ e in 𝓝 (0:ℝ), errorAt (z e) = e := h0 ▸ hd.eventually_right_inverse dn
    filter_upwards [hr, cz.eventually (by simp), dz.hasDerivAt.continuousAt.eventually_ne
      (show z 0 ≠ 0 by rw [hz]; norm_num)] with e he ce ne
    refine ⟨ce.differentiableAt one_ne_zero, ?_⟩
    have h := (div_eq_iff (pow_ne_zero 19 ne)).mp he
    linarith
  · rw [dz.hasDerivAt.deriv]
    norm_num [d,Nat.factorial]

end
end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Root
