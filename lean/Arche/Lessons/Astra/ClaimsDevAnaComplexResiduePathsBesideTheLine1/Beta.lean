import Arche.Lessons.GammaFunction.Quartic
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Beta
open Real Set Filter MeasureTheory Topology

theorem cubic : (∫ x in Ioi (0:ℝ), 1/(1+x^3)) = (π/3)/sin (π/3) := by
  simpa using GammaFunction.Quartic.power 3 (by decide)

theorem quartic : (∫ x : ℝ, 1/(1+x^4)) = π / √2 := by
  let f (x : ℝ) := 1/(1+x^4)
  have hr : (∫ x in Ioi (0:ℝ), f x) = π*√2/4 := GammaFunction.Quartic.quartic.2
  have hl : (∫ x in Iic (0:ℝ), f x) = π*√2/4 := by
    simpa [f,show ∀ x : ℝ, (-x)^4 = x^4 by intro x; ring] using (integral_comp_neg_Iic 0 f).trans (by simpa using hr)
  have nz : π*√2/4 ≠ 0 := by positivity
  have left : IntegrableOn f (Iic 0) := Classical.byContradiction fun h => nz (hl.symm.trans (integral_undef h))
  have right : IntegrableOn f (Ioi 0) := Classical.byContradiction fun h => nz (hr.symm.trans (integral_undef h))
  have eq := setIntegral_union (by exact Iic_disjoint_Ioi le_rfl) measurableSet_Ioi left right
  rw [Iic_union_Ioi, setIntegral_univ,hl,hr] at eq
  refine eq.trans ?_
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma eval (m n : ℕ) (hm : 0 < m) (hn : m < n) :
    (∫ x in Ioi (0:ℝ), x^(m-1)/(1+x^n)) = (π/n)/sin (π*m/n) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hm.trans hn
  have a : 0 < (m:ℝ)/n := by positivity
  have b : (m:ℝ)/n < 1 := (div_lt_one p).mpr (by exact_mod_cast hn)
  have r := (GammaFunction.Quartic.betaChange a b).symm.trans (Gamma_mul_Gamma_one_sub _)
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun x : ℝ => x^(m-1)/(1+x^n))
      (by positivity : 0 < 1/(n:ℝ)),
    show (π/n)/sin (π*m/n) = (1/(n:ℝ)) * (π/sin (π*(m/n))) by rw [← mul_div_assoc]; ring,
    ← r, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have sp : 0 < s := hs
  have e : (s^(1/(n:ℝ)))^n = s := by
    rw [← rpow_natCast, ← rpow_mul sp.le]
    simp [p.ne']
  rw [smul_eq_mul,e,← rpow_natCast (s^(1/(n:ℝ))) (m-1),← rpow_mul sp.le,
    Nat.cast_sub hm, Nat.cast_one,
    show (m:ℝ)/n - 1 = (1/n-1) + (1/n)*(m-1) by ring, rpow_add sp]
  ring

theorem fractions :
    (∀ m n : ℕ, 0 < m → m < n →
      (∫ x in Ioi (0:ℝ), x^(m-1)/(1+x^n)) = (π/n)/sin (π*m/n)) ∧
    Tendsto (fun n : ℕ => ∫ x in Ioi (0:ℝ), 1/(1+x^n)) atTop (𝓝 1) := by
  refine ⟨eval,?_⟩
  have lim : Tendsto (fun n : ℕ => sinc (π/n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat π)
  have inv := lim.inv₀ one_ne_zero
  rw [inv_one] at inv
  apply inv.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : 0 < n := by omega
  simp only [GammaFunction.Quartic.power n hn, sinc_of_ne_zero (by positivity : π/(n:ℝ) ≠ 0),
    inv_div]

end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Beta
