import Arche.Lessons.ComplexAnalysis.Rouche
open Set Metric
open Arche.Lessons.ComplexAnalysis.Argument Arche.Lessons.ComplexAnalysis.Rouche

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Exact

theorem certificate (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : Real.exp 1 < c) :
    {z : ℂ | ‖z‖ < 1 ∧ Complex.exp z = c * z^n}.ncard = n ∧
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Complex.exp t = c * (t : ℂ)^n := by
  classical
  have hn0 : n ≠ 0 := by omega
  have cp := (Real.exp_pos 1).trans hc
  have cn : (c : ℂ) ≠ 0 := by exact_mod_cast cp.ne'
  constructor
  · let f (z : ℂ) := (c : ℂ)*z^n
    let g (z : ℂ) := -Complex.exp z
    let F (z : ℂ) := f z + g z
    have af : AnalyticOnNhd ℂ f (closedBall 0 1) := by intro z _; unfold f; fun_prop
    have ag : AnalyticOnNhd ℂ g (closedBall 0 1) := by intro z _; unfold g; fun_prop
    have an : AnalyticOnNhd ℂ F (closedBall 0 1) := fun z hz => (af z hz).add (ag z hz)
    have b (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖g z‖ < ‖f z‖ := by
      have ez : ‖z‖ = 1 := by simpa using hz
      simp only [g,f,norm_neg,Complex.norm_exp,norm_mul,norm_pow,ez,one_pow,mul_one,
        Complex.norm_real, Real.norm_eq_abs,abs_of_pos cp]
      exact (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans_eq ez)).trans_lt hc
    have bn (z) (hz : z ∈ sphere (0 : ℂ) 1) : F z ≠ 0 := by
      simpa [F] using boundary (b z hz) 1
    have fin := finiteZeros zero_le_one an bn
    have total : count F (closedBall 0 1) = n := by
      change count (fun z => f z + g z) _ = _
      rw [← rouche zero_le_one af ag b, sumDisc zero_lt_one _ (by simp [f,cn,hn0])]
      change analyticOrderNatAt (fun z : ℂ => (c : ℂ)*((id : ℂ → ℂ)^n) z) 0 = n
      rw [analyticOrderNatAt_fun_const_mul (analyticAt_id.pow _) cn]
      simp [analyticOrderNatAt, analyticOrderAt_pow analyticAt_id]
    have simple (z : ℂ) (hz : z ∈ zeros F (closedBall 0 1)) :
        analyticOrderNatAt F z = 1 := by
      have nz : ‖z‖ < 1 := lt_of_le_of_ne (by simpa using mem_closedBall.mp hz.1)
        (fun e => bn z (by simpa using e) hz.2)
      have he : (c : ℂ)*z^n = Complex.exp z := sub_eq_zero.mp hz.2
      have nd : deriv F z ≠ 0 := by
        intro de
        have d := (((hasDerivAt_id' z).pow n).const_mul (c : ℂ)).sub (Complex.hasDerivAt_exp z)
        have eq := d.deriv.symm.trans de
        have pw : z^(n-1)*z = z^n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have zl : z = n := by
          apply mul_right_cancel₀ (Complex.exp_ne_zero z)
          linear_combination -z * eq + (n:ℂ)*he + (c:ℂ)*n*pw
        rw [zl, Complex.norm_natCast] at nz
        exact nz.not_ge (by exact_mod_cast hn)
      simp [analyticOrderNatAt, (an z hz.1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz.2 nd]
    have e : {z : ℂ | ‖z‖ < 1 ∧ Complex.exp z = c * z^n} = zeros F (closedBall 0 1) := by
      ext z
      constructor
      · rintro ⟨hz,he⟩
        exact ⟨by simpa using hz.le, sub_eq_zero.mpr he.symm⟩
      · intro hz
        exact ⟨lt_of_le_of_ne (by simpa using mem_closedBall.mp hz.1)
          (fun e => bn z (by simpa using e) hz.2), (sub_eq_zero.mp hz.2).symm⟩
    rw [e, Set.ncard_eq_toFinset_card _ fin, ← total, count, dite_eq_left fin]
    rw [Finset.sum_congr rfl (fun z hz => simple z (fin.mem_toFinset.mp hz))]
    simp
  · obtain ⟨t, ht, he⟩ := intermediate_value_Ioo zero_le_one
      (f := fun t : ℝ => c*t^n - Real.exp t) (by fun_prop)
      (show (0 : ℝ) ∈ Ioo (c*0^n - Real.exp 0) (c*1^n - Real.exp 1) by simp [hn0,hc])
    refine ⟨t, ht.1,ht.2,?_⟩
    rw [← Complex.ofReal_exp, ← sub_eq_zero.mp he, Complex.ofReal_mul, Complex.ofReal_pow]

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Exact
