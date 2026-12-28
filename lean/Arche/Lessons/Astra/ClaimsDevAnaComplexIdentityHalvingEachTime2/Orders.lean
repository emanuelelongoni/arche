import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Orders

open Complex Filter Topology
noncomputable section

theorem orders_at_zero :
    analyticOrderAt (fun z : ℂ => z - sin z) 0 = 3 ∧
    analyticOrderAt (fun z : ℂ => 1 - cos z) 0 = 2 ∧
    analyticOrderAt (fun z : ℂ => z^2 * (exp z - 1)) 0 = 3 := by
  have hs : analyticOrderAt sin 0 = 1 :=
    analyticAt_sin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero sin_zero (by simp)
  have hc : analyticOrderAt (fun z : ℂ => 1 - cos z) 0 = 2 := by
    have h : AnalyticAt ℂ (fun z : ℂ => 1 - cos z) 0 := analyticAt_const.sub analyticAt_cos
    have de : deriv (fun z : ℂ => 1 - cos z) = sin := by
      funext z
      simp
    have e := h.analyticOrderAt_deriv_add_one
    rw [de,hs] at e
    norm_num at e; exact e.symm
  refine ⟨?_,hc,?_⟩
  · have h : AnalyticAt ℂ (fun z : ℂ => z - sin z) 0 := analyticAt_id.sub analyticAt_sin
    have de : deriv (fun z : ℂ => z - sin z) = fun z => 1 - cos z := by
      funext z
      exact ((hasDerivAt_id' z).sub (hasDerivAt_sin z)).deriv
    have e := h.analyticOrderAt_deriv_add_one
    rw [de,hc] at e
    norm_num at e; exact e.symm
  · have he : AnalyticAt ℂ (fun z : ℂ => exp z - 1) 0 := (differentiable_exp.analyticAt _).sub analyticAt_const
    have hz := he.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp)
      (by rw [((hasDerivAt_exp 0).sub_const 1).deriv]; simp)
    change analyticOrderAt ((id : ℂ → ℂ)^2 * (fun z => exp z - 1)) 0 = 3
    rw [analyticOrderAt_mul (analyticAt_id.pow 2) he,analyticOrderAt_pow analyticAt_id,
      analyticOrderAt_id,hz]
    norm_num

theorem order_arithmetic {f g : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hg : AnalyticAt ℂ g a) (of' : analyticOrderAt f a = 2) (og : analyticOrderAt g a = 3) :
    analyticOrderAt (f*g) a = 5 ∧ analyticOrderAt (f+g) a = 2 ∧
    (g/f) a = 0 ∧ AnalyticAt ℂ (g/f) a ∧ analyticOrderAt (g/f) a = 1 := by
  have lt : analyticOrderAt f a < analyticOrderAt g a := by rw [of',og]; norm_num
  refine ⟨by rw [analyticOrderAt_mul hf hg,of',og]; norm_num,
    (analyticOrderAt_add_eq_left_of_lt lt).trans of',?_⟩
  obtain ⟨u,hu,nu,hfu⟩ := (hf.analyticOrderAt_eq_natCast (n := 2)).mp (by simpa using of')
  obtain ⟨v,hv,nv,hgv⟩ := (hg.analyticOrderAt_eq_natCast (n := 3)).mp (by simpa using og)
  have h : (g/f) =ᶠ[𝓝 a] (fun z => (z-a) * (v/u) z) := by
    filter_upwards [hfu,hgv,hu.continuousAt.eventually_ne nu] with z h1 h2 h3
    simp only [Pi.div_apply,h1,h2,smul_eq_mul]
    by_cases hz : z = a
    · simp [hz]
    · have hne := sub_ne_zero.mpr hz
      field_simp
  have han : AnalyticAt ℂ (g/f) a :=
    ((analyticAt_id.sub analyticAt_const).mul (hv.div hu nu)).congr h.symm
  refine ⟨by rw [h.eq_of_nhds]; simp,han,?_⟩
  rw [← Nat.cast_one (R := ℕ∞)]
  apply han.analyticOrderAt_eq_natCast.mpr
  exact ⟨v/u,hv.div hu nu,div_ne_zero nv nu, by simpa [Filter.EventuallyEq, pow_one, smul_eq_mul] using h⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime2.Orders
