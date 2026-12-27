import Mathlib

open Filter Topology Set

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Mild

-- For A u'' + B u' + C u = 0, multiplication by x²/A must produce
-- x² u'' + x b u' + c u = 0. Allow complex analytic coefficients, and
-- require agreement only on the positive real ray as in Frobenius' theorem.
def Regular (A B C : ℂ → ℂ) : Prop :=
  ∃ b c : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ AnalyticAt ℂ c 0 ∧
    ∀ᶠ x : ℝ in 𝓝[>] 0, A x ≠ 0 ∧
      (x : ℂ) * b x = (x : ℂ)^2 / A x * B x ∧ c x = (x : ℂ)^2 / A x * C x

lemma no_extension (g : ℂ → ℂ) (hg : ContinuousAt g 0)
    (pole : ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) * g x = 1) : False := by
  have h : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Ioi 0) (x := (0 : ℝ))).tendsto
  have lim := h.mul (hg.tendsto.comp h)
  have eq : (0 : ℂ) * g 0 = 1 := tendsto_nhds_unique (lim.congr' pole) tendsto_const_nhds
  simp at eq

theorem certificate :
    Regular (fun z => z^2) (fun z => z) (fun z => z^2 - 9) ∧
    ¬ Regular (fun z => z^3) (fun _ => 0) (fun _ => 1) ∧
    Regular (fun z => z) (fun z => 1-z) (fun _ => 3) ∧
    ¬ Regular (fun z => z^2) (fun _ => 1) (fun _ => 1) := by
  have nz : ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact_mod_cast (show 0 < x from hx).ne'
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨fun _ => 1, fun z => z^2 - 9, analyticAt_const,
      (analyticAt_id.pow 2).sub analyticAt_const, ?_⟩
    filter_upwards [nz] with x hx
    exact ⟨pow_ne_zero _ hx,by field_simp,by field_simp⟩
  · rintro ⟨b,c,_,hc,h⟩
    apply no_extension c hc.continuousAt
    filter_upwards [nz,h] with x hx e
    rw [e.2.2]
    field_simp
  · refine ⟨fun z => 1-z, fun z => 3*z, analyticAt_const.sub analyticAt_id,
      analyticAt_const.mul analyticAt_id, ?_⟩
    filter_upwards [nz] with x hx
    exact ⟨hx, by field_simp, by field_simp⟩
  · rintro ⟨b,c,hb,_,h⟩
    apply no_extension b hb.continuousAt
    filter_upwards [nz,h] with x hx e
    rw [e.2.1]
    field_simp

end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Mild
