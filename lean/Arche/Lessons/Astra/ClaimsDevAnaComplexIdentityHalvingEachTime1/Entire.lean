import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Entire
open Set Filter Topology Complex

lemma identity {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, f t = g t) : f = g := by
  have ht : Tendsto ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := (0:ℝ)) (s := {0}ᶜ)).tendsto_nhdsWithin
      (t := {(0:ℂ)}ᶜ) (fun x hx => by simpa using hx)
  apply (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 0)
  intro hn
  obtain ⟨t,ht⟩ := (ht.eventually hn).exists
  exact ht (h t)

theorem real_line :
    (∀ f g : ℂ → ℂ, Differentiable ℂ f → Differentiable ℂ g →
      (∀ t : ℝ, f t = g t) → f = g) ∧
    ∀ z : ℂ, sin z ^ 2 + cos z ^ 2 = 1 := by
  refine ⟨fun _ _ => identity,?_⟩
  have h := identity (f := fun z => sin z ^ 2 + cos z ^ 2) (g := fun _ => 1)
    (by fun_prop) (by fun_prop) (fun t => by exact_mod_cast Real.sin_sq_add_cos_sq t)
  exact fun z => congrFun h z

theorem avoids {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) {r : ℝ}
    (hr : 0 < r) (h : ∀ z, r ≤ ‖f z - w‖) : ∀ z, f z = f 0 := by
  have hd := (hf.sub_const w).inv (fun z => norm_pos_iff.mp (hr.trans_le (h z)))
  have hb : Bornology.IsBounded (range (fun z => (f z - w)⁻¹)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨r⁻¹,?_⟩
    rintro _ ⟨z,rfl⟩
    rw [norm_inv]
    exact inv_anti₀ hr (h z)
  intro z
  exact sub_left_inj.mp (inv_injective (hd.apply_eq_apply_of_bounded hb z 0))

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Entire

