import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Derivatives
import Arche.Lessons.Manifolds.RegularValue

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Smooth
open Shared Arche.Lessons.Manifolds.Submanifolds Arche.Lessons.Manifolds.RegularValue
open scoped Manifold ContDiff
noncomputable section

local notation "T" => ModelWithCorners.prod (𝓡 1) (𝓡 1)

private def F (a c d : ℝ) (z : Circle × Circle) : ℝ :=
  ‖(a : ℂ) * z.1.val - (d + (c : ℂ) * z.2.val)‖ ^ 2

private lemma incl : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => z.val) := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere (E := ℂ) (n := 1)

private lemma inc2 :
    ContMDiff T 𝓘(ℝ, ℂ × ℂ) ∞ (fun z : Circle × Circle => (z.1.val, z.2.val)) := by
  rw [contMDiff_prod_module_iff]
  exact ⟨incl.comp contMDiff_fst, incl.comp contMDiff_snd⟩

private lemma plane (a c d : ℝ) :
    ContDiff ℝ ∞ (fun z : ℂ × ℂ => ‖(a : ℂ) * z.1 - (d + (c : ℂ) * z.2)‖ ^ 2) := by
  have hf : ContDiff ℝ ∞ (fun z : ℂ × ℂ => (a : ℂ) * z.1 - (d + (c : ℂ) * z.2)) := by
    fun_prop
  exact (contDiff_norm_sq ℝ).comp hf

private lemma pull {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff T 𝓘(ℝ) ∞ (fun z : Circle × Circle => g (z.1.val, z.2.val)) :=
  hg.contMDiff.comp inc2

private lemma smooth (a c d : ℝ) : ContMDiff T 𝓘(ℝ) ∞ (F a c d) := by
  unfold F
  exact pull (plane a c d)

/-- A nonzero derivative along one of the coordinate curves suffices for regularity. -/
private lemma onto {f : Circle × Circle → ℝ} (hf : ContMDiff T 𝓘(ℝ) ∞ f)
    {γ : ℝ → Circle × Circle} (hγ : ContMDiff 𝓘(ℝ) T ∞ γ)
    {t : ℝ} (hd : deriv (f ∘ γ) t ≠ 0) :
    Function.Surjective (mfderiv T 𝓘(ℝ) f (γ t)) := by
  have he := mfderiv_comp_apply t ((hf (γ t)).mdifferentiableAt (by simp))
    ((hγ t).mdifferentiableAt (by simp)) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at he
  refine (LinearMap.surjective_iff_ne_zero
    (f := (mfderiv T 𝓘(ℝ) f (γ t)).toLinearMap)).mpr ?_
  intro hz
  exact hd (he.trans (DFunLike.congr_fun hz _))

variable {a b c d : ℝ}

private lemma regular (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ns : ¬ Signed a b c d) : IsRegularValue T 𝓘(ℝ) (F a c d) (b^2) := by
  rintro ⟨z,w⟩ h
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  obtain ⟨u,rfl⟩ := Circle.exp_surjective w
  have he (x y : ℝ) : F a c d (Circle.exp x, Circle.exp y) = G a c d x y := G_exp ..
  rw [he] at h
  rcases Derivatives.regular ha hb hc hd ns h with ht | hu
  · apply onto (smooth a c d)
      (γ := fun x => (Circle.exp x, Circle.exp u)) (t := t)
      (contMDiff_circleExp.prodMk contMDiff_const)
    simpa only [Function.comp_def, he] using ht
  · apply onto (smooth a c d)
      (γ := fun y => (Circle.exp t, Circle.exp y)) (t := u)
      (contMDiff_const.prodMk contMDiff_circleExp)
    simpa only [Function.comp_def, he] using hu

/-- The regular fiber is compact and locally a coordinate line, including vacuously
when the mechanism admits no position. -/
theorem m2 (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ns : ¬ Signed a b c d) :
    IsCompact (Positions a b c d) ∧ IsSubmanifold T 1 1 (Positions a b c d) := by
  have hs : Positions a b c d = F a c d ⁻¹' {b^2} := by
    ext z
    exact (sq_eq_sq₀ (norm_nonneg _) hb.le).symm
  rw [hs]
  refine ⟨(isClosed_singleton.preimage (smooth a c d).continuous).isCompact, ?_⟩
  simpa [Module.finrank_prod, finrank_euclideanSpace_fin] using
    submanifold (smooth a c d) (regular ha hb hc hd ns)

end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Smooth
