import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Derivatives
import Arche.Lessons.Manifolds.RegularValue

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Smooth
open Shared Arche.Lessons.Manifolds.Submanifolds Arche.Lessons.Manifolds.RegularValue
open scoped Manifold ContDiff
noncomputable section

local notation "T" => (𝓡 1).prod (𝓡 1)

private def F (a c d : ℝ) (z : Circle × Circle) : ℝ :=
  ‖(a : ℂ) * z.1.val - (d + (c : ℂ) * z.2.val)‖ ^ 2

private lemma smooth (a c d : ℝ) : ContMDiff T 𝓘(ℝ) ∞ (F a c d) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => z.val) :=
    contMDiff_coe_sphere
  have hp : ContMDiff T 𝓘(ℝ, ℂ × ℂ) ∞ (fun z : Circle × Circle => (z.1.val, z.2.val)) :=
    (contMDiff_prod_module_iff _).mpr ⟨hc.comp contMDiff_fst, hc.comp contMDiff_snd⟩
  have hf : ContDiff ℝ ∞ (fun z : ℂ × ℂ => (a : ℂ) * z.1 - (d + (c : ℂ) * z.2)) := by
    fun_prop
  exact ((contDiff_norm_sq ℝ).comp hf).contMDiff.comp hp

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
