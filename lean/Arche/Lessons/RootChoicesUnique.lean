import Arche.Lessons.RootChoices

namespace Arche.RootChoices
open Polynomial IntermediateField
variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    {a : E} {b : L}

/-- fld.choices.unique.proof, unique. Substitution follows from the map laws. -/
lemma competitor (f : K⟮a⟯ →ₐ[K] L) (hf : f (AdjoinSimple.gen K a) = b) (p : K[X]) :
    f (aeval (AdjoinSimple.gen K a) p) = aeval b p := by
  rw [← aeval_algHom_apply, hf]

/-- fld.choices.unique.proof, constants, map and generator from extendOnce,
then unique by agreement on polynomial representatives. -/
theorem extendUniquely (h : IsIntegral K a) (hb : aeval b (minpoly K a) = 0) :
    ∃ f : K⟮a⟯ →ₐ[K] L, f (AdjoinSimple.gen K a) = b ∧ Function.Injective f ∧
      (∀ p : K[X], f (aeval (AdjoinSimple.gen K a) p) = aeval b p) ∧
      ∀ g : K⟮a⟯ →ₐ[K] L, g (AdjoinSimple.gen K a) = b → g = f := by
  obtain ⟨f, gen, inj, rule⟩ := (extendOnce h hb).exists
  refine ⟨f, gen, inj, rule, ?_⟩
  intro g hg
  have substitution := competitor g hg
  apply AlgHom.ext
  intro x
  obtain ⟨p, rfl⟩ := (adjoin.powerBasis h).exists_eq_aeval' x
  rw [adjoin.powerBasis_gen]
  exact (substitution p).trans (rule p).symm

end Arche.RootChoices
