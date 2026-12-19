import Arche
open Arche.RootChoices
open Polynomial IntermediateField
variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    {a : E} {b : L}
example (h : IsIntegral K a) (hb : aeval b (minpoly K a) = 0) :
    ∃ f : K⟮a⟯ →ₐ[K] L, f (AdjoinSimple.gen K a) = b ∧ Function.Injective f ∧
      (∀ p : K[X], f (aeval (AdjoinSimple.gen K a) p) = aeval b p) ∧
      ∀ g : K⟮a⟯ →ₐ[K] L, g (AdjoinSimple.gen K a) = b → g = f := extendUniquely h hb
#print axioms Arche.RootChoices.extendUniquely
