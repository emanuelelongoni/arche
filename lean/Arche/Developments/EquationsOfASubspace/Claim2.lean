import Mathlib.LinearAlgebra.Dual.Defs

set_option autoImplicit false

namespace Arche.Developments.EquationsOfASubspace.Claim2

open Module

/-!
Certificate for the claim `m2` of `dev.lin.dual.annihilator.equations-of-a-subspace`, stated in
the section "The equations of a subspace".
-/

/-- The set of the functionals on `V` that vanish at every vector of the set `X`. -/
def vanishing (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (X : Set V) :
    Set (Dual K V) :=
  {f | ∀ x ∈ X, f x = 0}

/-- The claim `m2`: for every subset `X` of a vector space, the functionals that vanish on `X` are
the elements of a subspace of the dual space, and they are the functionals that vanish on the
span of `X`. -/
theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (X : Set V) :
    (∃ S : Submodule K (Dual K V), (S : Set (Dual K V)) = vanishing K X) ∧
      vanishing K X = vanishing K (Submodule.span K X : Set V) := by
  refine ⟨⟨{ carrier := vanishing K X
             zero_mem' := fun x _ => rfl
             add_mem' := fun {f g} hf hg x hx => ?_
             smul_mem' := fun c f hf x hx => ?_ }, rfl⟩, ?_⟩
  · rw [LinearMap.add_apply, hf x hx, hg x hx, add_zero]
  · rw [LinearMap.smul_apply, hf x hx, smul_zero]
  · ext f
    refine ⟨fun hf x hx => ?_, fun hf x hx => hf x (Submodule.subset_span hx)⟩
    have h : Submodule.span K X ≤ LinearMap.ker f := Submodule.span_le.2 fun y hy => hf y hy
    exact h hx

end Arche.Developments.EquationsOfASubspace.Claim2
