import Arche.Developments.ProductFormulaAmbiguity.Shared

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Claim5

open Shared

/-!
Certificate for the claim `m5` of `dev.grp.cosets.product-formula.ambiguity`, stated in the section
"Why it had to be even".

`H × K` is the product group, in which pairs are multiplied coordinate by coordinate. That a rule is
an action is said so: there is an action (`MulAction`, a left action) of `H × K` on `G` that follows
the rule. As in the reading, let one pair act after another and compare the order of the letters
of `K`.
-/

/-- The claim `m5`. -/
theorem certificate (G : Type*) [Group G] (H K : Subgroup G) :
    ((∃ A : MulAction (H × K) G, ∀ (h : H) (k : K) (g : G), A.smul (h, k) g = h * g * k) ↔
      ∀ k ∈ K, ∀ k' ∈ K, k * k' = k' * k) ∧
    ∃ A : MulAction (H × K) G, ∀ (h : H) (k : K) (g : G), A.smul (h, k) g = h * g * (k : G)⁻¹ := by
  refine ⟨⟨?_, fun ab => ?_⟩, twoSided H K, fun _ _ _ => rfl⟩
  · rintro ⟨A, rule⟩ k hk k' hk'
    -- `(e, k')` first and then `(e, k)`, or their product at once
    have law : A.smul ((1, ⟨k, hk⟩) * (1, ⟨k', hk'⟩)) 1 =
        A.smul (1, ⟨k, hk⟩) (A.smul (1, ⟨k', hk'⟩) 1) := A.mul_smul _ _ _
    rw [Prod.mk_mul_mk, rule, rule, rule] at law
    simpa using law
  · exact ⟨{
      smul := fun p g => p.1 * g * p.2
      one_smul := fun g => show ((1 : H) : G) * g * ((1 : K) : G) = g by simp
      mul_smul := fun p q g => by
        show ((p.1 * q.1 : H) : G) * g * ((p.2 * q.2 : K) : G) = p.1 * (q.1 * g * q.2) * p.2
        rw [Subgroup.coe_mul, Subgroup.coe_mul, ab p.2 p.2.2 q.2 q.2.2]
        group }, fun _ _ _ => rfl⟩

end Arche.Developments.ProductFormulaAmbiguity.Claim5
