import Arche.Developments.ProductFormulaAmbiguity.Shared
import Mathlib.GroupTheory.GroupAction.Defs

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Claim6

open Pointwise Shared

/-!
Certificate for the claim `m6` of `dev.grp.cosets.product-formula.ambiguity`, stated in the section
"Something in the middle".

`MulAut.conj g • K` is the conjugate subgroup `gKg⁻¹`, and `HgK` is written out as the set of all
`hgk`. The proof is that of the reading, in `Shared`: sort the letters, carry `x` past `g`
(`same_product_iff`), match the ways of writing an element with the elements `x`
(`ways_equiv`), and sort the pairs by their product (`card_mul`).
-/

/-- The claim `m6`. The first line says that `MulAut.conj g • K` is `gKg⁻¹`. -/
theorem certificate (G : Type*) [Group G] (H K : Subgroup G) (g : G) :
    (∀ x : G, x ∈ MulAut.conj g • K ↔ ∃ y ∈ K, x = g * y * g⁻¹) ∧
    -- when two products agree
    (∀ h ∈ H, ∀ h' ∈ H, ∀ k ∈ K, ∀ k' ∈ K,
      (h * g * k = h' * g * k' ↔
        ∃ x ∈ H ⊓ MulAut.conj g • K, h' = h * x ∧ k' = g⁻¹ * x⁻¹ * g * k)) ∧
    -- each element of `HgK` is written in as many ways as `H ∩ gKg⁻¹` has elements
    (∀ y ∈ {y : G | ∃ h ∈ H, ∃ k ∈ K, y = h * g * k},
      Nonempty ({p : H × K // (p.1 : G) * g * (p.2 : G) = y} ≃ ↥(H ⊓ MulAut.conj g • K))) ∧
    -- the size of `HgK`
    (Finite H → Finite K →
      {y : G | ∃ h ∈ H, ∃ k ∈ K, y = h * g * k}.Finite ∧
      Nat.card {y : G | ∃ h ∈ H, ∃ k ∈ K, y = h * g * k} * Nat.card ↥(H ⊓ MulAut.conj g • K) =
        Nat.card H * Nat.card K) ∧
    -- `HgK` is the orbit of `g` under the action `(h, k) · g = hgk⁻¹`
    ∃ A : MulAction (H × K) G, (∀ (h : H) (k : K) (a : G), A.smul (h, k) a = h * a * (k : G)⁻¹) ∧
      @MulAction.orbit (H × K) G A.toSMul g = {y : G | ∃ h ∈ H, ∃ k ∈ K, y = h * g * k} := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun h hh h' hh' k hk k' hk' => same_product_iff hh hh' hk hk',
    fun y hy => ways_equiv hy, fun _ _ => ⟨?_, card_mul H K g⟩, twoSided H K, fun _ _ _ => rfl, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · refine (Set.finite_range fun p : H × K => (p.1 : G) * g * p.2).subset ?_
    rintro _ ⟨h, hh, k, hk, rfl⟩
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  · -- as `k` runs through `K`, so does `k⁻¹`
    ext y
    constructor
    · rintro ⟨⟨h, k⟩, rfl⟩
      exact ⟨h, h.2, (k : G)⁻¹, K.inv_mem k.2, rfl⟩
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨(⟨h, hh⟩, ⟨k⁻¹, K.inv_mem hk⟩), show h * g * (k⁻¹)⁻¹ = h * g * k by rw [inv_inv]⟩

end Arche.Developments.ProductFormulaAmbiguity.Claim6
