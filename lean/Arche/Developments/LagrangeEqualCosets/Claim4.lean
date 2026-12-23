import Arche.Developments.LagrangeEqualCosets.Shared

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Claim4

open Pointwise Shared

/-!
Certificate for the claim `m4` of `dev.grp.cosets.lagrange.equal-cosets`, stated in the question to
think about in the section "When are two cosets the same?".

The proof is that of the reading. For `s` in `S` the translate `s⁻¹S` and `S` both contain `e`, so
they are equal, which says that `s⁻¹t` lies in `S` for all `s` and `t` in `S`. The other direction is
the criterion for equal cosets.
-/

/-- The claim `m4`. -/
theorem certificate (G : Type*) [Group G] (S : Set G) (he : (1 : G) ∈ S) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔
      ∀ g g' : G, (g • S ∩ g' • S).Nonempty → g • S = g' • S := by
  constructor
  · rintro ⟨H, rfl⟩ a b ⟨x, hxa, hxb⟩
    exact ((coset_eq_iff H a x).2 hxa).trans ((coset_eq_iff H b x).2 hxb).symm
  · intro apart
    have eq (s : G) (hs : s ∈ S) : s⁻¹ • S = S := by
      have common : (s⁻¹ • S ∩ (1 : G) • S).Nonempty :=
        ⟨1, ⟨s, hs, inv_mul_cancel s⟩, ⟨1, he, one_mul 1⟩⟩
      rw [apart _ _ common, one_smul]
    have quotient (s t : G) (hs : s ∈ S) (ht : t ∈ S) : s⁻¹ * t ∈ S := by
      rw [← eq s hs]
      exact ⟨t, ht, rfl⟩
    have inv (s : G) (hs : s ∈ S) : s⁻¹ ∈ S := mul_one s⁻¹ ▸ quotient s 1 hs he
    exact ⟨{
      carrier := S
      one_mem' := he
      mul_mem' := fun {s t} hs ht => inv_inv s ▸ quotient s⁻¹ t (inv s hs) ht
      inv_mem' := fun {s} hs => inv s hs }, rfl⟩

end Arche.Developments.LagrangeEqualCosets.Claim4
