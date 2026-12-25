import Arche.Developments.InsteadOfExponents.Claim3
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.free.monoid.instead-of-exponents`, stated in the section "Maps out".
`AddMonoid.End A` is the ring of additive maps from `A` to itself, with composition as product, and
`(AddMonoid.End A)ˣ` is the group of the invertible ones.
-/

open MonoidAlgebra

/-- The claim `m4`. -/
theorem certificate (A G : Type*) [AddCommGroup A] [Group G] :
    (∀ ν : G →* (AddMonoid.End A)ˣ, ∃! Φ : MonoidAlgebra ℤ G →+* AddMonoid.End A,
      ∀ g, Φ (single g 1) = ν g) ∧
    (∀ Φ : MonoidAlgebra ℤ G →+* AddMonoid.End A, ∃! ν : G →* (AddMonoid.End A)ˣ,
      ∀ g, Φ (single g 1) = ν g) ∧
    -- the sum does what the maps do, with these multiples, and adds the results
    ∀ (ν : G →* (AddMonoid.End A)ˣ) (Φ : MonoidAlgebra ℤ G →+* AddMonoid.End A),
      (∀ g, Φ (single g 1) = ν g) → ∀ (u : MonoidAlgebra ℤ G) (a : A),
        Φ u a = u.coeff.sum fun g n => n • (ν g : AddMonoid.End A) a := by
  have hz : ∀ (Φ : MonoidAlgebra ℤ G →+* AddMonoid.End A) (r : ℤ),
      Φ (single 1 r) = Int.castRingHom (AddMonoid.End A) r := fun Φ r =>
    RingHom.congr_fun (RingHom.ext_int (Φ.comp singleOneRingHom) (Int.castRingHom _)) r
  obtain ⟨-, hi, hs⟩ := Claim3.maps_out (M := G) (Int.castRingHom (AddMonoid.End A))
  refine ⟨fun ν => ?_, fun Φ => ?_, fun ν Φ h u a => ?_⟩
  · obtain ⟨Φ, -, hΦ⟩ := hs (a := fun g => (ν g : AddMonoid.End A))
      ⟨⟨fun m n => by simp, by simp⟩, fun r m => Int.cast_comm r _⟩
    exact ⟨Φ, congrFun hΦ, fun Ψ hΨ => hi (hz Ψ) (hz Φ) ((funext hΨ).trans hΦ.symm)⟩
  · refine ⟨((Φ : MonoidAlgebra ℤ G →* AddMonoid.End A).comp (of ℤ G)).toHomUnits, fun g => rfl,
      fun ν hν => MonoidHom.ext fun g => Units.ext (hν g).symm⟩
  · induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, coeff_add, Finsupp.sum_add_index' (by simp) fun g m n => add_smul m n _, ← hu, ← hv]
      rfl
    | single g n =>
      have e : (single g n : MonoidAlgebra ℤ G) = n • single g 1 := by simp
      rw [e, map_zsmul, h, ← e, coeff_single, Finsupp.sum_single_index (by exact zero_smul ℤ _)]
      rfl

end Arche.Developments.InsteadOfExponents.Claim4
