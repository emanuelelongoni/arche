import Arche.Lessons.CertFour.AbDual.ExtensionOneElement

namespace Arche.Lessons.CertFour.AbDual.DoubleDualSeparate
open Shared

/-- Source: `grp.abelian.double-dual.proof-separate-and-count`. -/
theorem doubleDual (G : Type*) [CommGroup G] [Finite G] : DoubleDualStatement G := by
  obtain ⟨-, -, hcard, hsep, -⟩ := ExtensionOneElement.characterExtension G
  -- characters separate points, so `ev` is injective
  have inj : Function.Injective (ev : G →* Dual (Dual G)) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    obtain ⟨χ, hχ⟩ := hsep g hne
    exact hχ (DFunLike.congr_fun hg χ)
  have : Finite (Dual G) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  -- the count, for `G` and then for its dual
  have hcard' : Nat.card (Dual (Dual G)) = Nat.card G := by
    rw [(ExtensionOneElement.characterExtension (Dual G)).2.2.1, hcard]
  have : Finite (Dual (Dual G)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard']; exact Nat.card_pos.ne')
  have bij := (Nat.bijective_iff_injective_and_card (ev : G →* Dual (Dual G))).2 ⟨inj, hcard'.symm⟩
  exact ⟨MulEquiv.ofBijective ev bij, fun _ _ => rfl⟩

end Arche.Lessons.CertFour.AbDual.DoubleDualSeparate
