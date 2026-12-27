import Arche.Lessons.Products.ProductHomomorphisms

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Count
open Arche.Lessons.Products.ProductHomomorphisms

/-- Divide the numbers of homomorphisms by the positive factor for K.
Sorting by kernel and induction on quotient size then count injections.
Only the injection from G into H is needed, by equality of orders. -/
theorem cancel {G H K : Type*} [Group G] [Group H] [Group K]
    [Finite G] [Finite H] [Finite K] (e : G × K ≃* H × K) : Nonempty (G ≃* H) := by
  let u : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let v : Shrink.{0} H ≃* H := Shrink.mulEquiv
  have : Finite (Shrink.{0} G) := Finite.of_equiv G u.symm.toEquiv
  have : Finite (Shrink.{0} H) := Finite.of_equiv H v.symm.toEquiv
  have hom (Y : Type) [Group Y] [Finite Y] :
      Nat.card (Y →* Shrink.{0} G) = Nat.card (Y →* Shrink.{0} H) := by
    rw [Nat.card_congr (homsByTargetIso u), Nat.card_congr (homsByTargetIso v)]
    have h := Nat.card_congr (homsByTargetIso (L := Y) e)
    rw [homCountOfTwoFactors, homCountOfTwoFactors] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos_iff.mpr ⟨⟨1⟩, FunLike.finite _⟩) h
  have inj := injectionCountsFromSmallerKernelQuotients (Nat.card (Shrink.{0} G))
    (fun Y _ _ _ => hom Y) (Shrink.{0} G) le_rfl
  have : Finite (Shrink.{0} G →* Shrink.{0} G) := FunLike.finite _
  have pos : 0 < Nat.card (InjectiveHom (Shrink.{0} G) (Shrink.{0} G)) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id _, Function.injective_id⟩⟩,inferInstance⟩
  rw [inj] at pos
  obtain ⟨f,hf⟩ := (Nat.card_pos_iff.mp pos).1.some
  have eq := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_prod] at eq
  have size : Nat.card (Shrink.{0} G) = Nat.card (Shrink.{0} H) := by
    rw [Nat.card_congr u.toEquiv, Nat.card_congr v.toEquiv]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos eq
  let w := (Finite.equivFinOfCardEq size).trans (Finite.equivFin (Shrink.{0} H)).symm
  exact ⟨u.symm.trans ((MulEquiv.ofBijective f ⟨hf,hf.surjective_of_finite w⟩).trans v)⟩

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Count
