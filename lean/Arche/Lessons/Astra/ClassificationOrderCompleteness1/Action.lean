import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Count
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Square
import Arche.Lessons.Catalogue.Sylow.OrderTwelve

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Action

open Arche.Lessons.Catalogue.Sylow.OrderTwelve
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Subgroup Arche.Lessons.Catalogue.Sylow.SharedS04

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev V := C 2 × C 2
abbrev A := alternatingGroup (Fin 4)

variable {G : Type*} [Group G]

lemma model : IsKleinFour V := by
  exact ⟨by rw [Nat.card_eq_fintype_card]; decide,
    (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr (fun x hx => orderOf_eq_prime (by revert hx x; decide) hx)⟩

lemma klein [Finite G] (e : G ≃* A) (P : Sylow 2 G) : Nonempty (P ≃* V) := by
  let Q := P.mapSurjective (f := e.toMonoidHom) e.surjective
  have he : P.toSubgroup.map e.toMonoidHom = alternatingGroup.kleinFour (Fin 4) :=
    alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (Nat.card_fin 4) Q
  have := alternatingGroup.kleinFour_isKleinFour (Nat.card_fin 4)
  have := model
  obtain ⟨f⟩ := IsKleinFour.nonempty_mulEquiv
    (G₁ := alternatingGroup.kleinFour (Fin 4)) (G₂ := V)
  exact ⟨((e.subgroupMap P.toSubgroup).trans (MulEquiv.subgroupCongr he)).trans f⟩

theorem certificate (hG : Nat.card G = 12) :
    (Nat.card (Sylow 3 G) = 1 ∧ ∀ P : Sylow 3 G, P.toSubgroup.Normal) ∨
    (Nat.card (Sylow 3 G) = 4 ∧ Nat.card {x : G // orderOf x = 3} = 8 ∧
      Nat.card (Sylow 2 G) = 1 ∧ Nonempty (G ≃* A) ∧
      ∀ P : Sylow 2 G, P.toSubgroup.Normal ∧ Nat.card P = 4 ∧
        (∀ x : G, x ∈ P ↔ orderOf x ≠ 3) ∧ Nonempty (P ≃* V)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rcases Count.count hG with h|⟨hf,he,hu,hp⟩
  · exact Or.inl h
  let num := Finite.equivFinOfCardEq hf
  let π := numbered (G := G) num
  have inj : Function.Injective π :=
    (((byFourSylows G hG).2 (by omega)).2.2.1 num).1
  have size : Nat.card π.range = 12 :=
    (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm.trans hG
  let e : G ≃* A := (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr
    (Square.unique π.range size))
  exact Or.inr ⟨hf,he,hu,⟨e⟩,fun P => ⟨(hp P).1,(hp P).2.1,(hp P).2.2,klein e P⟩⟩

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Action
