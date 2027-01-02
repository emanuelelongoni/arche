import Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup
import Arche.Lessons.GroupProofs.ProductsDirect1.ElementaryLinear

namespace Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Automorphisms

open Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfTheFourGroup
open Arche.Lessons.GroupProofs.ProductsDirect1.ElementaryLinear
open scoped IsKleinFour

variable (V : Type*) [Group V] [IsKleinFour V]

def Claim : Prop :=
  (∀ f : MulAut V, f 1 = 1) ∧ RestrictionClaim V ∧
  Nat.card (Equiv.Perm (N V)) = 6 ∧
  Nonempty (MulAut V ≃* Equiv.Perm (Fin 3)) ∧
  Nonempty (MulAut V ≃* GL (Fin 2) (ZMod 2)) ∧
  Nat.card (MulAut V) = 6 ∧ Nat.card (GL (Fin 2) (ZMod 2)) = 6

private theorem conclude (h : RestrictionClaim V) : Claim V := by
  obtain ⟨r, -⟩ := h.2.1
  let s := r.trans (Finite.equivFinOfCardEq h.1).permCongrHom
  obtain ⟨i⟩ : Nonempty (V ≃* Multiplicative W) := IsKleinFour.nonempty_mulEquiv
  let j : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] W := LinearEquiv.finTwoArrow _ _
  let e := i.trans j.symm.toAddEquiv.toMultiplicative
  let m : MulAut V ≃* GL (Fin 2) (ZMod 2) :=
    ((MulAut.congr e).trans (MulAutMultiplicative _)).trans autEquivGL
  have c : Nat.card (Equiv.Perm (N V)) = 6 := by rw [Nat.card_perm, h.1]; rfl
  have a := (Nat.card_congr r.toEquiv).trans c
  exact ⟨fun f => map_one f, h, c, ⟨s⟩, ⟨m⟩, a, (Nat.card_congr m.toEquiv).symm.trans a⟩

/-- The extension fixes one and preserves products by the three cases of the
Klein multiplication table (the lemma used in constructing extendAut). -/
theorem involutions : Claim V := by
  have bij : Function.Bijective (ρ : MulAut V →* Equiv.Perm (N V)) :=
    ⟨ρ_injective, fun π => ⟨extendAut π, Equiv.ext fun x => Subtype.ext (extend_coe π x)⟩⟩
  refine conclude V ⟨card_N, ⟨MulEquiv.ofBijective ρ bij, fun _ _ => rfl⟩, fun π => ?_⟩
  exact ⟨extendAut π, extend_coe π, fun f hf =>
    eq_of_restriction fun x => (hf x).trans (extend_coe π x).symm⟩

/-- The linear proof counts ordered bases (three choices then two) to show
that the faithful action on nonzero vectors is onto. -/
theorem basis : Claim V :=
  conclude V restriction_by_linear_algebra

end Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Automorphisms
