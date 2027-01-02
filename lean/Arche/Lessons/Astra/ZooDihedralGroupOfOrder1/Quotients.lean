import Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Lattice

namespace Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Quotients

open Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Lattice Subgroup
open scoped commutatorElement

attribute [local instance] Znormal

lemma centre : center D = H 1 := by
  ext g
  rw [mem_center_iff]
  change (∀ x : D, x*g = g*x) ↔ g ∈ members 1
  revert g
  decide

lemma derived : _root_.commutator D = H 1 := by
  have := Lattice.quotient
  have := IsKleinFour.isMulCommutative (G := D ⧸ H 1)
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (H 1) ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact this.is_comm.comm _ _
  · intro x hx
    rcases (by decide : ∀ x ∈ members 1, x = 1 ∨ x = Z) x hx with rfl|rfl
    · exact one_mem _
    · rw [show Z = ⁅R,S⁆ by decide]
      exact commutator_mem_commutator (mem_top _) (mem_top _)

def fibre (g : D) := {x : D | (g : D ⧸ H 1) = (x : D ⧸ H 1)}

lemma coset (g h : D) (e : g * Z = h) : fibre g = {g,h} := by
  subst h
  ext x
  change (g : D ⧸ H 1) = (x : D ⧸ H 1) ↔ x = g ∨ x = g*Z
  rw [QuotientGroup.eq]
  change g⁻¹*x ∈ members 1 ↔ _
  revert g x
  decide

abbrev C₂ := Multiplicative (ZMod 2)
abbrev V₄ := Multiplicative (ZMod 2 × ZMod 2)

lemma two (N : Subgroup D) [N.Normal] (h : Nat.card N = 4) :
    Nonempty ((D ⧸ N) ≃* C₂) := by
  have c := card_eq_card_quotient_mul_card_subgroup N
  rw [show Nat.card D = 8 from DihedralGroup.nat_card,h] at c
  exact ⟨mulEquivOfPrimeCardEq (p := 2) (by omega)
    (by change Nat.card (ZMod 2) = 2; rw [Nat.card_eq_fintype_card,ZMod.card])⟩

theorem everySquareIsCentral :
    center D = H 1 ∧ (H 1).Normal ∧ (∀ x : D, x^2 ∈ center D) ∧
    fibre 1 = {1,Z} ∧ fibre R = {R,R^3} ∧ fibre S = {S,Z*S} ∧ fibre (R*S) = {R*S,R^3*S} ∧
    IsKleinFour (D ⧸ H 1) ∧ _root_.commutator D = center D ∧
    Nonempty ((D ⧸ H 1) ≃* V₄) ∧ Nonempty ((D ⧸ (⊥ : Subgroup D)) ≃* D) ∧
    Subsingleton (D ⧸ (⊤ : Subgroup D)) ∧
    (∀ i, (H i).Normal ↔ i ∈ normals) ∧ Function.Bijective H ∧
    ∀ N : Subgroup D, ∀ [N.Normal], N = ⊥ ∨ N = H 1 ∨ N = ⊤ ∨
      ((N = H 6 ∨ N = H 7 ∨ N = H 8) ∧ Nonempty ((D ⧸ N) ≃* C₂)) := by
  have := Lattice.quotient
  refine ⟨centre,Znormal,?_,coset _ _ (by decide),coset _ _ (by decide),
    coset _ _ (by decide),coset _ _ (by decide),this,derived.trans centre.symm,
    IsKleinFour.nonempty_mulEquiv,⟨QuotientGroup.quotientBot⟩,
    QuotientGroup.subsingleton_quotient_top,normalByOrder,listByOrder.1,?_⟩
  · rw [centre]
    exact (by decide : ∀ x : D, x^2 ∈ members 1)
  · intro N hn
    obtain ⟨i,rfl⟩ := byOrder N
    have h := (normalByOrder i).mp hn
    rcases (by decide : ∀ i ∈ normals, i = 0 ∨ i = 1 ∨ i = 9 ∨
        (i = 6 ∨ i = 7 ∨ i = 8) ∧ sizes i = 4) i h with rfl|rfl|rfl|⟨s,c⟩
    · exact Or.inl bottom
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl top))
    · exact Or.inr (Or.inr (Or.inr ⟨s.imp (congrArg H)
        (Or.imp (congrArg H) (congrArg H)),two _ ((size i).trans c)⟩))

end Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Quotients
