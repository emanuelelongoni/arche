import Arche.Lessons.GroupProofs.ProductsDirect1.CancellationForms
import Arche.Lessons.Products.ProductHomomorphisms

set_option autoImplicit false

/-!
# Cancellation in finite direct products, by counting homomorphisms
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.CancellationCounts

open CancellationForms
open Arche.Lessons.Products.ProductHomomorphisms (homsByTargetIso homCountOfTwoFactors
  homCountOfDirectPower finiteGroupsIsoByKernelSortedHomCounts)

universe a b c d

/-- Two finite groups, in any universes, with equally many homomorphisms from each finite group
are isomorphic. Copies of the two groups in the lowest universe are compared there. -/
theorem iso_of_counts {A : Type a} {B : Type b} [Group A] [Group B] [Finite A] [Finite B]
    (h : ∀ (L : Type) [Group L] [Finite L], Nat.card (L →* A) = Nat.card (L →* B)) :
    Nonempty (A ≃* B) := by
  let eA : Shrink.{0} A ≃* A := Shrink.mulEquiv
  let eB : Shrink.{0} B ≃* B := Shrink.mulEquiv
  have : Finite (Shrink.{0} A) := Finite.of_equiv A eA.symm.toEquiv
  have : Finite (Shrink.{0} B) := Finite.of_equiv B eB.symm.toEquiv
  refine ⟨eA.symm.trans ((finiteGroupsIsoByKernelSortedHomCounts fun L _ _ _ => ?_).trans eB)⟩
  rw [Nat.card_congr (homsByTargetIso eA), Nat.card_congr (homsByTargetIso eB), h L]

/-- Part 1, in the generality of the proof: `A` and `B` are finite, and `G` receives finitely many
homomorphisms from each finite group. Divide the counts by the positive number `hom(L, G)`. -/
theorem cancel {A : Type a} {B : Type b} {G : Type c} {H : Type d} [Group A] [Group B] [Group G]
    [Group H] [Finite A] [Finite B]
    (finG : ∀ (L : Type) [Group L] [Finite L], Finite (L →* G))
    (g : G ≃* H) (θ : A × G ≃* B × H) : Nonempty (A ≃* B) := by
  refine iso_of_counts fun L _ _ => ?_
  have := finG L
  have count := Nat.card_congr (homsByTargetIso (L := L) θ)
  rw [homCountOfTwoFactors, homCountOfTwoFactors, ← Nat.card_congr (homsByTargetIso (L := L) g)]
    at count
  have positive : 0 < Nat.card (L →* G) := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  exact Nat.eq_of_mul_eq_mul_right positive count

/-- Part 2: `t ↦ tⁿ` is injective on the counts. -/
theorem root {A : Type a} {B : Type b} [Group A] [Group B] [Finite A] [Finite B] {n : ℕ}
    (hn : 1 ≤ n) (θ : (Fin n → A) ≃* (Fin n → B)) : Nonempty (A ≃* B) := by
  refine iso_of_counts fun L _ _ => ?_
  have count := Nat.card_congr (homsByTargetIso (L := L) θ)
  rw [homCountOfDirectPower, homCountOfDirectPower] at count
  exact Nat.pow_left_injective (Nat.one_le_iff_ne_zero.mp hn) count

/-- Certifies `grp.products.cancellation.proof-divide-the-hom-counts`: for finite groups,
`A × G ≅ B × H` and `G ≅ H` imply `A ≅ B`; so the external form and both internal forms of
cancellation hold among finite groups; and `Aⁿ ≅ Bⁿ` with `n ≥ 1` implies `A ≅ B`. The last part is
the generality stated in the proof: for finite `A` and `B`, the groups `G` and `H` may be infinite
if `G` receives finitely many homomorphisms from each finite group. -/
theorem cancellation_by_counts :
    (∀ (A : Type a) (B : Type b) (G : Type c) (H : Type d) [Group A] [Group B] [Group G] [Group H]
      [Finite A] [Finite B] [Finite G] [Finite H],
      Nonempty (A × G ≃* B × H) → Nonempty (G ≃* H) → Nonempty (A ≃* B)) ∧
    (∀ (G : Type a) [Group G] [Finite G],
      External True G ∧ InternalTwo True G ∧ InternalOne True G) ∧
    (∀ (A : Type a) (B : Type b) [Group A] [Group B] [Finite A] [Finite B] (n : ℕ), 1 ≤ n →
      Nonempty ((Fin n → A) ≃* (Fin n → B)) → Nonempty (A ≃* B)) ∧
    (∀ (A : Type a) (B : Type b) (G : Type c) (H : Type d) [Group A] [Group B] [Group G] [Group H]
      [Finite A] [Finite B], (∀ (L : Type) [Group L] [Finite L], Finite (L →* G)) →
      Nonempty (A × G ≃* B × H) → Nonempty (G ≃* H) → Nonempty (A ≃* B)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A B G H _ _ _ _ _ _ _ _ ⟨θ⟩ ⟨g⟩
    exact cancel (fun L _ _ => FunLike.finite _) g θ
  · intro G _ _
    have ext : External True G := by
      rintro A B H _ _ _ fin ⟨k⟩ ⟨θ⟩
      obtain ⟨_, _⟩ := fin trivial
      exact cancel (fun L _ _ => FunLike.finite _) k.symm θ
    exact ⟨ext, two_of_external ext, one_of_two (two_of_external ext)⟩
  · rintro A B _ _ _ _ n hn ⟨θ⟩
    exact root hn θ
  · rintro A B G H _ _ _ _ _ _ finG ⟨θ⟩ ⟨g⟩
    exact cancel finG g θ

end Arche.Lessons.GroupProofs.ProductsDirect1.CancellationCounts
