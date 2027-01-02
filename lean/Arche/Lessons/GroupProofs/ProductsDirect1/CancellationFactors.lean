import Arche.Lessons.GroupProofs.ProductsDirect1.CancellationForms
import Arche.Lessons.GroupProofs.ProductsDirect1.KrullRemakSchmidt

set_option autoImplicit false

/-!
# Cancellation in finite direct products, by comparing the indecomposable factors
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.CancellationFactors

open CancellationForms KrullRemakSchmidt
open Arche.Lessons.Products.ProductHomomorphisms (factorListProductAppend expandRepeatedFactors
  repeatedFactorListProduct)

universe u a b c d

/-- Part 1 in one universe: subtract the types of the factors of `G`. -/
theorem cancel_same {A B G H : Type u} [Group A] [Group B] [Group G] [Group H]
    [Finite A] [Finite B] [Finite G] [Finite H] (g : G ≃* H) (θ : A × G ≃* B × H) :
    Nonempty (A ≃* B) := by
  obtain ⟨lA, ⟨eA⟩⟩ := exists_factors A
  obtain ⟨lB, ⟨eB⟩⟩ := exists_factors B
  obtain ⟨lG, ⟨eG⟩⟩ := exists_factors G
  obtain ⟨lH, ⟨eH⟩⟩ := exists_factors H
  -- the factors of `A × G` are those of `A` together with those of `G`
  have long : types lA + types lG = types lB + types lH := by
    rw [← types_append, ← types_append]
    exact types_eq_of_iso _ _ ((factorListProductAppend Factor.carrier lA lG).trans
      ((MulEquiv.prodCongr eA.symm eG.symm).trans (θ.trans ((MulEquiv.prodCongr eB eH).trans
        (factorListProductAppend Factor.carrier lB lH).symm))))
  have short : types lG = types lH := types_eq_of_iso _ _ (eG.symm.trans (g.trans eH))
  rw [short] at long
  obtain ⟨e⟩ := iso_of_types_eq lA lB (add_right_cancel long)
  exact ⟨eA.trans (e.trans eB.symm)⟩

/-- The types of the factors of `Aⁿ` are those of `A`, each repeated `n` times. -/
theorem types_repeat (l : List Factor.{u}) (n : ℕ) :
    types (expandRepeatedFactors l n) = n • types l := by
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih =>
    rw [succ_nsmul', ← ih, ← types_append]
    rfl

/-- Part 2 in one universe: divide the multiplicities by `n`. -/
theorem root_same {A B : Type u} [Group A] [Group B] [Finite A] [Finite B] {n : ℕ} (hn : 1 ≤ n)
    (θ : (Fin n → A) ≃* (Fin n → B)) : Nonempty (A ≃* B) := by
  classical
  obtain ⟨lA, ⟨eA⟩⟩ := exists_factors A
  obtain ⟨lB, ⟨eB⟩⟩ := exists_factors B
  have long : n • types lA = n • types lB := by
    rw [← types_repeat, ← types_repeat]
    exact types_eq_of_iso _ _ ((repeatedFactorListProduct Factor.carrier lA n).symm.trans
      ((MulEquiv.piCongrRight fun _ => eA.symm).trans (θ.trans
        ((MulEquiv.piCongrRight fun _ => eB).trans
          (repeatedFactorListProduct Factor.carrier lB n)))))
  have same : types lA = types lB := Multiset.ext.mpr fun t => by
    have count := congrArg (Multiset.count t) long
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at count
    exact Nat.eq_of_mul_eq_mul_left hn count
  obtain ⟨e⟩ := iso_of_types_eq lA lB same
  exact ⟨eA.trans (e.trans eB.symm)⟩

/-- Certifies `grp.products.cancellation.proof-unique-indecomposable-factors`: for finite groups,
`A × G ≅ B × H` and `G ≅ H` imply `A ≅ B`; so the external form and both internal forms of
cancellation hold among finite groups; and `Aⁿ ≅ Bⁿ` with `n ≥ 1` implies `A ≅ B`. The proof
compares multisets of isomorphism types of indecomposable factors, by the Krull–Remak–Schmidt
theorem for finite groups, which is proved in `KrullRemakSchmidt.lean`. -/
theorem cancellation_by_factors :
    (∀ (A : Type a) (B : Type b) (G : Type c) (H : Type d) [Group A] [Group B] [Group G] [Group H]
      [Finite A] [Finite B] [Finite G] [Finite H],
      Nonempty (A × G ≃* B × H) → Nonempty (G ≃* H) → Nonempty (A ≃* B)) ∧
    (∀ (G : Type a) [Group G] [Finite G],
      External True G ∧ InternalTwo True G ∧ InternalOne True G) ∧
    (∀ (A : Type a) (B : Type b) [Group A] [Group B] [Finite A] [Finite B] (n : ℕ), 1 ≤ n →
      Nonempty ((Fin n → A) ≃* (Fin n → B)) → Nonempty (A ≃* B)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro A B G H _ _ _ _ _ _ _ _ ⟨θ⟩ ⟨g⟩
    -- copies in the lowest universe
    let eA : Shrink.{0} A ≃* A := Shrink.mulEquiv
    let eB : Shrink.{0} B ≃* B := Shrink.mulEquiv
    let eG : Shrink.{0} G ≃* G := Shrink.mulEquiv
    let eH : Shrink.{0} H ≃* H := Shrink.mulEquiv
    have : Finite (Shrink.{0} A) := Finite.of_equiv A eA.symm.toEquiv
    have : Finite (Shrink.{0} B) := Finite.of_equiv B eB.symm.toEquiv
    have : Finite (Shrink.{0} G) := Finite.of_equiv G eG.symm.toEquiv
    have : Finite (Shrink.{0} H) := Finite.of_equiv H eH.symm.toEquiv
    obtain ⟨e⟩ := cancel_same (eG.trans (g.trans eH.symm))
      ((MulEquiv.prodCongr eA eG).trans (θ.trans (MulEquiv.prodCongr eB.symm eH.symm)))
    exact ⟨eA.symm.trans (e.trans eB)⟩
  · intro G _ _
    have ext : External True G := by
      rintro A B H _ _ _ fin ⟨k⟩ ⟨θ⟩
      obtain ⟨_, _⟩ := fin trivial
      have : Finite H := Finite.of_equiv G k.symm.toEquiv
      exact cancel_same k.symm θ
    exact ⟨ext, two_of_external ext, one_of_two (two_of_external ext)⟩
  · rintro A B _ _ _ _ n hn ⟨θ⟩
    let eA : Shrink.{0} A ≃* A := Shrink.mulEquiv
    let eB : Shrink.{0} B ≃* B := Shrink.mulEquiv
    have : Finite (Shrink.{0} A) := Finite.of_equiv A eA.symm.toEquiv
    have : Finite (Shrink.{0} B) := Finite.of_equiv B eB.symm.toEquiv
    obtain ⟨e⟩ := root_same hn ((MulEquiv.piCongrRight fun _ => eA).trans
      (θ.trans (MulEquiv.piCongrRight fun _ => eB.symm)))
    exact ⟨eA.symm.trans (e.trans eB)⟩

end Arche.Lessons.GroupProofs.ProductsDirect1.CancellationFactors
