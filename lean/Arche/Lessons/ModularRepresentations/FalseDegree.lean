import Arche.Lessons.ModularRepresentations.SlTwo

namespace Arche.Lessons.ModularRepresentations.FalseDegree

open Module Matrix SlTwo
open scoped MonoidAlgebra
noncomputable section
universe u

/-- The refuted claim: over every algebraically closed field the dimension of a simple module
divides the order of the finite group. -/
def Claim : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (G : Type) [Group G] [Finite G]
  (M : Type) [AddCommGroup M] [Module K[G] M] [Module K M] [IsScalarTower K K[G] M]
  [IsSimpleModule K[G] M], finrank K M ∣ Nat.card G

section Order
variable (F : Type*) [Field F]

/-- For a first column `v ≠ 0` the second columns are `u + s v`. -/
theorem second_column (v : F × F) (hv : v ≠ 0) :
    Nonempty (F ≃ {w : F × F // v.1 * w.2 - w.1 * v.2 = 1}) := by
  obtain ⟨u, hu⟩ : ∃ u : F × F, v.1 * u.2 - u.1 * v.2 = 1 := by
    by_cases h : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h h2)
      exact ⟨(-v.2⁻¹, 0), by simp [h2]⟩
    · exact ⟨(0, v.1⁻¹), by simp [h]⟩
  exact ⟨
    { toFun := fun s => ⟨(u.1 + s * v.1, u.2 + s * v.2), by linear_combination hu⟩
      invFun := fun w => w.1.1 * u.2 - w.1.2 * u.1
      left_inv := fun s => by linear_combination s * hu
      right_inv := fun w => by
        obtain ⟨w, hw⟩ := w
        apply Subtype.ext
        apply Prod.ext
        · linear_combination (w.1) * hu - u.1 * hw
        · linear_combination (w.2) * hu - u.2 * hw }⟩

/-- The first column can be any nonzero vector, and then the second one can be chosen in `|F|`
ways. -/
theorem card_sl [Finite F] :
    Nat.card (SpecialLinearGroup (Fin 2) F) = (Nat.card F ^ 2 - 1) * Nat.card F := by
  classical
  have := Fintype.ofFinite F
  let e : SpecialLinearGroup (Fin 2) F ≃
      Σ v : {v : F × F // v ≠ 0}, {w : F × F // v.1.1 * w.2 - w.1 * v.1.2 = 1} :=
    { toFun := fun g => ⟨⟨(g.val 0 0, g.val 1 0), fun h => by
          have d := g.2
          have h1 : g.val 0 0 = 0 := congrArg Prod.fst h
          have h2 : g.val 1 0 = 0 := congrArg Prod.snd h
          rw [Matrix.det_fin_two, h1, h2] at d
          simp at d⟩,
        ⟨(g.val 0 1, g.val 1 1), by have d := g.2; rwa [Matrix.det_fin_two] at d⟩⟩
      invFun := fun x => ⟨!![x.1.1.1, x.2.1.1; x.1.1.2, x.2.1.2], by
        rw [Matrix.det_fin_two_of]; exact x.2.2⟩
      left_inv := fun g => by
        apply Subtype.ext
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr (e.trans (Equiv.sigmaCongrRight fun v => (second_column F v.1 v.2).some.symm)),
    Nat.card_congr (Equiv.sigmaEquivProd _ _), Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod,
    Nat.card_eq_fintype_card, sq]
end Order

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- For every algebraically closed field of characteristic 7 the forms of degree 4 are a simple
module of dimension 5 of the group `SL₂(F_7)` of order 336. -/
theorem witness (K : Type u) [Field K] [IsAlgClosed K] [CharP K 7] :
    IsSimpleModule K[SL 7] (V 7 K 4) ∧ finrank K (V 7 K 4) = 5 ∧ Nat.card (SL 7) = 336 ∧ ¬ 5 ∣ 336 := by
  obtain ⟨-, dim, list⟩ := slTwo 7 K
  refine ⟨list.simple ⟨4, by norm_num⟩, dim 4, ?_, by norm_num⟩
  rw [card_sl, Nat.card_zmod]
  norm_num

/-- grp.modular-representations.false-degree.witness: the claim is false. -/
theorem refuted : ¬ Claim := by
  intro h
  let K := AlgebraicClosure (ZMod 7)
  have : CharP K 7 := charP_of_injective_algebraMap (algebraMap (ZMod 7) K).injective 7
  obtain ⟨s, dim, card, no⟩ := witness K
  have := h K (SL 7) (V 7 K 4)
  rw [dim, card] at this
  exact no this

end
end Arche.Lessons.ModularRepresentations.FalseDegree
