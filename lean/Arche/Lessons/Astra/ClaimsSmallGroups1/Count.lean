import Arche.Lessons.Astra.ClaimsSmallGroups1.Rules

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSmallGroups1.Count
noncomputable section

open Rules
abbrev F := ZMod 2

def choices (d s : ℕ) := ∏ i : Fin s, (2^d - 2^i.val : ℕ)

theorem maps (I : Type) [Fintype I] (s : ℕ) (h : s ≤ Fintype.card I) :
    Nat.card {f : (I → F) →ₗ[F] (Fin s → F) // Function.Surjective f} =
    choices (Fintype.card I) s := by
  classical
  let e := (Matrix.toLin' : Matrix (Fin s) I F ≃ₗ[F] _).toEquiv
  have he (A : Matrix (Fin s) I F) : LinearIndependent F A.row ↔ Function.Surjective (e A) := by
    change _ ↔ Function.Surjective A.mulVec
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, Matrix.finrank_span_range_row, eq_comm]
  let E : {v : Fin s → I → F // LinearIndependent F v} ≃
      {f : (I → F) →ₗ[F] (Fin s → F) // Function.Surjective f} :=
    Equiv.subtypeEquiv e he
  rw [← Nat.card_congr E, card_linearIndependent (by simpa using h)]
  simp [choices,F,ZMod.card]

theorem autos (s : ℕ) : Nat.card ((Fin s → F) ≃ₗ[F] (Fin s → F)) = choices s s := by
  let E : ((Fin s → F) ≃ₗ[F] (Fin s → F)) ≃
      {f : (Fin s → F) →ₗ[F] (Fin s → F) // Function.Surjective f} where
    toFun f := ⟨f.toLinearMap,f.surjective⟩
    invFun f := LinearEquiv.ofBijective f.1 (Finite.surjective_iff_bijective.mp f.2)
    left_inv _ := by ext; rfl
    right_inv _ := rfl
  rw [Nat.card_congr E,maps _ _ (by simp),Fintype.card_fin]

theorem idx (r : ℕ) : Fintype.card (Idx r) = r + r.choose 2 := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_subtype,← Finset.univ_product_univ,
    Finset.card_product_filter_lt,Finset.card_univ,Fintype.card_fin]

#check Fin.prod_univ_eq_prod_range
#check Nat.card_sigma
#check Equiv.sigmaFiberEquiv
#check Nat.choose_two_right
#check Finite.of_surjective

end
end Arche.Lessons.Astra.ClaimsSmallGroups1.Count
