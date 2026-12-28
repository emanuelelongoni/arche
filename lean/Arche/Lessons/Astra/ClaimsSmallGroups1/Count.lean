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
      {f : (Fin s → F) →ₗ[F] (Fin s → F) // Function.Surjective f} := {
    toFun f := ⟨f.toLinearMap,f.surjective⟩
    invFun f := LinearEquiv.ofBijective f.1 (Finite.surjective_iff_bijective.mp f.2)
    left_inv _ := by ext; rfl
    right_inv _ := rfl }
  rw [Nat.card_congr E,maps _ _ (by simp),Fintype.card_fin]

theorem idx (r : ℕ) : Fintype.card (Idx r) = r + r.choose 2 := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_subtype,← Finset.univ_product_univ,
    Finset.card_product_filter_lt,Finset.card_univ,Fintype.card_fin]


lemma step (d s : ℕ) : choices d (s+1) = choices d s * (2^d - 2^s) := by
  unfold choices
  simp only [Fin.prod_univ_eq_prod_range (fun i => (2^d - 2^i : ℕ)), Finset.prod_range_succ]

lemma upper (d s : ℕ) : choices d s ≤ (2^d)^s := by
  unfold choices
  simpa using Finset.prod_le_prod' (s := Finset.univ) (f := fun i : Fin s => 2^d - 2^i.val)
    (g := fun _ => (2:ℕ)^d) (fun _ _ => Nat.sub_le ..)

lemma loss (d s : ℕ) :
    (2^d)^s * 2^d + (2^d)^s ≤ choices d s * 2^d + (2^d)^s * 2^s := by
  induction s with
  | zero => simp [choices]
  | succ s ih =>
    rw [step,pow_succ (2^d),pow_succ 2 s]
    have h := Nat.mul_le_mul_right (2^d) ih
    have j := Nat.mul_le_mul_right (2^s * 2^d) (upper d s)
    have k := Nat.mul_le_mul_right (choices d s * 2^d)
      (show 2^d ≤ 2^d - 2^s + 2^s by omega)
    linarith only [h,j,k]

lemma half (d s : ℕ) (h : s+1 ≤ d) : 2^(d*s) < 2 * choices d s := by
  rw [pow_mul]
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_succ] at h1
  have h2 := Nat.mul_le_mul_left ((2^d)^s) h1
  apply lt_of_mul_lt_mul_right _ (show (0:ℕ) ≤ 2^d by positivity)
  have h3 : 0 < (2^d)^s := by positivity
  linarith only [h2,h3,loss d s]

end
end Arche.Lessons.Astra.ClaimsSmallGroups1.Count
