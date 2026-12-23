import Mathlib
import Arche.Lessons.Incidence.Ruzsa
open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Incidence.Plunnecke
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma growth (X B : Finset G) (k : ℝ) (pk : 0 ≤ k)
    (eq : ((X+B).card : ℝ) = k*X.card)
    (least : ∀ Y ⊆ X, k*Y.card ≤ ((Y+B).card : ℝ)) (C : Finset G) :
    ((X+B+C).card : ℝ) ≤ k*(X+C).card := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C _ ih =>
    let Y := X.filter fun x => ∀ b ∈ B, x+b+c ∈ X+B+C
    have sub : Y ⊆ X := filter_subset _ _
    have inside : Y+B+{c} ⊆ X+B+C := by
      intro z hz
      obtain ⟨t,ht,u,hu,rfl⟩ := mem_add.mp hz
      obtain ⟨x,hx,b,hb,rfl⟩ := mem_add.mp ht
      rw [mem_singleton.mp hu]
      exact (mem_filter.mp hx).2 b hb
    have cut : Y+B+{c} ⊆ X+B+{c} := add_subset_add_right (add_subset_add_right sub)
    have union : X+B+insert c C = (X+B+C) ∪ ((X+B+{c}) \ (Y+B+{c})) := by
      rw [insert_eq, union_comm, add_union]
      exact (sup_sdiff_eq_sup inside).symm
    have bound : (X+B+insert c C).card + (Y+B).card ≤ (X+B+C).card + (X+B).card := by
      rw [union]
      have h := card_union_le (X+B+C) ((X+B+{c}) \ (Y+B+{c}))
      have l := card_le_card cut
      rw [card_sdiff_of_subset cut, card_add_singleton, card_add_singleton] at h
      rw [card_add_singleton, card_add_singleton] at l
      omega
    let W := X.filter fun x => x+c ∈ X+C
    have wy : W ⊆ Y := by
      intro x hx
      obtain ⟨i,j⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨i,fun b hb => ?_⟩
      rw [add_right_comm x b c, add_right_comm X B C]
      exact add_mem_add j hb
    have overlap : (X+{c}) ∩ (X+C) = W+{c} := by
      ext z
      simp only [W,mem_inter,mem_add,mem_singleton,exists_eq_left,mem_filter]
      aesop
    have count := card_union_add_card_inter (X+{c}) (X+C)
    rw [overlap, ← add_union, ← insert_eq, card_add_singleton,card_add_singleton] at count
    have h₁ : ((X+B+insert c C).card : ℝ) + (Y+B).card ≤ (X+B+C).card + (X+B).card :=
      by exact_mod_cast bound
    have h₂ : ((X+insert c C).card : ℝ) + Y.card ≥ X.card + (X+C).card := by
      have := card_le_card wy
      exact_mod_cast (show (X+insert c C).card + Y.card ≥ X.card + (X+C).card by omega)
    linarith [least Y sub, mul_le_mul_of_nonneg_left h₂ pk]

lemma negSize (X B : Finset G) : (-X-B).card = (X+B).card := by
  rw [sub_eq_add_neg, ← neg_add, card_neg]

/-- comb.incidence.plunnecke.proof. -/
theorem bound (A B : Finset G) (ha : A.Nonempty) (_hb : B.Nonempty) {K : ℝ}
    (h : ((A+B).card : ℝ) ≤ K*A.card) (m n : ℕ) :
    ((m • B - n • B).card : ℝ) ≤ K^(m+n)*A.card := by
  let S := A.powerset.erase ∅
  have mem (Y : Finset G) : Y ∈ S ↔ Y.Nonempty ∧ Y ⊆ A := by
    simp only [S,mem_erase,ne_empty_iff_nonempty,mem_powerset]
  have a := (mem A).mpr ⟨ha,Subset.rfl⟩
  let ratio (Y : Finset G) := ((Y+B).card : ℝ)/Y.card
  obtain ⟨X,hx,mn⟩ := exists_min_image S ratio ⟨A,a⟩
  obtain ⟨ne,sub⟩ := (mem X).mp hx
  have px : (0:ℝ) < X.card := by exact_mod_cast ne.card_pos
  let k := ratio X
  have pk : 0 ≤ k := by unfold k ratio; positivity
  have le : k ≤ K := (mn A a).trans ((div_le_iff₀ (by exact_mod_cast ha.card_pos : (0:ℝ)<A.card)).mpr h)
  have least (Y) (hy : Y ⊆ X) : k*Y.card ≤ ((Y+B).card : ℝ) := by
    rcases Y.eq_empty_or_nonempty with rfl|u
    · simp
    exact (le_div_iff₀ (by exact_mod_cast u.card_pos : (0:ℝ)<Y.card)).mp
      (mn Y ((mem Y).mpr ⟨u,hy.trans sub⟩))
  have step := growth X B k pk (div_mul_cancel₀ _ px.ne').symm least
  have pK := pk.trans le
  have iter (i : ℕ) : ((X+i • B).card : ℝ) ≤ K^i*X.card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [succ_nsmul, add_comm (i • B), ← add_assoc,pow_succ',mul_assoc]
      exact (step _).trans (mul_le_mul le ih (by positivity) pK)
  have tri := Ruzsa.triangle (-X) (m • B) (n • B)
  rw [card_neg,negSize,negSize] at tri
  apply le_of_mul_le_mul_left _ px
  calc
    _ ≤ ((X+m • B).card : ℝ)*(X+n • B).card := by exact_mod_cast tri
    _ ≤ (K^m*X.card)*(K^n*X.card) := mul_le_mul (iter m) (iter n) (by positivity) (by positivity)
    _ = X.card * (K^(m+n)*(X.card : ℝ)) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr
end Arche.Lessons.Incidence.Plunnecke

