import Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Corner
open Matrix Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
variable {F : Type*} [Field F] {n : ℕ}

abbrev R (i : Fin n) := {k : Fin n // i ≤ k}
abbrev C (j : Fin (n+1)) := {k : Fin n // k.val < j.val}

def block (g : GL (Fin n) F) (i : Fin n) (j : Fin (n+1)) : Matrix (R i) (C j) F :=
  g.val.submatrix Subtype.val Subtype.val

lemma left_le (g b : GL (Fin n) F) (hb : b ∈ B F n) (i : Fin n) (j : Fin (n+1)) :
    corner (b * g) i j ≤ corner g i j := by
  let L : Matrix (R i) (R i) F := b.val.submatrix Subtype.val Subtype.val
  have he : block (b * g) i j = L * block g i j := by
    ext a c
    simp only [block,L,submatrix_apply,Units.val_mul,Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => i ≤ k) (fun k => b.val a.val k * g.val k c.val)]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun k _ => ?_)
    rw [hb _ _ (lt_of_lt_of_le (not_le.mp k.property) a.property),zero_mul]
  change (block _ _ _).rank ≤ _
  rw [he]
  exact rank_mul_le_right _ _


lemma right_le (g b : GL (Fin n) F) (hb : b ∈ B F n) (i : Fin n) (j : Fin (n+1)) :
    corner (g * b) i j ≤ corner g i j := by
  let L : Matrix (C j) (C j) F := b.val.submatrix Subtype.val Subtype.val
  have he : block (g * b) i j = block g i j * L := by
    ext a c
    simp only [block,L,submatrix_apply,Units.val_mul,Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => k.val < j.val)
      (fun k => g.val a.val k * b.val k c.val)]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun k _ => ?_)
    rw [hb _ _ (show c.val < k.val from lt_of_lt_of_le c.property (not_lt.mp k.property)),mul_zero]
  change (block _ _ _).rank ≤ _
  rw [he]
  exact rank_mul_le_left _ _

lemma invariant (g b c : GL (Fin n) F) (hb : b ∈ B F n) (hc : c ∈ B F n)
    (i : Fin n) (j : Fin (n+1)) : corner (b * g * c) i j = corner g i j := by
  apply le_antisymm ((right_le _ _ hc i j).trans (left_le _ _ hb i j))
  simpa [mul_assoc] using
    (left_le (b*g*c*c⁻¹) b⁻¹ ((B F n).inv_mem hb) i j).trans
      (right_le (b*g*c) c⁻¹ ((B F n).inv_mem hc) i j)

lemma permRank (w : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin (n+1)) :
    corner (P F w) i j = Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count (fun k => i ≤ w k) j := by
  let A := block (P F w) i j
  let s := Finset.univ.filter fun k : C j => i ≤ w k.val
  have card : s.card = Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat.count (fun k => i ≤ w k) j := by
    apply Finset.card_bij (fun (k : C j) _ => k.val)
    · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k.property,(Finset.mem_filter.mp hk).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro k hk
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hk
      exact ⟨⟨k,h₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩,rfl⟩
  rw [← card]
  change A.rank = _
  apply le_antisymm
  · rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro k hk
    have h : ¬ i ≤ w k.val := fun e => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    funext r
    have ne : r.val ≠ w k.val := fun e => h (e ▸ r.property)
    change (P F w).val r.val k.val = 0
    simp [P_apply,ne]
  · let col : {k // k ∈ s} → C j := Subtype.val
    let row : {k // k ∈ s} → R i := fun k => ⟨w k.val.val,(Finset.mem_filter.mp k.property).2⟩
    have mat : A.submatrix row col = 1 := by
      ext x y
      change (P F w).val (w x.val.val) y.val.val = _
      simp [P_apply,Matrix.one_apply,Subtype.val_inj]
    have h := Matrix.rank_submatrix_le A row col
    rwa [mat, Matrix.rank_one,Fintype.card_coe] at h
