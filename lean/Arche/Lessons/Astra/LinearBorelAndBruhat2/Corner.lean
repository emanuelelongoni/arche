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
    exact (Fintype.sum_subset (fun k => i ≤ k) (fun k => b.val a.val k * g.val k c.val)
      (fun k e => by rw [hb _ _ (lt_of_lt_of_le (not_le.mp e) a.property),zero_mul])).symm
  change (block _ _ _).rank ≤ _
  rw [he]
  exact rank_mul_le_right _ _

#check Fintype.sum_subtype_add_sum_subtype
#check Fintype.sum_subtype
#check Finset.sum_subtype
#check Finset.sum_subtype_of_mem
#check Fintype.sum_ite_eq
#check Finset.card_filter
#check Fintype.card_subtype
#check Matrix.rank_submatrix_le
#check Matrix.rank_one
#check Matrix.rank_transpose
