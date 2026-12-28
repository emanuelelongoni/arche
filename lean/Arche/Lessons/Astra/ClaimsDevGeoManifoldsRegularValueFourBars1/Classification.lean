import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Diagonal
import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Intervals
import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Curves

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Classification
open Shared Set Curves
lemma bounds {x t l h : ℝ} (u : l < h) (e : x^2 = (t-l)*(h-t)) : l ≤ t ∧ t ≤ h := by
  constructor
  · by_contra! ht
    exact (sq_nonneg x).not_gt (e.trans_lt (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
  · by_contra! ht
    exact (sq_nonneg x).not_gt (e.trans_lt (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

theorem certificate {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ns : ¬ Signed a b c d) :
    let I := Icc |a-d| (a+d)
    let J := Icc |b-c| (b+c)
    (Disjoint I J → Positions a b c d = ∅) ∧
    (I ⊆ J ∨ J ⊆ I → Nonempty (↥(Positions a b c d) ≃ₜ Circle × Bool)) ∧
    (¬Disjoint I J → ¬I ⊆ J → ¬J ⊆ I → Nonempty (↥(Positions a b c d) ≃ₜ Circle)) := by
  obtain ⟨F⟩ := Diagonal.correspondence ha hb hc hd ns
  rw [← sq_abs (a-d),← sq_abs (b-c)] at F
  obtain ⟨hu,hl,hx,hy⟩ := Intervals.ends ns
  have A : |a-d| < a+d := abs_lt.mpr (by constructor <;> linarith)
  have B : |b-c| < b+c := abs_lt.mpr (by constructor <;> linarith)
  have sq {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : x^2 < y^2 := by nlinarith
  have L := abs_nonneg (a-d)
  have R := abs_nonneg (b-c)
  intro I J
  have ij : I ⊆ J ↔ |b-c| ≤ |a-d| ∧ a+d ≤ b+c := Icc_subset_Icc_iff A.le
  have ji : J ⊆ I ↔ |a-d| ≤ |b-c| ∧ b+c ≤ a+d := Icc_subset_Icc_iff B.le
  have sep : Disjoint I J ↔ a+d < |b-c| ∨ b+c < |a-d| := by
    rw [Set.disjoint_left]
    constructor
    · intro h
      by_contra! k
      exact h (show max |a-d| |b-c| ∈ I from ⟨le_max_left _ _,max_le A.le k.1⟩)
        (show max |a-d| |b-c| ∈ J from ⟨le_max_right _ _,max_le k.2 B.le⟩)
    · rintro h x ⟨u,v⟩ ⟨w,k⟩
      rcases h with h|h <;> linarith
  let E := F.trans (swap _ _ _ _)
  refine ⟨?_,?_,?_⟩
  · intro dis
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨⟨t,x,y⟩,he,hf⟩ := F ⟨z,hz⟩
    obtain ⟨u,v⟩ := bounds (sq L A) (x := x) (t := t) he
    obtain ⟨w,k⟩ := bounds (sq R B) (x := y) (t := t) hf
    rcases sep.mp dis with h|h
    · exact (sq (L.trans A.le) h).not_ge (w.trans v)
    · exact (sq (R.trans B.le) h).not_ge (u.trans k)
  · rw [ij,ji]
    rintro (⟨u,v⟩|⟨u,v⟩)
    · exact (nested (sq R (lt_of_le_of_ne u hl.symm)) (sq L A)
        (sq (L.trans A.le) (lt_of_le_of_ne v hu))).map F.trans
    · exact (nested (sq L (lt_of_le_of_ne u hl)) (sq R B)
        (sq (R.trans B.le) (lt_of_le_of_ne v hu.symm))).map E.trans
  · rw [ij,ji]
    intro inter n m
    rw [sep] at inter
    rcases lt_or_gt_of_ne hl with u|u
    · exact (partialOverlap (sq L u) (sq R (show |b-c| < a+d by grind))
        (sq (L.trans A.le) (show a+d < b+c by grind))).map F.trans
    · exact (partialOverlap (sq R u) (sq L (show |a-d| < b+c by grind))
        (sq (R.trans B.le) (show b+c < a+d by grind))).map E.trans
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Classification
