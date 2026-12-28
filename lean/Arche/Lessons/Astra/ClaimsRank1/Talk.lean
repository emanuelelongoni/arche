import Arche.Lessons.LowerBounds.Fooling
import Mathlib
namespace Arche.Lessons.Astra.ClaimsRank1.Talk
noncomputable section

open Arche.Lessons.LowerBounds Protocol Fooling Matrix Finset

/-- A leaf specifies the transcript. Each party may use its own input too. -/
theorem certificate {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (P : Prot X Y Unit) (a : P.Leaf → X → Bool) (b : P.Leaf → Y → Bool)
    (ha : ∀ x y, a (P.reach x y) x = f x y)
    (hb : ∀ x y, b (P.reach x y) y = f x y)
    {c : ℕ} (hc : P.cost ≤ c) : (table ℝ f).rank ≤ 2^c := by
  classical
  choose A B h using rectangle P
  let u := fun l x => if x ∈ A l ∧ a l x then (1:ℝ) else 0
  let v := fun l y => if y ∈ B l ∧ b l y then (1:ℝ) else 0
  let E := fun l => vecMulVec (u l) (v l)
  have eq : table ℝ f = ∑ l, E l := by
    ext x y
    rw [Matrix.sum_apply,Finset.sum_eq_single (P.reach x y)]
    · obtain ⟨hx,hy⟩ := (h _ x y).mp rfl
      simp [table,E,vecMulVec,u,v,hx,hy,ha,hb]
    · intro l _ ne
      have ex := mt (h l x y).mpr (Ne.symm ne)
      by_cases hx : x ∈ A l
      · have hy : y ∉ B l := fun hy => ex ⟨hx,hy⟩
        simp [E,vecMulVec,v,hy]
      simp [E,vecMulVec,u,hx]
    simp
  rw [eq]
  refine (rank_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l : P.Leaf, 1 := sum_le_sum fun l _ => rank_vecMulVec_le _ _
    _ = Fintype.card P.Leaf := by simp
    _ ≤ 2^c := (card_leaf_le P).trans (Nat.pow_le_pow_right two_pos hc)

end
end Arche.Lessons.Astra.ClaimsRank1.Talk
