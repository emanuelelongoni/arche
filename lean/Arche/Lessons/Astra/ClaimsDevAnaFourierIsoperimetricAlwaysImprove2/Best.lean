import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Best
open Filter Topology

def improves {α : Type*} (v : α → ℝ) (p : α) : Prop :=
  ∀ x, x ≠ p → ∃ y, v x < v y

def largest {α : Type*} (v : α → ℝ) (p : α) : Prop := ∀ x, v x ≤ v p

noncomputable def exampleValue (x : ℝ) := if x ≤ 1 then -(x^2) else 1 - 1/x

theorem certificate :
    (∀ {α : Type*} [Finite α] (v : α → ℝ) (p : α), improves v p → largest v p) ∧
    (∀ {α : Type*} (v : α → ℝ) (p : α), (∀ x, v x ≤ 1000) →
      (∀ x, x ≠ p → ∃ y, v x + 1 ≤ v y) → largest v p) ∧
    (improves exampleValue 0 ∧ (∀ x, exampleValue x ≤ 1) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → exampleValue x < exampleValue 0) ∧
      ¬ largest exampleValue 0) := by
  refine ⟨?_,?_,?_⟩
  · intro α h v p hi x
    let := Fintype.ofFinite α
    obtain ⟨y,_,hy⟩ := Finset.univ.exists_max_image v ⟨p,Finset.mem_univ _⟩
    by_cases h : y = p
    · exact h ▸ hy x (Finset.mem_univ _)
    · obtain ⟨z,hz⟩ := hi y h
      exact False.elim (hz.not_ge (hy z (Finset.mem_univ _)))
  · intro α v p hb hi x
    by_contra! h
    have chain (n : ℕ) : ∃ y, v x + n ≤ v y := by
      induction n with
      | zero => exact ⟨x,by simp⟩
      | succ n ih =>
        obtain ⟨y,hy⟩ := ih
        have hn : y ≠ p := by rintro rfl; linarith [(Nat.cast_nonneg (α := ℝ) n)]
        obtain ⟨z,hz⟩ := hi y hn
        exact ⟨z,by push_cast; linarith⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (1000 - v x)
    obtain ⟨y,hy⟩ := chain n
    linarith [hb y]
  · have zero : exampleValue 0 = 0 := by norm_num [exampleValue]
    have two : exampleValue 2 = 1/2 := by norm_num [exampleValue]
    refine ⟨?_,?_,?_,fun h => by linarith [h 2]⟩
    · intro x _
      by_cases hx : x ≤ 1
      · exact ⟨2,by rw [two,exampleValue,ite_eq_left hx]; nlinarith⟩
      · refine ⟨x+1,?_⟩
        rw [exampleValue,exampleValue,ite_eq_right hx, ite_eq_right (by linarith)]
        exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by linarith) (by linarith)) _
    · intro x
      unfold exampleValue
      split
      · nlinarith
      · exact sub_le_self _ (one_div_pos.mpr (by linarith)).le
    · filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx hn
      rw [zero,exampleValue,ite_eq_left (le_of_lt hx)]
      exact neg_neg_of_pos (sq_pos_of_ne_zero hn)
end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove2.Best

