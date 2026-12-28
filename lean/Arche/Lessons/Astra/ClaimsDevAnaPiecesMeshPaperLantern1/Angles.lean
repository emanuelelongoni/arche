import Mathlib

open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Angles

lemma alternative {x s : ℝ} (hx : 0 < x) (h : x < π) (hs : s ≤ 1/2)
    (e : sin x < s) : x < arcsin s ∨ π - arcsin s < x := by
  have sm (y : ℝ) (hy : 0 < y) (hy' : y ≤ π/2) (sy : sin y < s) : y < arcsin s := by
    have a := arcsin_lt_arcsin (neg_one_le_sin y) sy (by linarith)
    rwa [arcsin_sin (by linarith [pi_pos]) hy'] at a
  rcases le_total x (π/2) with a | a
  · exact Or.inl (sm x hx a e)
  · have t := sm (π-x) (by linarith) (by linarith) (by rwa [sin_pi_sub])
    right
    linarith

theorem certificate {x y z s : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (sum : x+y+z = π) (hs : s ≤ 1/2)
    (a : sin x < s) (b : sin y < s) (c : sin z < s) :
    (π-arcsin s < x ∧ y < arcsin s ∧ z < arcsin s) ∨
    (π-arcsin s < y ∧ x < arcsin s ∧ z < arcsin s) ∨
    (π-arcsin s < z ∧ x < arcsin s ∧ y < arcsin s) := by
  have h : arcsin s ≤ π/6 := by
    have q := arcsin_le_arcsin hs
    rw [← sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at q
    exact q
  rcases alternative hx (by linarith) hs a with u|u
  · rcases alternative hy (by linarith) hs b with v|v
    · rcases alternative hz (by linarith) hs c with w|w
      · linarith [pi_pos]
      exact Or.inr (Or.inr ⟨w,u,v⟩)
    · exact Or.inr (Or.inl ⟨v,u,by linarith⟩)
  · exact Or.inl ⟨u,by linarith,by linarith⟩

end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Angles
