import Arche.Lessons.Next.C4Numeric.Digits

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Digits

open Arche.Lessons.Next.C4Numeric.Digits

theorem three_digits (rd : ℝ → ℝ) (h : IsRounding 10 3 rd) :
    rd (rd (1000 + 4) + 4) = 1000 ∧
    rd (1000 + rd (4 + 4)) = 1010 ∧
    rd (37 * 37) = 1370 ∧
    rd (rd (1000 + 1) - 1000) = 0 := by
  have nearest (x y : ℝ) (m : ℕ) (lo : 100 ≤ m) (hi : m < 1000)
      (hm : y = m * (10:ℝ)^ (1:ℤ)) (hx : 1000 ≤ x) (hd : |x - y| < 5) : rd x = y := by
    exact (near3 m 1 (mem3 m 1 lo hi hm) hm lo (by norm_num; exact hx)
      (by norm_num; exact hd) _).mp (h x)
  have a : rd (1000+4) = 1000 := by apply nearest _ _ 100 <;> norm_num
  have b : rd (4+4) = 8 := by
    norm_num
    exact h.fix (mem3 800 (-2) (by norm_num) (by norm_num) (by norm_num))
  have c : rd (1000+1) = 1000 := by apply nearest _ _ 100 <;> norm_num
  rw [a,a,b,c,sub_self]
  refine ⟨rfl,?_,?_,h.fix (.inl rfl)⟩
  · apply nearest _ _ 101 <;> norm_num
  · apply nearest _ _ 137 <;> norm_num

end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Digits
