import Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Count

namespace Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Order
open Arche.Lessons.Next.N1Gaussian.Shared

def multiplesOf (z : Gauss) : Set ℤ := {n | 1 ≤ n ∧ z ∣ (n : Gauss)}

theorem how_often_one :
    (IsLeast (multiplesOf ⟨3,4⟩) 25 ∧ IsLeast (multiplesOf ⟨5,0⟩) 5 ∧
     IsLeast (multiplesOf ⟨2,2⟩) 4 ∧ IsLeast (multiplesOf ⟨6,3⟩) 15) ∧
    Nat.card (Gauss ⧸ Ideal.span {(⟨3,4⟩ : Gauss)}) = 25 ∧
    Nat.card (Gauss ⧸ Ideal.span {(5 : Gauss)}) = 25 ∧
    Nat.card (Gauss ⧸ Ideal.span {(⟨2,2⟩ : Gauss)}) = 8 ∧
    Nat.card (Gauss ⧸ Ideal.span {(⟨6,3⟩ : Gauss)}) = 45 := by
  refine ⟨⟨⟨⟨by decide, ⟨3,-4⟩, ?_⟩, ?_⟩, ⟨⟨by decide, ⟨1,0⟩, ?_⟩, ?_⟩,
    ⟨⟨by decide, ⟨1,-1⟩, ?_⟩, ?_⟩, ⟨⟨by decide, ⟨2,-1⟩, ?_⟩, ?_⟩⟩, Count.howOftenCounts⟩
  all_goals try solve | ext <;> norm_num
  all_goals
    rintro n ⟨hn,⟨x,y⟩,he⟩
    have hr := congrArg (fun w : Gauss => w.re) he
    have hi := congrArg (fun w : Gauss => w.im) he
    simp only [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hr hi
    norm_num at hr hi
    omega

end Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Order
