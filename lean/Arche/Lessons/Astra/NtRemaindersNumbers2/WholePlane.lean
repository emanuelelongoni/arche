import Arche.Lessons.Astra.NtRemaindersNumbers1.Pairing

namespace Arche.Lessons.Astra.NtRemaindersNumbers2.WholePlane
noncomputable section

open MvPolynomial Function
open Arche.Lessons.Astra.NtRemaindersNumbers1
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared

/-- Subtracting the value at the opposite point cancels both the
constant and the quadratic part. The two coefficients can be read
off from four points of the integer lattice. -/
theorem difference (P : MvPolynomial (Fin 2) ℝ) (degree : P.totalDegree ≤ 2) (x y : ℝ) :
    eval ![x,y] P - eval ![-x,-y] P =
    (eval ![1,0] P - eval ![-1,0] P) * x + (eval ![0,1] P - eval ![0,-1] P) * y := by
  obtain ⟨A,hA⟩ := Pairing.write P degree
  simp [hA,Form.val,Form.Q,Form.L]
  ring

/-- A nonzero integer vector annihilates any integer linear form on the
plane. This also covers a polynomial with no linear terms at all. -/
lemma perpendicular (a b : ℤ) :
    ∃ x y : ℤ, (x,y) ≠ (-x,-y) ∧ a*x+b*y = 0 := by
  by_cases h : a = 0
  · exact ⟨1,0,by norm_num,by simp [h]⟩
  refine ⟨b,-a,?_,by ring⟩
  intro e
  have t : -a = - -a := congrArg Prod.snd e
  omega

/-- In fact the two equal values can always be found at opposite points.
Only integrality of the values is used, even without surjectivity. -/
theorem collision (P : MvPolynomial (Fin 2) ℝ) (degree : P.totalDegree ≤ 2)
    (g : ℤ × ℤ → ℤ) (fits : ∀ x y : ℤ, eval ![(x : ℝ),(y : ℝ)] P = (g (x,y) : ℝ)) :
    ∃ x y : ℤ, (x,y) ≠ (-x,-y) ∧ g (x,y) = g (-x,-y) := by
  obtain ⟨x,y,ne,zero⟩ :=
    perpendicular (g (1,0) - g (-1,0)) (g (0,1) - g (0,-1))
  refine ⟨x,y,ne,Int.cast_injective (α := ℝ) ?_⟩
  have eq := congrArg (fun z : ℤ => (z : ℝ)) zero
  push_cast at eq
  simp only [← fits,Int.cast_zero,Int.cast_one,Int.cast_neg] at eq ⊢
  exact sub_eq_zero.mp ((difference P degree x y).trans eq)

/-- No polynomial of total degree at most two numbers the full integer
lattice by all the natural numbers starting with zero. -/
theorem solution :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ 2 ∧
      ∃ g : ℤ × ℤ → ℕ, Bijective g ∧
        ∀ x y : ℤ, eval ![(x : ℝ),(y : ℝ)] P = (g (x,y) : ℝ) := by
  rintro ⟨P,degree,g,hg,fits⟩
  obtain ⟨x,y,ne,e⟩ := collision P degree (fun z => g z)
    (fun x y => by simpa using fits x y)
  exact ne (hg.1 (Int.ofNat_injective e))

end
end Arche.Lessons.Astra.NtRemaindersNumbers2.WholePlane
