import Mathlib

namespace Arche.Lessons.SumsOfSquares.ThreeSquares

private lemma residues (x : ℤ) :
    (x % 2 = 0 ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left
    refine ⟨h, ?_⟩
    rw [show x^2 = 4*(x/2)^2 by
      conv => lhs; rw [show x = 2*(x/2) by omega]
      ring]
    omega
  · right
    refine ⟨h, ?_⟩
    let k := x/2
    have e : x = 2*k+1 := by omega
    rw [e, show (2*k+1)^2 = 4*(k*(k+1))+1 by ring]
    have he : 2 ∣ k*(k+1) := by
      rcases Int.emod_two_eq_zero_or_one k with h' | h'
      · exact dvd_mul_of_dvd_left (by omega) _
      · exact dvd_mul_of_dvd_right (by omega) _
    omega

private lemma countOdds (x y z : ℤ) :
    (x^2+y^2+z^2) % 4 = x%2 + y%2 + z%2 := by
  have hx := residues x
  have hy := residues y
  have hz := residues z
  omega

private lemma excludeSeven (x y z : ℤ) : (x^2+y^2+z^2)%8 ≠ 7 := by
  intro h
  have hc := countOdds x y z
  have hr : x%2 + y%2 + z%2 = 3 := by omega
  have hx := residues x
  have hy := residues y
  have hz := residues z
  omega

private lemma allEven (x y z : ℤ) (h : 4 ∣ x^2+y^2+z^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have hc := countOdds x y z
  omega

/-- nt.squares.not-three.proof -/
theorem obstruction (a b : ℕ) (x y z : ℤ) :
    4^a * (8*(b:ℤ)+7) ≠ x^2+y^2+z^2 := by
  induction a generalizing x y z with
  | zero =>
    simp only [pow_zero, one_mul]
    have := excludeSeven x y z
    omega
  | succ a ih =>
    rw [pow_succ, mul_right_comm]
    intro h
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := allEven x y z (h ▸
      dvd_mul_left 4 (4^a * (8*(b:ℤ)+7)))
    apply ih u v w
    linarith

private lemma small (x : ℤ) (h : x^2 ≤ 7) :
    x^2 = 0 ∨ x^2 = 1 ∨ x^2 = 4 := by
  have lo : -2 ≤ x := by by_contra! h'; nlinarith
  have hi : x ≤ 2 := by by_contra! h'; nlinarith
  interval_cases x <;> norm_num

/-- nt.squares.false-three.witness -/
theorem seven :
    (∀ x y z : ℤ, 7 ≠ x^2+y^2+z^2) ∧
    (∀ n : ℕ, n < 7 → ∃ x y z : ℤ, (n:ℤ) = x^2+y^2+z^2) ∧
    (7:ℤ) = 2^2+1^2+1^2+1^2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y z h
    have hx := small x (by nlinarith [sq_nonneg y,sq_nonneg z])
    have hy := small y (by nlinarith [sq_nonneg x,sq_nonneg z])
    have hz := small z (by nlinarith [sq_nonneg x,sq_nonneg y])
    rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> omega
  · intro n hn
    interval_cases n
    · exact ⟨0,0,0,by norm_num⟩
    · exact ⟨1,0,0,by norm_num⟩
    · exact ⟨1,1,0,by norm_num⟩
    · exact ⟨1,1,1,by norm_num⟩
    · exact ⟨2,0,0,by norm_num⟩
    · exact ⟨2,1,0,by norm_num⟩
    · exact ⟨2,1,1,by norm_num⟩

end Arche.Lessons.SumsOfSquares.ThreeSquares
