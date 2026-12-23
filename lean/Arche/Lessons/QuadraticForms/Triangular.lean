import Mathlib
import Arche.Lessons.QuadraticForms.ThreeSquares

/-! nt.quadratic.triangular.proof: every number is a sum of three triangular numbers. -/

namespace Arche.Lessons.QuadraticForms.Triangular
open ThreeSquares

/-- The idea: `8·k(k+1)/2 + 1 = (2k+1)²`. -/
lemma eightTimes (k : ℕ) : 8*(k*(k+1)/2)+1 = (2*k+1)^2 := by
  obtain ⟨c,hc⟩ := Nat.even_mul_succ_self k
  have e : k*(k+1)/2 = c := by omega
  rw [e]; linarith

/-- Remainders modulo eight of `4^a(8b+7)`: it is `7`, or divisible by `4`. -/
lemma remainder (a b : ℕ) : 4^a*(8*b+7) % 8 = 7 ∨ 4 ∣ 4^a*(8*b+7) := by
  cases a with
  | zero => left; omega
  | succ a => right; exact (Dvd.intro_left _ (pow_succ 4 a).symm).mul_right _

lemma squareRemainder (x : ℤ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero h
    exact .inl ⟨h,by rw [mul_pow]; omega⟩
  · obtain ⟨k,rfl⟩ : ∃ k, x = 2*k+1 := ⟨x/2,by omega⟩
    exact .inr ⟨h,by rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega⟩

/-- An odd number is `±(2k+1)` with `k ≥ 0`. -/
lemma oddSquare {x : ℤ} (h : x % 2 = 1) : ∃ k : ℕ, x^2 = ((2*k+1 : ℕ) : ℤ)^2 := by
  refine ⟨x.natAbs/2,?_⟩
  rw [show 2*(x.natAbs/2)+1 = x.natAbs by omega,Int.natCast_natAbs,sq_abs]

/-- nt.quadratic.triangular.proof -/
theorem triangular (m : ℕ) : ∃ i j k : ℕ, m = i*(i+1)/2+j*(j+1)/2+k*(k+1)/2 := by
  obtain ⟨x,y,z,e⟩ := (threeSquares (8*m+3) (by omega)).mpr (by
    rintro ⟨a,b,h⟩
    have := remainder a b
    omega)
  -- modulo `4` the squares are `0` or `1`, so all three are odd
  have hx := squareRemainder x
  have hy := squareRemainder y
  have hz := squareRemainder z
  push_cast at e
  obtain ⟨i,hi⟩ := oddSquare (x := x) (by omega)
  obtain ⟨j,hj⟩ := oddSquare (x := y) (by omega)
  obtain ⟨k,hk⟩ := oddSquare (x := z) (by omega)
  have s : 8*m+3 = (2*i+1)^2+(2*j+1)^2+(2*k+1)^2 := by rw [hi,hj,hk] at e; exact_mod_cast e
  rw [← eightTimes,← eightTimes,← eightTimes] at s
  exact ⟨i,j,k,by omega⟩

/-- The remark: the theorem on three squares gives Lagrange's theorem. -/
theorem lagrange (n : ℕ) : ∃ x y z w : ℤ, (n : ℤ) = x^2+y^2+z^2+w^2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0,0,0,0,by simp⟩
  by_cases h : ∃ a b : ℕ, n = 4^a*(8*b+7)
  · obtain ⟨a,b,rfl⟩ := h
    -- `n - 4^a = 4^a(8b+6)` is a sum of three squares
    obtain ⟨x,y,z,e⟩ := (threeSquares (4^a*(8*b+6)) (by positivity)).mpr (by
      rintro ⟨c,d,h⟩
      clear hn
      induction a generalizing c with
      | zero =>
        have := remainder c d
        rw [← h,pow_zero,one_mul] at this; omega
      | succ a ih =>
        cases c with
        | zero =>
          have d4 : 4 ∣ 4^0*(8*d+7) := ⟨4^a*(8*b+6),by rw [← h,pow_succ]; ring⟩
          omega
        | succ c => exact ih c (by rw [pow_succ,pow_succ] at h; linarith))
    refine ⟨x,y,z,2^a,?_⟩
    rw [← e,← pow_mul,mul_comm a 2,pow_mul]; push_cast; ring
  · obtain ⟨x,y,z,e⟩ := (threeSquares n hn).mpr h
    exact ⟨x,y,z,0,by rw [e]; ring⟩

end Arche.Lessons.QuadraticForms.Triangular
