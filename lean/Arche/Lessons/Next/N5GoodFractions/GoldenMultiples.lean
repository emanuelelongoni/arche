import Arche.Lessons.Next.N5GoodFractions.Quotients
import Arche.Lessons.Next.N5GoodFractions.SameEnd

/-! Multiples of the golden number (`x.nt.good-fractions.golden-multiples.solution`). As in the
imported files `a x k` is the partial quotient `a_k` of `x`. -/

namespace Arche.Lessons.Next.N5GoodFractions.GoldenMultiples

open Arche.Lessons.Approximation.ContinuedFraction
open Real (goldenRatio)

/-- All partial quotients of the golden number are `1`. -/
lemma ones (k : ℕ) : a goldenRatio k = 1 := by
  have g := Real.one_lt_goldenRatio
  refine ((Quotients.chain (X := fun _ => goldenRatio) (s := fun _ => 1) (fun _ => ?_)
    fun _ => g).2 k).2
  have e : 1/goldenRatio = goldenRatio - 1 :=
    (div_eq_iff (by positivity)).mpr (by linear_combination -Real.goldenRatio_sq)
  rw [e]; push_cast; ring

/-- Step 1. The two numbers have the same digits from some place on, which gives a matrix. -/
lemma matrix {n : ℕ} (hn : 1 ≤ n) (h : ∃ K, ∀ k ≥ K, a (n*goldenRatio) k = 1) :
    ∃ a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) ∧
      n*goldenRatio = (a*goldenRatio + b)/(c*goldenRatio + d) := by
  obtain ⟨K, hK⟩ := h
  have I := Real.goldenRatio_irrational
  have S := SameEnd.same_end I (I.natCast_mul (m := n) (by omega))
  exact S.1.mp ⟨0, K, (S.2 0 K).mpr fun i => by rw [ones, hK _ (by omega)]⟩

/-- Step 2. The determinant is a multiple of `n`. -/
lemma determinant {n : ℕ} {a b c d : ℤ} (u : a*d - b*c = 1 ∨ a*d - b*c = -1)
    (h : n*goldenRatio = (a*goldenRatio + b)/(c*goldenRatio + d)) :
    a = n*(c+d) ∧ b = n*c ∧ a*d - b*c = n*(c*d + d^2 - c^2) := by
  have I := Real.goldenRatio_irrational
  rw [eq_div_iff (SameEnd.denominator I u)] at h
  have e : (a:ℝ)*goldenRatio + b = n*(c+d)*goldenRatio + n*c := by
    rw [← h]; linear_combination (n:ℝ)*c*Real.goldenRatio_sq
  -- the golden number is irrational, so the coefficients agree
  have A : a = n*(c+d) := by
    by_contra ne
    have ne' : ((a - n*(c+d) : ℤ):ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ne
    exact I.ne_rational (n*c - b) (a - n*(c+d))
      ((eq_div_iff ne').mpr (by push_cast; linear_combination e))
  have B : b = n*c := by
    rw [A] at e
    push_cast at e
    have : (b:ℝ) = n*c := by linarith
    exact_mod_cast this
  exact ⟨A, B, by rw [A, B]; ring⟩

/-- `x.nt.good-fractions.golden-multiples.solution`. The golden number is `[1; 1, 1, …]`, and for
`n ≥ 1` the partial quotients of its multiple by `n` are all `1` from some place on if and only if
`n = 1`. -/
theorem golden_multiples : goldenRatio = (1 + √5)/2 ∧ (∀ k, a goldenRatio k = 1) ∧
    ∀ n : ℕ, 1 ≤ n → ((∃ K, ∀ k ≥ K, a (n*goldenRatio) k = 1) ↔ n = 1) := by
  refine ⟨rfl, ones, fun n hn => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨a, b, c, d, u, e⟩ := matrix hn h
    have D := (determinant u e).2.2
    have dvd : (n:ℤ) ∣ 1 := by
      rcases u with u | u
      · exact ⟨_, u.symm.trans D⟩
      · exact (dvd_neg (α := ℤ)).mp ⟨_, u.symm.trans D⟩
    exact Nat.dvd_one.mp (by exact_mod_cast dvd)
  · rintro rfl
    exact ⟨0, fun k _ => by rw [Nat.cast_one, one_mul, ones]⟩

/-- The remark: twice the golden number is `1 + √5 = [3; 4, 4, …]`. -/
theorem remark : 2*goldenRatio = 1 + √5 ∧ a (2*goldenRatio) 0 = 3 ∧
    ∀ k, a (2*goldenRatio) (k+1) = 4 := by
  have g := Real.one_lt_goldenRatio
  have E := Real.goldenRatio_sq
  let X : ℕ → ℝ := fun n => if n = 0 then 2*goldenRatio else 2*goldenRatio + 1
  let s : ℕ → ℤ := fun n => if n = 0 then 3 else 4
  have c := (Quotients.chain (X := X) (s := s) (fun n => ?_) (fun n => ?_)).2
  · exact ⟨by rw [goldenRatio]; ring, (c 0).2, fun k => (c (k+1)).2⟩
  · have p : 2*goldenRatio + 1 ≠ 0 := by positivity
    rcases n with _ | n
    · simp only [X, s, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      field_simp
      push_cast
      linear_combination 4*E
    · simp only [X, s, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      field_simp
      push_cast
      linear_combination 4*E
  · simp only [X, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    linarith

end Arche.Lessons.Next.N5GoodFractions.GoldenMultiples
