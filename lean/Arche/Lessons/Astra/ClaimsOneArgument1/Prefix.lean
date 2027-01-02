import Mathlib.Analysis.Real.OfDigits
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsOneArgument1.Prefix

theorem decimal (P d : ℕ → ℕ) (h0 : P 0 = 0)
    (step : ∀ n, P (n+1) = 10 * P n + d n) (hd : ∀ n, d n = 1 ∨ d n = 2) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (∀ n, (Real.digits x 10 n).val = d n) ∧
      ∀ n, (P n : ℝ) < x * 10^n ∧ x * 10^n < (P n : ℝ) + 1 := by
  let a : ℕ → Fin 10 := fun n => ⟨d n, by have := hd n; omega⟩
  let x := Real.ofDigits a
  have pref (n : ℕ) :
      (∑ i ∈ Finset.range n, Real.ofDigitsTerm a i) * (10:ℝ)^n = P n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,step]
      have last : Real.ofDigitsTerm a n * (10:ℝ)^(n+1) = d n := by
        simp only [Real.ofDigitsTerm,a,Nat.cast_ofNat,mul_assoc]
        rw [inv_mul_cancel₀ (by positivity),mul_one]
      rw [last,pow_succ,← mul_assoc,ih]
      push_cast
      ring
  have bounds (n : ℕ) : (P n : ℝ) < x * 10^n ∧ x * 10^n < (P n : ℝ) + 1 := by
    let t := fun i => a (i + (n+1))
    have hx : x * 10^(n+1) = P (n+1) + Real.ofDigits t := by
      unfold x
      rw [Real.ofDigits_eq_sum_add_ofDigits a (n+1),add_mul,pref]
      norm_num
      rw [mul_right_comm,inv_mul_cancel₀ (by positivity),one_mul]
    rw [step,pow_succ,← mul_assoc] at hx
    push_cast at hx
    have lo := Real.ofDigits_nonneg t
    have hi := Real.ofDigits_le_one t
    rcases hd n with h|h <;> rw [h] at hx <;> norm_num at hx <;> constructor <;> linarith
  obtain ⟨lo,hi⟩ := bounds 0
  simp only [h0,Nat.cast_zero,pow_zero,mul_one,zero_add] at lo hi
  refine ⟨x,lo,hi,?_,bounds⟩
  intro n
  obtain ⟨hl,hu⟩ := bounds (n+1)
  have h : ⌊x * 10^(n+1)⌋₊ = P (n+1) := Nat.floor_eq_iff (by positivity) |>.mpr ⟨hl.le,hu⟩
  simp only [Real.digits,Fin.val_ofNat,Nat.cast_ofNat,h,step]
  have := hd n
  omega

end Arche.Lessons.Astra.ClaimsOneArgument1.Prefix
