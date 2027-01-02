import Mathlib
import Arche.Lessons.Approximation.Dirichlet

/-! The test for irrationality by small multiples (`nt.irrational.test`). -/

namespace Arche.Lessons.Next.N5Irrational.Test

/-- Step 1: for `α = a/b` a number `qα - p` that is not zero is at least `1/b` in absolute value. -/
lemma gap {α : ℝ} {a b : ℤ} (hb : 1 ≤ b) (h : α = a / b) (p q : ℤ) (hne : q * α - p ≠ 0) :
    1 / (b : ℝ) ≤ |q * α - p| := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : q * α - p = ((q * a - p * b : ℤ) : ℝ) / b := by
    rw [h]; push_cast; field_simp
  have num : q * a - p * b ≠ 0 := by
    intro z; rw [e, z] at hne; simp at hne
  rw [e, abs_div, abs_of_pos b0]
  gcongr
  exact_mod_cast Int.one_le_abs num

/-- Step 2: Dirichlet's theorem gives small multiples of an irrational number. -/
lemma small {α : ℝ} (h : Irrational α) {ε : ℝ} (he : 0 < ε) :
    ∃ p q : ℤ, 0 < |q * α - p| ∧ |q * α - p| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  have hN : 1 / (((n + 1 : ℕ) : ℝ) + 1) < ε := by
    refine lt_of_le_of_lt ?_ hn
    push_cast
    gcongr
    linarith
  obtain ⟨p, q, hq, -, hd, -⟩ :=
    Arche.Lessons.Approximation.Dirichlet.pigeonholes α (n + 1) (by omega)
  refine ⟨p, q, abs_pos.mpr fun z => ?_, hd.trans_lt hN⟩
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  exact h ⟨(p : ℚ) / q, by push_cast; rw [div_eq_iff q0]; linarith⟩

/-- `nt.irrational.test.proof`. The criterion, and the least distance `1/b` for a fraction `a/b`. -/
theorem test (α : ℝ) :
    (Irrational α ↔ ∀ ε : ℝ, 0 < ε → ∃ p q : ℤ, 0 < |q * α - p| ∧ |q * α - p| < ε) ∧
    ∀ a b : ℤ, 1 ≤ b → α = a / b → ∀ p q : ℤ, q * α - p ≠ 0 → 1 / (b : ℝ) ≤ |q * α - p| := by
  refine ⟨⟨fun h ε he => small h he, ?_⟩, fun a b hb h p q => gap hb h p q⟩
  rintro h ⟨r, hr⟩
  have hd : (1 : ℤ) ≤ r.den := by exact_mod_cast r.den_pos
  have hα : α = (r.num : ℝ) / ((r.den : ℤ) : ℝ) := by
    rw [← hr]; exact_mod_cast (Rat.num_div_den r).symm
  obtain ⟨p, q, h0, h1⟩ := h (1 / ((r.den : ℤ) : ℝ)) (by
    have : (0 : ℝ) < ((r.den : ℤ) : ℝ) := by exact_mod_cast r.den_pos
    positivity)
  exact absurd (gap hd hα p q (abs_pos.mp h0)) (not_le.mpr h1)

/-- The numbers `0, 3, 33, 333, …`. -/
def threes : ℕ → ℕ
  | 0 => 0
  | n + 1 => 10 * threes n + 3

/-- The remark: with `P n = 33…3` (`n` digits) the fractions `P n / 10^n` tend to `1/3`, but
`10^n · 1/3 - P n` is `1/3` for every `n`. -/
theorem remark : ∃ P : ℕ → ℕ, P 0 = 0 ∧ (∀ n, P (n + 1) = 10 * P n + 3) ∧
    (∀ n, (10 : ℝ) ^ n * (1 / 3) - P n = 1 / 3) ∧
    Filter.Tendsto (fun n => (P n : ℝ) / 10 ^ n) Filter.atTop (nhds (1 / 3)) := by
  have hs (n) : threes (n + 1) = 10 * threes n + 3 := rfl
  have hP (n : ℕ) : (10 : ℝ) ^ n * (1 / 3) - (threes n : ℝ) = 1 / 3 := by
    induction n with
    | zero => simp [threes]
    | succ n ih => rw [hs]; push_cast; rw [pow_succ]; linarith
  refine ⟨threes, rfl, hs, hP, ?_⟩
  have e : (fun n : ℕ => (threes n : ℝ) / 10 ^ n) =
      fun n : ℕ => 1 / 3 - 1 / 3 * (1 / 10 : ℝ) ^ n := by
    funext n
    have : (threes n : ℝ) = 10 ^ n * (1 / 3) - 1 / 3 := by linarith [hP n]
    rw [this, one_div_pow]; field_simp
  rw [e]
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num)).const_mul (1 / 3)).const_sub (1 / 3)
  rwa [mul_zero, sub_zero] at t

end Arche.Lessons.Next.N5Irrational.Test
