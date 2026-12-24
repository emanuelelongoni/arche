import Arche.Lessons.First.W9Series.Recurrence
import Mathlib.Basic.Real.Basic

/-!
# A recurrence with a constant push

Measured from a constant solution, the recurrence has no right side.
-/

namespace Arche.Lessons.First.W9Series.Push

open Finset Polynomial Recurrence

/-! ### Step 1: the first recurrence -/

theorem first (a : ℕ → ℝ) :
    (a 0 = 0 ∧ ∀ n, 1 ≤ n → a n = 2 * a (n - 1) + 1) ↔ ∀ n, a n = 2 ^ n - 1 := by
  constructor
  · rintro ⟨h0, ha⟩ n
    -- the difference to the constant solution `-1` doubles
    have hh : ∀ n, a n + 1 = 2 ^ n := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        have := ha (n + 1) (by omega)
        rw [Nat.add_sub_cancel] at this
        rw [pow_succ, ← ih, this]
        ring
    linear_combination hh n
  · intro h
    refine ⟨by simp [h], fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, h, h, pow_succ]
    ring

/-! ### Step 2: the second recurrence -/

/-- The coefficients of `h_n = 5 h_{n-1} - 6 h_{n-2}`. -/
def coeff : Fin 2 → ℝ := ![5, -6]

theorem charPoly_eq : charPoly coeff = X ^ 2 - 5 * X + 6 := by
  have h5 : (C 5 : ℝ[X]) = 5 := rfl
  have h6 : (C 6 : ℝ[X]) = 6 := rfl
  simp only [charPoly, coeff, Fin.sum_univ_two]
  simp [h5, h6]
  ring

theorem charPoly_factor : charPoly coeff = (X - 2) * (X - 3) := by
  rw [charPoly_eq]; ring

theorem withRightSide_iff (a : ℕ → ℝ) : WithRightSide coeff (fun _ => 2) a ↔
    ∀ n, 2 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2) + 2 := by
  simp [WithRightSide, coeff, Fin.sum_univ_two, sub_eq_add_neg]

theorem second (a : ℕ → ℝ) :
    (a 0 = 0 ∧ a 1 = 3 ∧ ∀ n, 2 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2) + 2) ↔
      ∀ n, a n = 1 - 5 * 2 ^ n + 4 * 3 ^ n := by
  constructor
  · rintro ⟨h0, h1, ha⟩
    -- the difference to the constant solution `1` is homogeneous
    have hconst : WithRightSide coeff (fun _ => 2) fun _ => (1 : ℝ) := by
      rw [withRightSide_iff]; intro n _; norm_num
    have hh := sub_solution ((withRightSide_iff a).2 ha) hconst
    have hinj : Function.Injective ![(2 : ℝ), 3] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hroot : ∀ i, (charPoly coeff).IsRoot (![(2 : ℝ), 3] i) := by
      intro i
      rw [charPoly_eq]
      fin_cases i <;> norm_num [IsRoot]
    obtain ⟨w, hw, -⟩ := part_c hinj hroot hh
    obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, ∀ n, a n - 1 = u * 2 ^ n + v * 3 ^ n :=
      ⟨w 0, w 1, fun n => by simpa [Fin.sum_univ_two] using hw n⟩
    have e0 : u + v = -1 := by have := huv 0; norm_num [h0] at this; linarith
    have e1 : 2 * u + 3 * v = 2 := by have := huv 1; norm_num [h1] at this; linarith
    have hv : v = 4 := by linarith
    have hu : u = -5 := by linarith
    intro n
    have := huv n
    rw [hu, hv] at this
    linear_combination this
  · intro h
    refine ⟨by norm_num [h], by norm_num [h], fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, h, h, h]
    ring

/-! ### Step 3: no constant solution -/

/-- The sequence `a` satisfies `a_n = c a_{n-1} + d` for `n ≥ 1`. -/
def Pushed (c d : ℝ) (a : ℕ → ℝ) : Prop := ∀ n, 1 ≤ n → a n = c * a (n - 1) + d

/-- A constant sequence is a solution exactly if `(1 - c) p = d`. -/
theorem constant_iff (c d p : ℝ) : Pushed c d (fun _ => p) ↔ (1 - c) * p = d := by
  constructor
  · intro h
    linear_combination h 1 le_rfl
  · intro h n _
    linear_combination h

theorem no_constant_iff (c d : ℝ) :
    (¬ ∃ p, Pushed c d fun _ => p) ↔ c = 1 ∧ d ≠ 0 := by
  simp only [constant_iff]
  constructor
  · intro h
    have hc : c = 1 := by
      by_contra hc
      exact h ⟨d / (1 - c), mul_div_cancel₀ d (sub_ne_zero.2 (Ne.symm hc))⟩
    refine ⟨hc, fun hd => h ⟨0, by simp [hd]⟩⟩
  · rintro ⟨rfl, hd⟩ ⟨p, hp⟩
    exact hd (by simpa using hp.symm)

theorem steps_iff (d : ℝ) (a : ℕ → ℝ) : Pushed 1 d a ↔ ∀ n : ℕ, a n = a 0 + n * d := by
  constructor
  · intro h n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (n + 1) (by omega)
      rw [Nat.add_sub_cancel, ih] at this
      rw [this]
      push_cast
      ring
  · intro h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, h (k + 1), h k]
    push_cast
    ring

/-- x.comb.genfun.push.solution. The constant solutions and the formulas in (a) and (b), and the
answer to (c) with the constant solution for `c ≠ 1` and all solutions for `c = 1`. -/
theorem push :
    ((∀ p : ℝ, p = 2 * p + 1 ↔ p = -1) ∧
      ∀ a : ℕ → ℝ, (a 0 = 0 ∧ ∀ n, 1 ≤ n → a n = 2 * a (n - 1) + 1) ↔
        ∀ n, a n = 2 ^ n - 1) ∧
    ((∀ p : ℝ, p = 5 * p - 6 * p + 2 ↔ p = 1) ∧
      charPoly coeff = X ^ 2 - 5 * X + 6 ∧ charPoly coeff = (X - 2) * (X - 3) ∧
      ∀ a : ℕ → ℝ, (a 0 = 0 ∧ a 1 = 3 ∧
        ∀ n, 2 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2) + 2) ↔
          ∀ n, a n = 1 - 5 * 2 ^ n + 4 * 3 ^ n) ∧
    ((∀ c d : ℝ, (¬ ∃ p, Pushed c d fun _ => p) ↔ c = 1 ∧ d ≠ 0) ∧
      (∀ c d p : ℝ, c ≠ 1 → ((Pushed c d fun _ => p) ↔ p = d / (1 - c))) ∧
      ∀ (d : ℝ) (a : ℕ → ℝ), Pushed 1 d a ↔ ∀ n : ℕ, a n = a 0 + n * d) := by
  refine ⟨⟨fun p => ?_, first⟩, ⟨fun p => ?_, charPoly_eq, charPoly_factor, second⟩,
    no_constant_iff, fun c d p hc => ?_, steps_iff⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · rw [constant_iff, eq_div_iff (sub_ne_zero.2 (Ne.symm hc)), mul_comm]

end Arche.Lessons.First.W9Series.Push
