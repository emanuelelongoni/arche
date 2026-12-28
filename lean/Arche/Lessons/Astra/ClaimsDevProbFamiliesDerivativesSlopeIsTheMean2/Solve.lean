import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Solve

open Real

def StrictPeak (D : Set ℝ) (f : ℝ → ℝ) (a : ℝ) :=
  a ∈ D ∧ ∀ t ∈ D, t ≠ a → f t < f a

noncomputable def poisson (t : ℝ) (n : ℕ) := exp (-t) * t ^ n / n.factorial
noncomputable def gaussian (m x : ℝ) := exp (-((x-m)^2)/2) / sqrt (2 * π)
noncomputable def lamp (t x : ℝ) := t * exp (-t * x)
def coin (t : ℝ) := t^3 * (1-t)^9

private lemma tangent {t a : ℝ} (ha : 0 < a) (ht : t ≠ a) :
    t < a * exp (t/a - 1) := by
  rw [mul_comm, ← div_lt_iff₀ ha]
  have h := add_one_lt_exp (sub_ne_zero.mpr (show t/a ≠ 1 from fun e => ht (by field_simp at e; exact e)))
  simpa using h

private lemma peak {t a : ℝ} (ha : 0 < a) (ht : t ≠ a) :
    t * exp (-t/a) < a * exp (-a/a) := by
  calc
    _ < (a * exp (t/a - 1)) * exp (-t/a) :=
      mul_lt_mul_of_pos_right (tangent ha ht) (exp_pos _)
    _ = _ := by
      rw [mul_assoc, ← exp_add, show t/a - 1 + -t/a = -a/a by
        field_simp
        ring]

private lemma calls (t : ℝ) :
    poisson t 2 * poisson t 0 * poisson t 4 * poisson t 6 =
      (t * exp (-t/3))^12 / 34560 := by
  rw [mul_pow, ← exp_natCast_mul,
    show (↑(12:ℕ):ℝ) * (-t/3) = (↑(4:ℕ):ℝ) * (-t) by push_cast; ring,
    exp_natCast_mul]
  norm_num [poisson, Nat.factorial]
  ring

private lemma normal (m : ℝ) :
    gaussian m 1 * gaussian m 2 * gaussian m 6 =
      exp (-7 - 3*(m-3)^2/2) / (sqrt (2*π))^3 := by
  unfold gaussian
  rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add]
  congr 1
  · congr 1
    ring
  · ring

private lemma times (t : ℝ) :
    lamp t 2 * lamp t 4 = (t * exp (-t/(1/3)))^2 := by
  unfold lamp
  rw [mul_mul_mul_comm, ← exp_add, sq, mul_mul_mul_comm t (exp (-t/(1/3))),
    ← exp_add, show -t * 2 + -t * 4 = -t/(1/3) + -t/(1/3) by ring]

private lemma tosses {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hne : t ≠ 1/4) :
    coin t < coin (1/4) := by
  have htail : 1-t < 3/4 * exp ((1-t)/(3/4)-1) :=
    tangent (by norm_num) (by intro e; apply hne; linarith)
  calc
    coin t ≤ t^3 * (3/4 * exp ((1-t)/(3/4)-1))^9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) htail.le _)
        (pow_nonneg ht.1 _)
    _ < (1/4 * exp (t/(1/4)-1))^3 * (3/4 * exp ((1-t)/(3/4)-1))^9 :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (tangent (by norm_num) hne) ht.1
        (by decide)) (by positivity)
    _ = coin (1/4) := by
      rw [mul_pow, mul_pow, mul_mul_mul_comm, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
      push_cast
      rw [show 3 * (t/(1/4)-1) + 9 * ((1-t)/(3/4)-1) = 0 by ring, exp_zero]
      norm_num [coin]

theorem solve_the_equation :
    StrictPeak (Set.Ici 0) (fun t => poisson t 2 * poisson t 0 * poisson t 4 * poisson t 6) 3 ∧
    StrictPeak Set.univ (fun m => gaussian m 1 * gaussian m 2 * gaussian m 6) 3 ∧
    StrictPeak (Set.Ioi 0) (fun t => lamp t 2 * lamp t 4) (1/3) ∧
    StrictPeak (Set.Icc 0 1) coin (1/4) ∧
    (2+0+4+6 : ℝ)/4 = 3 ∧ (1+2+6 : ℝ)/3 = 3 ∧
    (2+4 : ℝ)/2 = 1/(1/3) ∧ (3:ℝ)/12 = 1/4 := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨Set.mem_univ _, ?_⟩, ⟨by norm_num, ?_⟩,
    ⟨by norm_num, fun _ => tosses⟩, by norm_num⟩
  · intro t ht hne
    change 0 ≤ t at ht
    simp only [calls]
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (peak (by norm_num) hne)
      (by positivity) (by decide)) (by norm_num)
  · intro m _ hne
    simp only [normal]
    apply div_lt_div_of_pos_right _ (by positivity)
    apply exp_lt_exp.mpr
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · intro t ht hne
    change 0 < t at ht
    simp only [times]
    exact pow_lt_pow_left₀ (peak (by norm_num) hne) (by positivity) (by decide)

end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Solve
