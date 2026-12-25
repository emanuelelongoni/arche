import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FilmWithoutAClock.Claim3

/-!
Certificate for the claim `m3` of `dev.phys.observers.scale-free.film-without-a-clock`, stated in the
section "Listen to the exponent". The way of the fall is `s(t) = a t^p` with `a, p > 0`.
-/

/-- The time in which the way `h` is covered. -/
noncomputable def time (a p h : ℝ) : ℝ := (h / a) ^ (1 / p)

/-- The pause between the arrivals from the heights `b k²` and `b (k + 1)²`. -/
noncomputable def gap (a p b : ℝ) (k : ℕ) : ℝ :=
  time a p (b * ((k + 1 : ℕ) : ℝ) ^ 2) - time a p (b * (k : ℝ) ^ 2)

/-- The arrival from the height `b k²` is at `(b/a)^(1/p) k^(2/p)`. -/
lemma time_square {a p b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    time a p (b * (k : ℝ) ^ 2) = (b / a) ^ (1 / p) * (k : ℝ) ^ (2 / p) := by
  rw [time, mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

lemma gap_eq {a p b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    gap a p b k = (b / a) ^ (1 / p) * (((k : ℝ) + 1) ^ (2 / p) - (k : ℝ) ^ (2 / p)) := by
  rw [gap, time_square ha hb, time_square ha hb, mul_sub]
  push_cast
  ring

/-- Claim `m3`. (1) For `h > 0` the time `(h/a)^(1/p)` is positive, and it is the only `t > 0` with
`a t^p = h`. (2) For the heights `b k²`, `k ≥ 1`, in particular for `k = 1, 2, 3, 4`, the times are
one and the same positive number times `k^(2/p)`. (3) The gaps between successive times are equal if
`p = 2`, grow strictly with `k` if `p < 2`, and fall strictly if `p > 2`. (4) With `s = (g/2) t²` and
`g = 9.8` the time for `0.1` lies between `0.142` and `0.143`, and the time for `0.105` is later, by
less than `0.004`. -/
theorem certificate :
    (∀ a p : ℝ, 0 < a → 0 < p →
      (∀ h : ℝ, 0 < h → 0 < time a p h ∧ ∀ t : ℝ, 0 < t → (a * t ^ p = h ↔ t = time a p h)) ∧
      ∀ b : ℝ, 0 < b →
        (∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → time a p (b * (k : ℝ) ^ 2) = c * (k : ℝ) ^ (2 / p)) ∧
        (p = 2 → ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → gap a p b j = gap a p b k) ∧
        (p < 2 → ∀ j k : ℕ, 1 ≤ j → j < k → gap a p b j < gap a p b k) ∧
        (2 < p → ∀ j k : ℕ, 1 ≤ j → j < k → gap a p b k < gap a p b j)) ∧
    ∀ t t' : ℝ, 0 < t → 0 < t' → 9.8 / 2 * t ^ 2 = 0.1 → 9.8 / 2 * t' ^ 2 = 0.105 →
      t = time (9.8 / 2) 2 0.1 ∧ t' = time (9.8 / 2) 2 0.105 ∧
      0.142 < t ∧ t < 0.143 ∧ t < t' ∧ t' - t < 0.004 := by
  have main (a p : ℝ) (ha : 0 < a) (hp : 0 < p) (h : ℝ) (hh : 0 < h) :
      0 < time a p h ∧ ∀ t : ℝ, 0 < t → (a * t ^ p = h ↔ t = time a p h) := by
    refine ⟨Real.rpow_pos_of_pos (div_pos hh ha) _, fun t ht => ?_⟩
    rw [time, one_div, Real.eq_rpow_inv ht.le (div_pos hh ha).le hp.ne', eq_div_iff ha.ne',
      mul_comm]
  refine ⟨fun a p ha hp => ⟨main a p ha hp, fun b hb => ?_⟩, fun t t' ht ht' h h' => ?_⟩
  · have hc : 0 < (b / a) ^ (1 / p) := by positivity
    refine ⟨⟨_, hc, fun k _ => time_square ha hb k⟩, ?_, fun h2 j k _ hjk => ?_,
      fun h2 j k _ hjk => ?_⟩
    · rintro rfl j k _ _
      rw [gap_eq ha hb, gap_eq ha hb]
      norm_num
    · have hq : 1 < 2 / p := (one_lt_div hp).2 h2
      have step (n : ℕ) : gap a p b n < gap a p b (n + 1) := by
        rw [gap_eq ha hb, gap_eq ha hb]
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have := (strictConvexOn_rpow hq).2 (Set.mem_Ici.2 hn)
          (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ n + 2)) (by linarith)
          (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at this
        rw [show (1 / 2 * n + 1 / 2 * (n + 2) : ℝ) = n + 1 by ring] at this
        refine mul_lt_mul_of_pos_left ?_ hc
        push_cast
        rw [show ((n : ℝ) + 1 + 1) = n + 2 by ring]
        linarith
      exact strictMono_nat_of_lt_succ step hjk
    · have hq : 0 < 2 / p := by positivity
      have hq' : 2 / p < 1 := (div_lt_one hp).2 h2
      have step (n : ℕ) : gap a p b (n + 1) < gap a p b n := by
        rw [gap_eq ha hb, gap_eq ha hb]
        have hn : (0 : ℝ) ≤ n := n.cast_nonneg
        have := (Real.strictConcaveOn_rpow hq hq').2 (Set.mem_Ici.2 hn)
          (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ n + 2)) (by linarith)
          (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at this
        rw [show (1 / 2 * n + 1 / 2 * (n + 2) : ℝ) = n + 1 by ring] at this
        refine mul_lt_mul_of_pos_left ?_ hc
        push_cast
        rw [show ((n : ℝ) + 1 + 1) = n + 2 by ring]
        linarith
      exact strictAnti_nat_of_succ_lt step hjk
  · have r1 := ((main (9.8 / 2) 2 (by norm_num) two_pos 0.1 (by norm_num)).2 t ht).1
      (by rw [Real.rpow_two]; exact h)
    have r2 := ((main (9.8 / 2) 2 (by norm_num) two_pos 0.105 (by norm_num)).2 t' ht').1
      (by rw [Real.rpow_two]; exact h')
    have a1 : 0.1428 < t := lt_of_pow_lt_pow_left₀ 2 ht.le (by norm_num at *; linarith)
    have a2 : t < 0.143 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by norm_num at *; linarith)
    have a3 : t' < 0.1464 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by norm_num at *; linarith)
    have a4 : t < t' := lt_of_pow_lt_pow_left₀ 2 ht'.le (by norm_num at *; linarith)
    exact ⟨r1, r2, by linarith, a2, a4, by linarith⟩

end Arche.Developments.FilmWithoutAClock.Claim3
