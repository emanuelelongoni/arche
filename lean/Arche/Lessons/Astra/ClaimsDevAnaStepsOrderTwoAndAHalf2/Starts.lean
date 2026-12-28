import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Starts

noncomputable section

def admissible (f : ℝ → ℝ) : Prop := ∀ x w, |f x - f w| ≤ 2 * |x - w|

def step (f : ℝ → ℝ) (x : ℝ) := x + (1/10) * f x

def gap (f : ℝ → ℝ) (n : ℕ) (x w : ℝ) := |(step f)^[n] x - (step f)^[n] w|

private lemma one {f : ℝ → ℝ} (hf : admissible f) (x w : ℝ) :
    |step f x - step f w| ≤ 1.2 * |x - w| := by
  calc
    _ = |(x - w) + 1/10 * (f x - f w)| := by unfold step; congr 1; ring
    _ ≤ |x - w| + |1/10 * (f x - f w)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/10)]
      linarith [hf x w]

private lemma many {f : ℝ → ℝ} (hf : admissible f) (x w : ℝ) (n : ℕ) :
    gap f n x w ≤ 1.2 ^ n * |x - w| := by
  unfold gap
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (one hf _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private lemma linear (k : ℝ) (hk : |k| = 2) (x w : ℝ) :
    admissible (fun y => k*y) ∧
    ∀ n : ℕ, gap (fun y => k*y) n x w = |1 + k/10| ^ n * |x - w| := by
  constructor
  · intro a b
    change |k * a - k * b| ≤ _
    rw [← mul_sub, abs_mul, hk]
  · intro n
    unfold gap
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih,
        ← abs_mul]
      congr 1
      unfold step
      ring

theorem two_starts (x w d : ℝ) (hd : 0 < d) (he : |x - w| = d) :
    (∀ f, admissible f → gap f 1 x w ≤ 1.2*d ∧ gap f 10 x w ≤ 1.2^10*d ∧
      gap f 10 x w ≤ Real.exp 2 * d) ∧
    (1.2 : ℝ)^10 ≤ Real.exp 2 ∧
    (6.19 : ℝ) < 1.2^10 ∧ (1.2 : ℝ)^10 < 6.20 ∧
    admissible (fun y => 2*y) ∧
    (∀ n, gap (fun y => 2*y) n x w = 1.2^n*d) ∧ 3*d < gap (fun y => 2*y) 10 x w ∧
    admissible (fun y => -2*y) ∧
    (∀ n, gap (fun y => -2*y) n x w = 0.8^n*d) ∧ gap (fun y => -2*y) 10 x w < d := by
  have hex : (1.2 : ℝ)^10 ≤ Real.exp 2 := by
    calc
      _ ≤ Real.exp 0.2 ^ 10 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 0.2]) _
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
  obtain ⟨hp, hpos⟩ := linear 2 (by norm_num) x w
  obtain ⟨hm, hneg⟩ := linear (-2) (by norm_num) x w
  rw [he, show |1 + (2 : ℝ)/10| = 1.2 by norm_num] at hpos
  rw [he, show |1 + (-2 : ℝ)/10| = 0.8 by norm_num] at hneg
  refine ⟨?_, hex, by norm_num, by norm_num, hp, hpos, ?_, hm, hneg, ?_⟩
  · intro f hf
    have hten := many hf x w 10
    rw [he] at hten
    refine ⟨?_, hten, hten.trans (mul_le_mul_of_nonneg_right hex hd.le)⟩
    simpa only [pow_one, he] using (many hf x w 1)
  · rw [hpos]
    exact mul_lt_mul_of_pos_right (by norm_num) hd
  · rw [hneg]
    exact mul_lt_of_lt_one_left hd (by norm_num)

end

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Starts
