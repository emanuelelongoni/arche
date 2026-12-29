import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation3.Explosion
open Filter
open scoped Topology
noncomputable section

def z (h : ℝ) (k : ℕ) := h/6 * (1 - (-5:ℝ)^k)

lemma rule (h : ℝ) : z h 0 = 0 ∧ z h 1 = h ∧
    ∀ k, z h (k+2) = -4*z h (k+1) + 5*z h k := by
  refine ⟨by simp [z], by unfold z;ring, fun k => ?_⟩
  simp only [z,pow_succ]
  ring

lemma growth (n : ℕ) : 4*(n:ℝ)^2 + 1 ≤ (5:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (5:ℝ)]
    push_cast
    have aux : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    nlinarith

lemma lower (n : ℕ) : 4*(n:ℝ)^2 ≤ |1 - (-5:ℝ)^n| := by
  have h := abs_sub_abs_le_abs_sub ((-5:ℝ)^n) 1
  rw [abs_pow,abs_sub_comm] at h
  norm_num at h
  linarith [growth n]

lemma worse (n : ℕ) (hn : 0 < n) :
    |z (1/n) n| < |z (1/(↑(2*n):ℝ)) (2*n)| := by
  have h1 : 0 < |1 - (-5:ℝ)^n| := lt_of_lt_of_le (by positivity) (lower n)
  have h2 : 2 < |1 + (-5:ℝ)^n| := by
    have h := abs_sub_abs_le_abs_sub ((-5:ℝ)^n) (-1)
    rw [abs_pow,sub_neg_eq_add, add_comm _ (1:ℝ)] at h
    norm_num at h
    have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [growth n]
  unfold z
  rw [show (-5:ℝ)^(2*n) = ((-5:ℝ)^n)^2 by rw [mul_comm,pow_mul],
    show 1 - ((-5:ℝ)^n)^2 = (1-(-5:ℝ)^n)*(1+(-5:ℝ)^n) by ring]
  push_cast
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1 / (n:ℝ) / 6),
    abs_of_pos (by positivity : 0 < 1 / (2*(n:ℝ)) / 6)]
  field_simp
  nlinarith

theorem certificate :
    ((-5:ℝ) + 4 + 1 = 0 ∧ 4 + 2*1 = (2:ℝ) + 4) ∧
    (∀ w : ℂ, w^2 + 4*w - 5 = 0 ↔ w = 1 ∨ w = -5) ∧
    (1 < ‖(-5:ℂ)‖) ∧
    (∀ h : ℝ, z h 0 = 0 ∧ z h 1 = h ∧
      ∀ k, z h (k+2) = -4*z h (k+1) + 5*z h k) ∧
    (∀ h : ℝ, ∀ x : ℕ → ℝ, x 0 = 0 → x 1 = h →
      (∀ k, x (k+2) = -4*x (k+1) + 5*x k) →
      ∀ k, x k = h/6 * (1 - (-5:ℝ)^k)) ∧
    Tendsto (fun n : ℕ => z (1/n) 0) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => z (1/n) 1) atTop (𝓝 0) ∧
    (∀ n : ℕ, z (1/n) n = (1-(-5:ℝ)^n)/(6*n)) ∧
    Tendsto (fun n : ℕ => |z (1/n) n|) atTop atTop ∧
    ∀ n : ℕ, 0 < n → |z (1/n) n| < |z (1/(↑(2*n):ℝ)) (2*n)| := by
  refine ⟨by norm_num,?_,by norm_num,rule,?_,?_,?_,?_,?_,worse⟩
  · intro w
    rw [show w^2 + 4*w - 5 = (w-1)*(w-(-5)) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  · intro h x h0 h1 recu k
    change x k = z h k
    induction k using Nat.twoStepInduction with
    | zero => exact h0.trans (rule h).1.symm
    | one => exact h1.trans (rule h).2.1.symm
    | more k ih jh => rw [recu, ih, jh, (rule h).2.2 k]
  · simp only [(rule _).1]
    exact tendsto_const_nhds
  · simp only [(rule _).2.1]
    exact tendsto_one_div_atTop_nhds_zero_nat
  · intro n;unfold z; ring
  · apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const
      (by norm_num : (0:ℝ) < 2/3))
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (n:ℝ) * (2/3) ≤ |z (1/n) n|
    rw [z,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ)/6)]
    calc
      _ = 1/(n:ℝ)/6 * (4*(n:ℝ)^2) := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (lower n) (by positivity)

end
end Arche.Lessons.Astra.AnaStepsComputation3.Explosion
