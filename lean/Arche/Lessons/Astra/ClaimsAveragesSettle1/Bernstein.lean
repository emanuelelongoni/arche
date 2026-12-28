import Mathlib
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Bernstein
open MeasureTheory Set Real Filter Topology
noncomputable section

open Finset

def expect (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * x^k * (1-x)^(n-k) * g k

def bern (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := expect n x fun i => f (i/(n:ℝ))

lemma step (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    expect (n+1) x g = expect n x (fun k => (1-x)*g k + x*g (k+1)) := by
  unfold expect
  simp_rw [mul_add]
  rw [sum_add_distrib]
  rw [sum_range_succ' _ (n+1)]
  conv_rhs => lhs; rw [sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, tsub_zero, Nat.add_sub_add_right]
  simp_rw [add_mul, sum_add_distrib]
  conv_lhs => lhs; rhs; rw [sum_range_succ]
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, add_zero]
  have e : (∑ i ∈ Finset.range n, (n.choose (i+1):ℝ) * x^(i+1) * (1-x)^(n-i) * g (i+1)) =
      ∑ i ∈ Finset.range n, (n.choose (i+1):ℝ) * x^(i+1) * (1-x)^(n-(i+1)) * ((1-x)*g (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n-i=n-(i+1)+1 by omega,pow_succ]
    ring
  simp_rw [pow_succ, mul_assoc] at *
  rw [e]
  have q : (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * (x^i * (x * ((1-x)^(n-i)*g (i+1))))) =
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * (x^i * ((1-x)^(n-i) * (x*g (i+1)))) := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [q]
  ring

lemma mono (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {g h : ℕ → ℝ}
    (le : ∀ k ≤ n, g k ≤ h k) : expect n x g ≤ expect n x h := by
  have xp := hx.1
  have yp := sub_nonneg.mpr hx.2
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (le k (Nat.le_of_lt_succ (mem_range.mp hk))) (by positivity)

lemma rise (n : ℕ) (g : ℕ → ℝ) (up : ∀ i < n, g i ≤ g (i+1)) :
    MonotoneOn (fun x => expect n x g) (Icc 0 1) := by
  induction n generalizing g with
  | zero => intro x _ y _ _; simp [expect]
  | succ n ih =>
    intro x hx y hy h
    dsimp only
    rw [step,step]
    refine le_trans (mono n hx (h := fun i => (1-y)*g i+y*g (i+1)) ?_) (ih _ ?_ hx hy h)
    · intro i hi
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (up i (by omega)))]
    · intro i hi
      exact add_le_add (mul_le_mul_of_nonneg_left (up i (by omega)) (sub_nonneg.mpr hy.2))
        (mul_le_mul_of_nonneg_left (up (i+1) (by omega)) hy.1)

theorem rising (n : ℕ) (f : ℝ → ℝ) (hf : MonotoneOn f (Icc 0 1)) :
    MonotoneOn (bern n f) (Icc 0 1) := by
  apply rise
  intro i hi
  have p : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  push_cast
  exact hf ⟨by positivity,(div_le_one p).mpr (by linarith)⟩
    ⟨by positivity,(div_le_one p).mpr h⟩ (by gcongr; linarith)

end
end Arche.Lessons.Astra.ClaimsAveragesSettle1.Bernstein
