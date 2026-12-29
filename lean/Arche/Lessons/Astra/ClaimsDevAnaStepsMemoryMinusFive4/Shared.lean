import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Shared
noncomputable section
open Real Filter Topology

def d (h : ℝ) := √(9-6*h+4*h^2)
def r (h : ℝ) := -2+2*h+d h
def s (h : ℝ) := -2+2*h-d h
def weight (h : ℝ) := (exp h - r h)/(s h - r h)
def step (n : ℕ) : ℝ := 1/n

def Rule (h : ℝ) (z : ℕ → ℝ) :=
  z 0 = 1 ∧ z 1 = exp h ∧ ∀ k : ℕ, z (k+2) = (4*h-4)*z (k+1) + (5+2*h)*z k

lemma disc (h : ℝ) : 0 < d h ∧ (d h)^2 = 9-6*h+4*h^2 := by
  have H : 0 < 9-6*h+4*h^2 := by nlinarith [sq_nonneg (2*h-1.5)]
  exact ⟨sqrt_pos.mpr H,sq_sqrt H.le⟩

lemma factor (h x : ℝ) :
    x^2 + (4-4*h)*x - (5+2*h) = (x-r h)*(x-s h) := by
  unfold r s
  linear_combination (disc h).2

lemma roots {h : ℝ} (hh : 0 < h) :
    0 < r h ∧ s h < 0 ∧
      ∀ x : ℝ, x^2 + (4-4*h)*x - (5+2*h) = 0 ↔ x = r h ∨ x = s h := by
  have hd := (disc h).1
  have H := (disc h).2
  refine ⟨?_,?_,fun x => by rw [factor,mul_eq_zero,sub_eq_zero,sub_eq_zero]⟩
  · unfold r
    by_contra! e
    nlinarith [sq_le_sq₀ hd.le (show 0 ≤ 2-2*h by linarith) |>.mpr (by linarith)]
  · unfold s
    by_contra! e
    nlinarith [sq_le_sq₀ hd.le (show 0 ≤ -2+2*h by linarith) |>.mpr (by linarith)]

lemma sep (h : ℝ) : s h - r h ≠ 0 := by
  unfold s r
  linarith [(disc h).1]

lemma d0 : d 0 = 3 := by norm_num [d,show (9:ℝ) = 3^2 by norm_num]
lemma r0 : r 0 = 1 := by norm_num [r,d0]
lemma s0 : s 0 = -5 := by norm_num [s,d0]

lemma slope : Tendsto (fun h : ℝ => (s h + 5)/h) (𝓝[≠] 0) (𝓝 3) := by
  have ca : Continuous (fun h : ℝ => 3+2*h+d h) := by unfold d; fun_prop
  have ht : Tendsto (fun h : ℝ => 3+2*h+d h) (𝓝[≠] 0) (𝓝 6) := by
    have t := (ca.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    norm_num [d0] at t
    exact t
  have hu := tendsto_const_nhds (x := (18:ℝ)) |>.div ht (by norm_num)
  norm_num at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin,ht.eventually_ne (by norm_num : (6:ℝ) ≠ 0)]
    with h hn hk
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hk (show h ≠ 0 from hn)]
  unfold s
  linear_combination (disc h).2

lemma representation {h : ℝ} {z : ℕ → ℝ} (H : Rule h z) (n : ℕ) :
    z n = (1-weight h)*r h^n + weight h*s h^n := by
  have er := factor h (r h)
  have es := factor h (s h)
  rw [sub_self,zero_mul] at er
  rw [sub_self,mul_zero] at es
  induction n using Nat.twoStepInduction with
  | zero => rw [H.1]; ring
  | one =>
    rw [H.2.1,pow_one,pow_one]
    unfold weight
    have := sep h
    field_simp
    ring
  | more k h0 h1 =>
    rw [H.2.2 k,h0,h1,pow_add,pow_add,pow_succ,pow_succ]
    linear_combination -(1-weight h)*r h^k*er - weight h*s h^k*es

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive4.Shared
