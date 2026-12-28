import Arche.Lessons.Astra.AnaGridComputation1.Reach
namespace Arche.Lessons.Astra.AnaGridComputation1.HeatReach
open MeasureTheory Set Real Filter Topology Reach
noncomputable section

def kernel (t x y : ℝ) := (√(4*π*t))⁻¹ * exp (-((x-y)^2)/(4*t))

theorem certificate (p : ℕ) (_hp : 1 ≤ p) (a : ℝ → ℤ → ℝ) (h : ℝ → ℝ)
    (k₀ : ℝ) (hk : 0 < k₀) (hh : ∀ k ∈ Ioc 0 k₀, 0 < h k)
    (x t : ℝ) (ht : 0 < t)
    (conv : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → 0 ≤ f →
      Tendsto (fun n : ℕ => (step p p (a (t/n)) (h (t/n)))^[n] f x)
        atTop (𝓝 (∫ y, kernel t x y * f y))) :
    Tendsto (fun n : ℕ => (t/n)/h (t/n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let R := p*t/ε
  let z := x+R+1
  obtain ⟨f,hf,hc,hd,hn,one⟩ := bump (Icc (x-R) (x+R)) isClosed_Icc z
    (fun hz => by have b := hz.2; unfold z at b; linarith)
  have kc : Continuous (fun y => kernel t x y * f y) := by
    unfold kernel
    have := hd.continuous
    fun_prop
  have kp (y : ℝ) : 0 < kernel t x y := by unfold kernel; positivity
  have pos : 0 < ∫ y, kernel t x y * f y := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := z) kc
      (kc.integrable_of_hasCompactSupport (hc.mul_left))
    · exact fun y => mul_nonneg (kp y).le (hn y)
    · simp [one, (kp z).ne']
  have small : Tendsto (fun n : ℕ => t/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, small.eventually (gt_mem_nhds hk),
    (conv f hd.continuous hc hn).eventually (lt_mem_nhds pos)] with n npos ns b
  have n' : (0:ℝ) < n := by exact_mod_cast npos
  have h' := hh (t/n) ⟨by positivity, le_of_lt ns⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  by_contra! bad
  have bound : p*(n*h (t/n)) ≤ R := by
    apply (le_div_iff₀ he).mpr
    have e := (le_div_iff₀ h').mp bad
    have w := (le_div_iff₀ n').mp e
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have v := localize p p (a (t/n)) _ h' n f 0 x
    (hf.mono (Icc_subset_Icc (by linarith) (by linarith)))
  rw [vanish] at v
  exact (ne_of_gt b) v

end
end Arche.Lessons.Astra.AnaGridComputation1.HeatReach
