import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Squeeze

open Filter Topology

/-- At a small positive radius, take the first scale below it after N.
The preceding scale controls the error. No monotonicity of the scales is needed. -/
theorem half (w d : ℕ → ℝ) (g : ℝ → ℝ) (p : ∀ n, 0 < w n)
    (z : Tendsto w atTop (𝓝 0))
    (small : Tendsto (fun n => d n / w (n+1)) atTop (𝓝 0))
    (bound : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 < r → r ≤ w n → r - d n ≤ g r ∧ g r ≤ r) :
    Tendsto (fun r => g r / (2*r)) (𝓝[>] 0) (𝓝 (1/2)) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds hε))
  let M := max N 1
  have near : ∀ᶠ r : ℝ in 𝓝[>] 0, r < w M :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (p M))
  filter_upwards [near, self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  have existsBelow : ∃ k : ℕ, M ≤ k ∧ w k < r :=
    ((eventually_ge_atTop M).and (z.eventually (gt_mem_nhds hpos))).exists
  obtain ⟨n,hn,le,lt⟩ : ∃ n : ℕ, M ≤ n ∧ r ≤ w n ∧ w (n+1) < r := by
    have first := Nat.find_spec existsBelow
    have strict : M < Nat.find existsBelow := first.1.lt_of_ne (by
      intro eq
      rw [← eq] at first
      exact hr.not_ge first.2.le)
    let n := Nat.find existsBelow - 1
    have e : n+1 = Nat.find existsBelow := by unfold n; omega
    refine ⟨n,by omega,le_of_not_gt (fun h => ?_),by rw [e]; exact first.2⟩
    exact Nat.find_min existsBelow (show n < Nat.find existsBelow by omega) ⟨by omega,h⟩
  have large : N ≤ n := (le_max_left _ _).trans hn
  obtain ⟨lo,hi⟩ := bound n ((le_max_right _ _).trans hn) r hpos le
  have err : d n < ε * r := lt_trans
    ((div_lt_iff₀ (p (n+1))).mp (hN n large)) (mul_lt_mul_of_pos_left lt hε)
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    nlinarith

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Squeeze
