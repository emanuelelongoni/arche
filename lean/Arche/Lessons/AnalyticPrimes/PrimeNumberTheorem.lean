import Mathlib

namespace Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem
open Real Chebyshev Finset Filter Topology
noncomputable section

/-- nt.analytic.prime-number-theorem.proof, the two finite comparisons of step 2. -/
theorem comparisons (x e : ℝ) (hx : 1 < x) (he : 0 < e) (he' : e < 1) :
    theta x ≤ (⌊x⌋₊.primeCounting : ℝ) * log x ∧
    (1-e) * log x * (⌊x⌋₊.primeCounting - x ^ (1-e)) ≤ theta x := by
  let y := x ^ (1-e)
  have hy : 0 < y := by unfold y; positivity
  have hx' : 0 < x := by linarith
  have hlog := log_pos hx
  let s := Nat.primesLE ⌊x⌋₊
  let t := Nat.primesLE ⌊y⌋₊
  have sub : t ⊆ s := Nat.primesLE_mono (Nat.floor_mono
    (show y ≤ x from Real.rpow_le_self_of_one_le hx.le (by linarith)))
  have ht : (t.card : ℝ) ≤ y := by
    refine le_trans ?_ (Nat.floor_le hy.le)
    have h : t ⊆ Ioc 0 ⌊y⌋₊ := fun p hp =>
      mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
    exact_mod_cast (show t.card ≤ ⌊y⌋₊ by simpa using card_le_card h)
  rw [theta_eq_sum_primesLE, ← Nat.primesLE_card_eq_primeCounting]
  constructor
  · calc
      _ ≤ ∑ _p ∈ s, log x := sum_le_sum fun p hp => log_le_log
        (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
        ((Nat.le_floor_iff hx'.le).mp (Nat.mem_primesLE.mp hp).1)
      _ = _ := by simp [s]
  · have hc : ((s \ t).card : ℝ) = s.card - (t.card : ℝ) := by
      rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    calc
      _ ≤ (1-e)*log x * ((s \ t).card : ℝ) := by
        rw [hc]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (by positivity)
      _ = ∑ _p ∈ s \ t, (1-e)*log x := by simp [mul_comm]
      _ ≤ ∑ p ∈ s \ t, log p := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
        have hlt : ⌊y⌋₊ < p := lt_of_not_ge fun h =>
          h₂ (Nat.mem_primesLE.mpr ⟨h,(Nat.mem_primesLE.mp h₁).2⟩)
        rw [← log_rpow hx']
        exact log_le_log hy ((Nat.floor_lt hy.le).mp hlt).le
      _ ≤ ∑ p ∈ s, log p := sum_le_sum_of_subset_of_nonneg sdiff_subset
        fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)

end
end Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem
