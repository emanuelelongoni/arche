import Mathlib

namespace Arche.Lessons.Astra.NtOscillation2.FiniteTable
open Set MeasureTheory

/-- Move to the last prime at or below the argument. The count stays constant
and the integral can only decrease in this move. -/
theorem reduce (C : ℝ) (h : ∀ p : ℕ, Nat.Prime p → p ≤ 10^7 →
    (Nat.primeCounting p : ℝ) < C + ∫ u in (2:ℝ)..(p:ℝ), 1 / Real.log u)
    (x : ℝ) (hx : 2 ≤ x) (ht : x ≤ 10^7) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) < C + ∫ u in (2:ℝ)..x, 1 / Real.log u := by
  let S := Nat.primesLE ⌊x⌋₊
  have hs : S.Nonempty :=
    ⟨2,Nat.mem_primesLE.mpr ⟨Nat.le_floor (by simpa using hx),Nat.prime_two⟩⟩
  let p := S.max' hs
  have hp : p ∈ S := S.max'_mem hs
  obtain ⟨hle,prime⟩ := Nat.mem_primesLE.mp hp
  have eq : S = Nat.primesLE p := by
    ext q
    exact ⟨fun hq => Nat.mem_primesLE.mpr ⟨S.le_max' q hq,Nat.prime_of_mem_primesLE hq⟩,
      fun hq => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hq).trans hle,
        Nat.prime_of_mem_primesLE hq⟩⟩
  have e : Nat.primeCounting ⌊x⌋₊ = Nat.primeCounting p := by
    rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting p]
    exact congrArg Finset.card eq
  have hp' : (p:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hle
  have hm : p ≤ 10^7 := by exact_mod_cast hp'.trans ht
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast prime.two_le
  rw [e]
  refine (h p prime hm).trans_le (add_le_add le_rfl ?_)
  refine intervalIntegral.integral_mono_interval le_rfl h2 hp' ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact div_nonneg zero_le_one (Real.log_nonneg (by linarith [hu.1]))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact continuousOn_const.div (Real.continuousOn_log.mono (fun u hu =>
      show u ≠ 0 by linarith [hu.1])) (fun u hu => (Real.log_pos (by linarith [hu.1])).ne')

end Arche.Lessons.Astra.NtOscillation2.FiniteTable
