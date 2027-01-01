import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaTauberianMethodsDoublingForEver1.Table

open Filter Topology

noncomputable def table (p : ℝ) (s : ℕ → ℝ) (n : ℕ) :=
  p * s n + (1 - p) * s (n + 1)

noncomputable def sums (z : ℝ) (n : ℕ) := ∑ k ∈ Finset.range (n + 1), z ^ k

private lemma diff (p z : ℝ) (n : ℕ) :
    table p (sums z) (n + 1) - table p (sums z) n = (p + (1-p)*z) * z^(n+1) := by
  have step (i : ℕ) : sums z (i+1) = sums z i + z^(i+1) := Finset.sum_range_succ _ _
  unfold table
  rw [step (n+1), step n, pow_succ z (n+1)]
  ring

/-- Unless the weights cancel the geometric factor, successive differences
stay bounded away from zero, including at the alternating endpoint. -/
theorem certificate (p : ℝ) :
    (∀ (s : ℕ → ℝ) (l : ℝ), Tendsto s atTop (𝓝 l) → Tendsto (table p s) atTop (𝓝 l)) ∧
    ∀ z : ℝ, 1 ≤ |z| → z ≠ 1 →
      (Tendsto (table p (sums z)) atTop (𝓝 (1 / (1 - z))) ↔ p = z / (z - 1)) ∧
      (p = z / (z - 1) → ∀ n, table p (sums z) n = 1 / (1 - z)) ∧
      (p ≠ z / (z - 1) → ∀ l : ℝ, ¬ Tendsto (table p (sums z)) atTop (𝓝 l)) := by
  constructor
  · intro s l h
    have h' : Tendsto (fun n => s (n+1)) atTop (𝓝 l) := (tendsto_add_atTop_iff_nat 1).mpr h
    have ht := (h.const_mul p).add (h'.const_mul (1-p))
    rw [show p*l + (1-p)*l = l by ring] at ht
    exact ht
  intro z hz hne
  have coeff : p = z / (z-1) ↔ p + (1-p)*z = 0 := by
    rw [eq_div_iff (sub_ne_zero.mpr hne)]
    constructor <;> intro h <;> linarith
  have stationary (hp : p = z / (z-1)) (n : ℕ) : table p (sums z) n = 1 / (1-z) := by
    induction n with
    | zero =>
      rw [eq_div_iff (sub_ne_zero.mpr hne.symm)]
      simp [table, sums, Finset.sum_range_succ]
      linear_combination -z * (coeff.mp hp)
    | succ n ih =>
      have hd := diff p z n
      rw [coeff.mp hp, zero_mul] at hd
      exact (sub_eq_zero.mp hd).trans ih
  have necessary (l : ℝ) (h : Tendsto (table p (sums z)) atTop (𝓝 l)) : p = z / (z-1) := by
    have h' : Tendsto (fun n => table p (sums z) (n+1)) atTop (𝓝 l) :=
      (tendsto_add_atTop_iff_nat 1).mpr h
    have hzero := (h'.sub h).abs
    rw [sub_self, abs_zero] at hzero
    apply coeff.mpr
    apply abs_nonpos_iff.mp
    apply ge_of_tendsto hzero
    apply Eventually.of_forall
    intro n
    rw [diff, abs_mul, abs_pow]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hz)
  refine ⟨⟨necessary _, fun hp => ?_⟩, stationary, fun hp l h => hp (necessary l h)⟩
  rw [funext (stationary hp)]
  exact tendsto_const_nhds

end Arche.Lessons.Astra.ClaimsDevAnaTauberianMethodsDoublingForEver1.Table
