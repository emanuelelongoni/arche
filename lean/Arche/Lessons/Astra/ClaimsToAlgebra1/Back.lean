import Mathlib
namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Back
open MeasureTheory Set Real Filter Topology
noncomputable section

def term (c : ℝ) (v : ℕ → ℝ) (n i : ℕ) := (-1/c)^i / c * v (n+i+1)

theorem certificate (c ε : ℝ) (hc : 1 < c) (he : 0 ≤ ε)
    (u v w : ℕ → ℝ) (N n : ℕ) (hu : ∀ m ≥ N, u m = 0)
    (hv : ∀ m, v (m+1) = u (m+1) + c * u m) (hw : ∀ m, |w m - v m| ≤ ε) :
    HasSum (term c v n) (u n) ∧ Summable (term c w n) ∧
    |(∑' i, term c w n i) - u n| ≤ ε/(c-1) := by
  have cp : 0 < c := by linarith
  have h : HasSum (term c v n) (u n) := by
    have eq (i : ℕ) : term c v n i = (-1/c)^i * u (n+i) -
        (-1/c)^(i+1) * u (n+(i+1)) := by
      unfold term
      rw [hv, pow_succ, Nat.add_assoc]
      field_simp
      ring
    have hf : HasSum (term c v n) (∑ i ∈ Finset.range N, term c v n i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        simp only [Finset.mem_range] at hi
        rw [eq,hu _ (by omega), hu _ (by omega)]
        ring
    simp_rw [eq] at hf ⊢
    rw [Finset.sum_range_sub' (fun i => (-1/c)^i * u (n+i)),hu _ (by omega)] at hf
    simpa using hf
  have r : 1/c < 1 := (div_lt_iff₀ cp).mpr (by linarith)
  have g := (hasSum_geometric_of_lt_one (by positivity) r).mul_right (ε/c)
  have bound (i : ℕ) : ‖term c w n i - term c v n i‖ ≤ (1/c)^i * (ε/c) := by
    unfold term
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_div, abs_pow,abs_div,
      abs_neg,abs_one,abs_of_pos cp]
    exact (mul_le_mul_of_nonneg_left (hw _) (by positivity)).trans_eq (by ring)
  have hs := Summable.of_norm_bounded g.summable bound
  have sw : Summable (term c w n) := by simpa using hs.add h.summable
  refine ⟨h,sw,?_⟩
  rw [← h.tsum_eq, ← sw.tsum_sub h.summable, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs.norm).trans
  apply (hs.norm.tsum_le_tsum bound g.summable).trans_eq
  rw [g.tsum_eq]
  field_simp
  ring

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Back
