import Arche.Lessons.FourierPointwise.FejerPolynomials
import Arche.Lessons.FourierSeries.Divergence
open Arche.Lessons.FourierPointwise.Shared Arche.Lessons.FourierPointwise.Kernel
open Arche.Lessons.FourierPointwise.FejerPolynomials
open scoped Real Topology
open MeasureTheory Filter Set intervalIntegral
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.Block

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    (∀ x, Q n x = ∑ k ∈ Finset.range n,
      (wave (2*n - (k+1)) x - wave (2*n + (k+1)) x) / (k+1)) ∧
    (∀ x, ‖Q n x‖ ≤ 2 * π) ∧ Q n 0 = 0 ∧ S (Q n) (2*n) 0 = H n ∧
    Real.log n < H n := by
  refine ⟨fun x => ?_,Q_bound n,Q_zero n,S_middle n,?_⟩
  · rw [Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [← mul_div_assoc, mul_sub, wave_mul, wave_mul, ← sub_eq_add_neg]
  · have h := log_add_one_le_harmonic n
    have e : ((harmonic n : ℚ) : ℝ) = H n := by simp [harmonic, H]
    rw [e] at h
    exact (Real.log_lt_log (by exact_mod_cast hn : (0 : ℝ) < n)
      (by exact_mod_cast n.lt_succ_self)).trans_le h

end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum1.Block
