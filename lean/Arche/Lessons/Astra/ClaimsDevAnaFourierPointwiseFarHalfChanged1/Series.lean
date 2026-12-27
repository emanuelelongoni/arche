import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Series

open Finset Real
noncomputable section
def d (k : ℕ) : ℝ := 4*((k:ℝ)+1)^2-1
def a (k : ℕ) : ℝ := (-1)^k/(2*k+1)
lemma pos (k) : 0 < d k := by unfold d; nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem certificate :
    HasSum (fun k : ℕ => (-1:ℝ)^(k+1+1)/d k) (π/4-1/2) ∧
    HasSum (fun k : ℕ => 1/d k) (1/2) := by
  have q (k : ℕ) : 1/d k = (1/(2*(k:ℝ)+1) - 1/(2*((k:ℝ)+1)+1))/2 := by
    have h := (pos k).ne'
    field_simp
    unfold d
    ring
  have t : Tendsto (fun k : ℕ => 1/(2*(k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
  have u : HasSum (fun k : ℕ => 1/d k) (1/2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => one_div_nonneg.mpr (pos k).le)]
    have l := (tendsto_const_nhds (x := (1:ℝ)) |>.sub t).div_const 2
    rw [sub_zero] at l
    apply l.congr
    intro n
    simp only [q, ← Finset.sum_div]
    have b := Finset.sum_range_sub (fun k : ℕ => 1/(2*(k:ℝ)+1)) n
    push_cast at b
    rw [sum_sub_distrib] at b ⊢
    congr 1
    linarith
  refine ⟨?_,u⟩
  have s : Summable (fun k : ℕ => (-1:ℝ)^(k+1+1)/d k) := by
    apply Summable.of_norm
    simpa only [norm_div,norm_pow,norm_neg,norm_one,one_pow,Real.norm_eq_abs,abs_of_pos (pos _)] using
      (show Summable (fun k => 1/d k) from u.summable)
  apply s.hasSum_iff.mpr
  apply tendsto_nhds_unique s.hasSum.tendsto_sum_nat
  have l : Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 (π/4)) := tendsto_sum_pi_div_four
  have z := (l.add ((l.comp (tendsto_add_atTop_nat 1)).sub_const 1)).div_const 2
  rw [show (π/4+(π/4-1))/2 = π/4-1/2 by ring] at z
  apply z.congr
  intro n
  simp only [Function.comp_apply, sum_range_succ' a,show a 0 = 1 by simp [a],add_sub_cancel_right,
    ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro k _
  rw [div_eq_mul_one_div _ (d k),q]
  simp only [a,pow_succ,Nat.cast_add,Nat.cast_one]
  ring
end
end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Series
