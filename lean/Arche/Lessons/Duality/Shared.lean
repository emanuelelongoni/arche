import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-! The sequence spaces used in this folder: `ell p` for the real sequences with the `p`-norm,
and `c0`, the closed subspace of `ell ∞` of the sequences with the limit `0`. -/

namespace Arche.Lessons.Duality.Shared

open Set Filter Topology
open scoped ENNReal

/-- The space `ℓ^p` of real sequences. -/
abbrev ell (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

/-- The space `c₀` of the sequences with the limit `0`, with the supremum norm. -/
def c0 : Submodule ℝ (ell ∞) where
  carrier := {x | Tendsto (fun n => x n) atTop (𝓝 0)}
  add_mem' := by
    intro x y hx hy
    simpa using Tendsto.add hx hy
  zero_mem' := tendsto_const_nhds
  smul_mem' := by
    intro c x hx
    simpa using Tendsto.const_mul c hx

theorem mem_c0 {x : ell ∞} : x ∈ c0 ↔ Tendsto (fun n => x n) atTop (𝓝 0) := Iff.rfl

/-- `c₀` is closed in `ℓ^∞`: a uniform limit of sequences with the limit `0` has the limit `0`. -/
theorem isClosed_c0 : IsClosed (c0 : Set (ell ∞)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 hx (ε / 2) (by positivity))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hu k) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 := (lp.norm_apply_le_norm ENNReal.top_ne_zero (u k - x) n).trans_lt
    (by simpa [dist_eq_norm] using hk k le_rfl)
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h2
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have h1 := abs_lt.1 h1
  have h2 := abs_lt.1 h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The constant sequence `1` does not belong to `c₀`. -/
theorem exists_ne_one (x : c0) : ∃ n, (x : ell ∞) n ≠ 1 := by
  by_contra! h
  have := mem_c0.1 x.2
  simp only [h] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

instance : CompleteSpace c0 := isClosed_c0.completeSpace_coe

/-- The unit sequence `e n` in `ℓ^p`. -/
noncomputable def unitSeq (p : ℝ≥0∞) (n : ℕ) : ell p := lp.single p n (1 : ℝ)

theorem unit_apply (p : ℝ≥0∞) (n m : ℕ) : unitSeq p n m = if m = n then 1 else 0 := by
  rw [unitSeq, lp.single_apply, Pi.single_apply]

/-- A finite sequence, coordinate by coordinate. -/
theorem sum_unit_apply (p : ℝ≥0∞) (s : Finset ℕ) (a : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ s, a n • unitSeq p n) m = if m ∈ s then a m else 0 := by
  have : (∑ n ∈ s, a n • unitSeq p n) m = ∑ n ∈ s, a n * unitSeq p n m := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    rfl
  rw [this]
  simp [unit_apply]

/-- The unit sequence `e n` in `c₀`. -/
noncomputable def unitSeq0 (n : ℕ) : c0 :=
  ⟨unitSeq ∞ n, by
    rw [mem_c0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [unit_apply, ite_eq_right hm.ne']⟩

end Arche.Lessons.Duality.Shared
