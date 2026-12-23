import Mathlib

namespace Arche.Lessons.HilbertSpaces.Spectrum
open scoped ComplexInnerProductSpace
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- ana.hilbert.spectrum.proof, step 1. Openness of the units and Neumann inversion. -/
theorem compactDisc (T : H →L[ℂ] H) :
    IsCompact (spectrum ℂ T) ∧ spectrum ℂ T ⊆ Metric.closedBall 0 ‖T‖ := by
  have closed : IsClosed (spectrum ℂ T) := by
    have h : Continuous (fun z : ℂ => algebraMap ℂ (H →L[ℂ] H) z - T) := by
      simp only [Algebra.algebraMap_eq_smul_one]
      fun_prop
    exact (Units.isOpen.preimage h).isClosed_compl
  have bound : spectrum ℂ T ⊆ Metric.closedBall 0 ‖T‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have pos := (norm_nonneg T).trans_lt h
    have nz := norm_pos_iff.mp pos
    have small : ‖z⁻¹ • T‖ < 1 := by
      rw [norm_smul, norm_inv, inv_mul_lt_iff₀ pos, mul_one]
      exact h
    have unit := ((isUnit_iff_ne_zero.mpr nz).map (algebraMap ℂ (H →L[ℂ] H))).mul
      (isUnit_one_sub_of_norm_lt_one small)
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub,
        smul_inv_smul₀ nz, ← Algebra.algebraMap_eq_smul_one] at unit
    exact (spectrum.mem_iff.mp hz) unit
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset closed bound, bound⟩

private lemma square (T : H →L[ℂ] H) (h : IsSelfAdjoint T) :
    ‖T^2‖ = ‖T‖^2 := by
  have adj : adjoint T = T := h.star_eq
  have est (x : H) : ‖T x‖^2 ≤ ‖T^2‖ * ‖x‖^2 := by
    calc
      _ = ‖⟪T x, T x⟫‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      _ = ‖⟪x, (T^2) x⟫‖ := by
        rw [← adjoint_inner_right, adj, sq, mul_apply_eq_comp]
      _ ≤ ‖x‖ * ‖(T^2) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖T^2‖ * ‖x‖) := by gcongr; exact (T^2).le_opNorm x
      _ = _ := by ring
  have op : ‖T‖ ≤ Real.sqrt ‖T^2‖ := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact est x
  exact le_antisymm (by rw [sq, sq]; exact norm_mul_le _ _) ((Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mp op)

/-- ana.hilbert.spectrum.proof, step 4. Iterate the square identity. -/
theorem dyadic (T : H →L[ℂ] H) (h : IsSelfAdjoint T) (k : ℕ) :
    ‖T^(2^k)‖ = ‖T‖^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, square _ (h.pow _), ih, ← pow_mul]
open Filter Topology
/-- ana.hilbert.spectrum.proof, step 2. Liouville on scalar matrix entries. -/
theorem inhabitedSpectrum [Nontrivial H] (T : H →L[ℂ] H) :
    (spectrum ℂ T).Nonempty := by
  by_contra! h
  have allz : resolventSet ℂ T = Set.univ := by rwa [spectrum, Set.compl_empty_iff] at h
  have unit (z : ℂ) : z ∈ resolventSet ℂ T := allz.symm ▸ Set.mem_univ z
  have vanish (x y : H) : ⟪y, resolvent T (0 : ℂ) x⟫ = 0 := by
    let L := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x : (H →L[ℂ] H) →L[ℂ] H)
    have diff : Differentiable ℂ (fun z : ℂ => L (resolvent T z)) := fun z =>
      L.differentiableAt.comp z
        (spectrum.hasDerivAt_resolvent_const_left (unit z)).differentiableAt
    have decay : Tendsto (resolvent T : ℂ → _) (cocompact ℂ) (𝓝 0) := by
      simpa [Metric.cobounded_eq_cocompact] using resolvent_tendsto_cobounded T (𝕜 := ℂ)
    exact diff.apply_eq_of_tendsto_cocompact 0 (by
      simpa [Function.comp_def] using (L.continuous.tendsto 0).comp decay)
  have zero : resolvent T (0 : ℂ) = 0 := by
    ext x
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (vanish x _)
  have u := spectrum.isUnit_resolvent.mp (unit 0)
  rw [zero] at u
  exact not_isUnit_zero u
end Arche.Lessons.HilbertSpaces.Spectrum
