import Mathlib

open Filter Topology Metric

namespace Arche.Lessons.Astra.AnaLineariseSecondOrder1.Margin

theorem margin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hp : ∀ h : E, h ≠ 0 → 0 < B h h) :
    ∃ m : ℝ, 0 < m ∧ ∀ h : E, m * ‖h‖^2 ≤ B h h := by
  let Q (v : E) := B v v
  have cont : Continuous Q := by unfold Q; fun_prop
  let S := sphere (0 : E) 1
  have ne : S.Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have nz {u : E} (hu : u ∈ S) : u ≠ 0 := by
    rintro rfl
    simp [S] at hu
  have bdd : BddBelow (Q '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hp u (nz hu)).le
  obtain ⟨y, _, lim, mem⟩ := exists_seq_tendsto_sInf (ne.image Q) bdd
  choose u unit value using mem
  obtain ⟨v,hv,φ,mono,sub⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq (x := u) unit
  have attained : Q v = sInf (Q '' S) := by
    have l := cont.continuousAt.tendsto.comp sub
    have eq : Q ∘ (u ∘ φ) = y ∘ φ := funext fun i => value (φ i)
    rw [eq] at l
    exact tendsto_nhds_unique l (lim.comp mono.tendsto_atTop)
  refine ⟨sInf (Q '' S), attained ▸ hp v (nz hv), fun h => ?_⟩
  by_cases h0 : h = 0
  · simp [h0]
  have hunit : ‖h‖⁻¹ • h ∈ S := by simpa [S] using norm_smul_inv_norm (𝕜 := ℝ) h0
  have bound : sInf (Q '' S) ≤ Q (‖h‖⁻¹ • h) := csInf_le bdd ⟨_, hunit,rfl⟩
  refine (mul_le_mul_of_nonneg_right bound (sq_nonneg _)).trans_eq ?_
  have nn := norm_ne_zero_iff.mpr h0
  simp only [Q,map_smul,smul_eq_mul]
  change (‖h‖⁻¹ * (‖h‖⁻¹ * B h h)) * ‖h‖^2 = B h h
  field_simp

end Arche.Lessons.Astra.AnaLineariseSecondOrder1.Margin
