import Mathlib

/-! The boundary error for a planar lattice. We translate a half-open parallelogram at every
point, using the Haar volume of the unit disc in the chosen coordinates. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Disc

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open MeasureTheory ZLattice
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def points (r : ℝ) : Set E := closedBall 0 r ∩ (Λ : Set E)

omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ Λ] in
lemma finite_points (r : ℝ) : (points Λ r).Finite := by
  change ((_ : Set E) ∩ Λ.toAddSubgroup).Finite
  have : DiscreteTopology Λ.toAddSubgroup := (inferInstance : DiscreteTopology Λ)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall inferInstance

/-- The selected translates have total area equal to their number times the covolume.
The outer disc contains them, and they cover the inner disc. -/
theorem sandwich :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ r : ℝ,
      (points Λ r).ncard * covolume Λ μ ≤ μ.real (closedBall (0 : E) (r + d)) ∧
      μ.real (closedBall (0 : E) (r - d)) ≤ (points Λ r).ncard * covolume Λ μ := by
  let b := Free.chooseBasis ℤ Λ
  let B := b.ofZLatticeBasis ℝ
  let F := ZSpan.fundamentalDomain B
  have hF : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded _
  obtain ⟨d, hd⟩ := hF.exists_norm_le
  have cov : covolume Λ μ = μ.real F :=
    covolume_eq_measure_fundamentalDomain Λ μ (ZLattice.isAddFundamentalDomain b μ)
  have unique (x : E) : ∃! v : Λ, (v : E) + x ∈ F := by
    have hu := ZSpan.exist_unique_vadd_mem_fundamentalDomain B x
    change ∃! v : Submodule.span ℤ (Set.range B), (v : E) + x ∈ F at hu
    have eq : Submodule.span ℤ (Set.range B) = Λ := b.ofZLatticeBasis_span ℝ
    rwa [eq] at hu
  obtain ⟨v,hv,_⟩ := unique 0
  refine ⟨d, (norm_nonneg _).trans (hd _ hv), fun r => ?_⟩
  let S := (finite_points Λ r).toFinset
  let tile (a : E) := (fun x => -a + x) ⁻¹' F
  have m (a : E) : μ (tile a) = μ F := measure_preimage_add μ _ _
  have mem {a : E} : a ∈ S ↔ ‖a‖ ≤ r ∧ a ∈ Λ := by
    simp [S, points]
  have area : μ.real (⋃ a ∈ S, tile a) = (points Λ r).ncard * covolume Λ μ := by
    have hfin : ∀ a ∈ S, μ (tile a) ≠ ⊤ := fun a _ => by rw [m]; exact (hF.measure_lt_top).ne
    rw [measureReal_biUnion_finset _ _ hfin]
    · have h (a : E) : μ.real (tile a) = μ.real F := by rw [measureReal_def, m, measureReal_def]
      simp only [h, Finset.sum_const, nsmul_eq_mul, cov, S,
        Set.ncard_eq_toFinset_card _ (finite_points Λ r)]
    · intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hh := (unique x).unique (y₁ := ⟨-a, Λ.neg_mem (mem.mp ha).2⟩)
        (y₂ := ⟨-b, Λ.neg_mem (mem.mp hb).2⟩) hx hy
      exact hab (neg_injective (congrArg Subtype.val hh))
    · exact fun a _ => (ZSpan.fundamentalDomain_measurableSet B).preimage (by fun_prop)
  have outer : (⋃ a ∈ S, tile a) ⊆ closedBall (0 : E) (r + d) := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
    apply mem_closedBall_zero_iff.mpr
    calc ‖x‖ = ‖a + (-a + x)‖ := by rw [add_neg_cancel_left]
         _ ≤ ‖a‖ + ‖-a + x‖ := norm_add_le _ _
         _ ≤ _ := add_le_add (mem.mp ha).1 (hd _ hx)
  have inner : closedBall (0 : E) (r - d) ⊆ ⋃ a ∈ S, tile a := by
    intro x hx
    obtain ⟨w, hw, _⟩ := unique x
    refine mem_iUnion₂.mpr ⟨-(w : E), mem.mpr ⟨?_, Λ.neg_mem w.2⟩, ?_⟩
    · rw [norm_neg]
      calc ‖(w : E)‖ = ‖((w : E) + x) - x‖ := by rw [add_sub_cancel_right]
           _ ≤ ‖(w : E) + x‖ + ‖x‖ := norm_sub_le _ _
           _ ≤ d + (r - d) := add_le_add (hd _ hw) (mem_closedBall_zero_iff.mp hx)
           _ = _ := by ring
    · simpa only [tile, mem_preimage, neg_neg] using hw
  rw [← area]
  have hf : μ (closedBall (0 : E) (r+d)) ≠ ⊤ := (measure_closedBall_lt_top).ne
  exact ⟨measureReal_mono outer hf, measureReal_mono inner (measure_ne_top_of_subset outer hf)⟩

/-- A linear error for radii at least one, in dimension two. -/
theorem boundary (h₂ : finrank ℝ E = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      |(points Λ r).ncard * covolume Λ μ - μ.real (closedBall (0 : E) 1) * r ^ 2| ≤ C * r := by
  obtain ⟨d, hd, h⟩ := sandwich Λ μ
  let V := μ.real (closedBall (0 : E) 1)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨V * (2*d + d^2), by positivity, fun r hr => ?_⟩
  have hr' : 0 ≤ r := by linarith
  obtain ⟨upper, lower⟩ := h r
  rw [Measure.addHaar_real_closedBall' μ 0 (add_nonneg hr' hd), h₂] at upper
  change |(points Λ r).ncard * covolume Λ μ - V * r ^ 2| ≤ _
  rw [abs_le]
  constructor
  · have aux : V * (r^2 - 2*d*r) ≤ (points Λ r).ncard * covolume Λ μ := by
      by_cases hrd : d ≤ r
      · rw [Measure.addHaar_real_closedBall' μ 0 (sub_nonneg.mpr hrd), h₂, mul_comm] at lower
        exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg d] :
          r^2 - 2*d*r ≤ (r-d)^2) hv).trans lower
      · refine le_trans (mul_nonpos_of_nonneg_of_nonpos hv ?_)
          (mul_nonneg (Nat.cast_nonneg _) (covolume_pos Λ μ).le)
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hrd)) hr', sq_nonneg r]
    linarith [show 0 ≤ V * d^2 * r by positivity]
  · change _ ≤ (r+d)^2 * V at upper
    linarith [mul_nonneg (show 0 ≤ V * d^2 by positivity) (sub_nonneg.mpr hr)]

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Disc
