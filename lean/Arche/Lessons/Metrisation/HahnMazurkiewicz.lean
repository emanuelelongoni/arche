import Arche.Lessons.CompactSpaces.Cantor
import Arche.Lessons.CompactSpaces.Metrisation
import Arche.Lessons.MeasureTheory.CantorSet
import Arche.Lessons.Metrisation.HahnMazurkiewiczGaps

/-! The images of the interval. The extension over the gaps is in `HahnMazurkiewiczGaps`. -/

namespace Arche.Lessons.Metrisation.HahnMazurkiewicz
open Set Filter Topology

/-- The trace on `[0,1]` of an interval with rational ends. -/
def piece (p : ℚ × ℚ) : Set unitInterval := {t | (p.1:ℝ) < t ∧ (t:ℝ) < p.2}

lemma isOpen_piece (p : ℚ × ℚ) : IsOpen (piece p) :=
  (isOpen_Ioo (a := (p.1:ℝ)) (b := p.2)).preimage continuous_subtypeVal

lemma exists_piece {O : Set unitInterval} (hO : IsOpen O) {t : unitInterval} (ht : t ∈ O) :
    ∃ p, t ∈ piece p ∧ piece p ⊆ O := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hO t ht
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (sub_lt_self (t:ℝ) hε)
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn (lt_add_of_pos_right (t:ℝ) hε)
  refine ⟨(a, b), ⟨a2, b1⟩, fun s hs => h ?_⟩
  obtain ⟨s1, s2⟩ : (a:ℝ) < s ∧ (s:ℝ) < b := hs
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith

section image
variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : unitInterval → X}

/-- The image of a closed set is compact, hence closed. -/
lemma closed_image (hf : Continuous f) {A : Set unitInterval} (hA : IsClosed A) :
    IsClosed (f '' A) := (hA.isCompact.image hf).isClosed

/-- Step 1, the countable basis: the sets `X ∖ f([0,1] ∖ W)`, where `W` is a finite union. -/
theorem secondCountable (hf : Continuous f) (hs : Function.Surjective f) :
    SecondCountableTopology X := by
  classical
  let W (F : Finset (ℚ × ℚ)) : Set unitInterval := ⋃ p ∈ F, piece p
  let U (F : Finset (ℚ × ℚ)) : Set X := (f '' (W F)ᶜ)ᶜ
  have hW (F) : IsOpen (W F) := isOpen_biUnion fun p _ => isOpen_piece p
  have basis : TopologicalSpace.IsTopologicalBasis (range U) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x O hx hO => ?_
    · rintro _ ⟨F, rfl⟩
      exact (closed_image hf (hW F).isClosed_compl).isOpen_compl
    have hK : IsCompact (f ⁻¹' {x}) := (isClosed_singleton.preimage hf).isCompact
    have hsub : ∀ t ∈ f ⁻¹' {x}, t ∈ f ⁻¹' O := fun t ht => by
      rw [mem_preimage, show f t = x from ht]; exact hx
    choose! p hp hpO using fun t (ht : t ∈ f ⁻¹' O) => exists_piece (hO.preimage hf) ht
    obtain ⟨T, hT, cov⟩ := hK.elim_nhds_subcover (fun t => piece (p t))
      fun t ht => (isOpen_piece _).mem_nhds (hp t (hsub t ht))
    refine ⟨U (T.image p), ⟨_, rfl⟩, ?_, fun z hz => ?_⟩
    · rintro ⟨t, ht, rfl⟩
      refine ht ?_
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (cov (show t ∈ f ⁻¹' {f t} from rfl))
      exact mem_iUnion₂.mpr ⟨p i, Finset.mem_image_of_mem p hi, h⟩
    · obtain ⟨t, rfl⟩ := hs z
      by_contra hn
      refine hz ⟨t, fun ht => hn ?_, rfl⟩
      obtain ⟨q, hq, h⟩ := mem_iUnion₂.mp ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact hpO i (hsub i (hT i hi)) h
  exact basis.secondCountableTopology (countable_range U)

/-- Step 1. -/
theorem image_metric (hf : Continuous f) (hs : Function.Surjective f) :
    CompactSpace X ∧ ConnectedSpace X ∧
      ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› := by
  have hc : CompactSpace X := ⟨hs.range_eq ▸ isCompact_range hf⟩
  have hsc := secondCountable hf hs
  refine ⟨hc, hs.connectedSpace hf, CompactSpaces.Metrisation.metric fun V hV x hx => ?_⟩
  obtain ⟨C, hC, cl, sub⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hx)
  exact ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hC,
    (closure_minimal interior_subset cl).trans sub⟩

lemma interval_locallyConnected : LocallyConnectedSpace unitInterval := by
  have := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  infer_instance

/-- Step 2. The components of an open set are open. -/
theorem image_locallyConnected (hf : Continuous f) (hs : Function.Surjective f) :
    LocallyConnectedSpace X := by
  have := interval_locallyConnected
  refine locallyConnectedSpace_iff_connectedComponentIn_open.mpr fun O hO x _ => ?_
  set K := connectedComponentIn O x with hK
  have pre : IsOpen (f ⁻¹' K) := by
    refine isOpen_iff_forall_mem_open.mpr fun t ht => ?_
    have htO : t ∈ f ⁻¹' O := connectedComponentIn_subset O x ht
    refine ⟨connectedComponentIn (f ⁻¹' O) t, ?_, (hO.preimage hf).connectedComponentIn,
      mem_connectedComponentIn htO⟩
    rw [← image_subset_iff, hK, connectedComponentIn_eq ht]
    exact (isPreconnected_connectedComponentIn.image f hf.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn htO))
      (image_subset_iff.mpr (connectedComponentIn_subset _ _))
  have e : Kᶜ = f '' (f ⁻¹' K)ᶜ := by
    rw [← preimage_compl, image_preimage_eq _ hs]
  rw [← isClosed_compl_iff, e]
  exact closed_image hf pre.isClosed_compl

end image

open MeasureTheory.CantorSet in
/-- The map `(b_k) ↦ ∑ 2 b_k 3^{-k}` is continuous. -/
lemma value_continuous : Continuous value := by
  refine continuous_tsum (u := fun n => 2 * (1/3:ℝ)^(n+1)) (fun n => ?_) ?_ fun n a => ?_
  · exact ((continuous_of_discreteTopology (f := fun b : Bool => (if b then 2 else 0 : ℝ))).comp
      (continuous_apply n)).mul continuous_const
  · exact ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left 2
  · have p : (0:ℝ) ≤ (1/3)^(n+1) := by positivity
    unfold term r
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · simp

/-- The Cantor set: the numbers `∑ a_k 3^{-k}` with `a_k ∈ {0,2}`. -/
noncomputable def C : Set ℝ := range MeasureTheory.CantorSet.value

lemma zero_mem : (0:ℝ) ∈ C :=
  ⟨fun _ => false, by simp [MeasureTheory.CantorSet.value, MeasureTheory.CantorSet.term]⟩

lemma one_mem : (1:ℝ) ∈ C := by
  refine ⟨fun _ => true, ?_⟩
  have h : ∑' n : ℕ, (2/3:ℝ) * (1/3)^n = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [← h]
  refine tsum_congr fun n => ?_
  simp only [MeasureTheory.CantorSet.term, MeasureTheory.CantorSet.r, ite_true, pow_succ]
  ring

lemma sub_unit : C ⊆ Icc 0 1 := by
  rintro _ ⟨a, rfl⟩
  simpa [MeasureTheory.CantorSet.cell, MeasureTheory.CantorSet.left, MeasureTheory.CantorSet.r]
    using MeasureTheory.CantorSet.inside a 0

/-- Step 3. A map from the Cantor set. -/
theorem from_cantor (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ φ : C → X, Continuous φ ∧ Function.Surjective φ := by
  let e : (ℕ → Bool) ≃ C := Equiv.ofInjective _ MeasureTheory.CantorSet.uniqueDigits
  have he : Continuous e := value_continuous.subtype_mk _
  -- a continuous bijection of a compact space to a Hausdorff space maps closed sets to closed sets
  have hi : Continuous e.symm := continuous_iff_isClosed.mpr fun A hA => by
    rw [← e.image_eq_preimage_symm]
    exact (hA.isCompact.image he).isClosed
  obtain ⟨g, hg, sg⟩ := CompactSpaces.Cantor.onto X
  exact ⟨g ∘ e.symm, hg.comp hi, sg.comp e.symm.surjective⟩

/-- Steps 3 to 5 together. -/
theorem onto (X : Type*) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] : ∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f := by
  obtain ⟨φ, hφ, sφ⟩ := from_cantor X
  obtain ⟨f, hf, e⟩ := HahnMazurkiewiczGaps.extend MeasureTheory.CantorSet.compact sub_unit
    zero_mem one_mem hφ
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨c, rfl⟩ := sφ x
  exact ⟨_, e c⟩

/-- top.metrisation.hahn-mazurkiewicz.proof. Both directions, for a nonempty Hausdorff space. -/
theorem hahnMazurkiewicz (X : Type*) [t : TopologicalSpace X] [T2Space X] [Nonempty X] :
    (∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f) ↔
      CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
        ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t := by
  constructor
  · rintro ⟨f, hf, hs⟩
    obtain ⟨h1, h2, h3⟩ := image_metric hf hs
    exact ⟨h1, h2, image_locallyConnected hf hs, h3⟩
  · rintro ⟨h1, h2, h3, m, rfl⟩
    exact onto X

end Arche.Lessons.Metrisation.HahnMazurkiewicz
