import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# Translating a measure from an open compact subgroup to its cosets

Let `U` be a compact open subgroup of a topological group `G` with a countable base. The invariant
measure of total mass one on `U` is carried to each of the countably many cosets, and the sum is
the only invariant measure on `G` that gives `U` the measure one. This is the first step of
nt.tate.measure.proof for `G = J_f` and `U = Ô^×`.
-/

open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Cosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] (U : Subgroup G) [CompactSpace U]

lemma countable_cosets (hU : IsOpen (U : Set G)) : Countable (G ⧸ U) := by
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- The invariant measure of total mass one on the compact group. -/
def haarU : Measure U := Measure.haarMeasure ⟨⟨univ, isCompact_univ⟩, by simp⟩

instance : (haarU U).IsHaarMeasure := by unfold haarU; infer_instance

instance : IsProbabilityMeasure (haarU U) := ⟨Measure.haarMeasure_self⟩

/-- The translate of that measure to the coset `b U`. -/
def cosetMeasure (b : G) : Measure G := (haarU U).map fun u => b * u.1

lemma measurable_coset (b : G) : Measurable fun u : U => b * u.1 :=
  (continuous_const.mul continuous_subtypeVal).measurable

/-- The translate does not depend on the choice of `b` in the coset. -/
lemma cosetMeasure_mul (b : G) (u : U) : cosetMeasure U (b * u.1) = cosetMeasure U b := by
  have h : (haarU U).map (u * ·) = (haarU U) := map_mul_left_eq_self _ u
  rw [cosetMeasure, cosetMeasure]
  conv_rhs => rw [← h]
  rw [Measure.map_map (measurable_coset U b) (measurable_const_mul u)]
  congr 1
  funext x
  simp [mul_assoc]

lemma cosetMeasure_out (b : G) : cosetMeasure U (b : G ⧸ U).out = cosetMeasure U b := by
  have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (b : G ⧸ U)).symm
  have := cosetMeasure_mul U b ⟨_, h⟩
  rwa [mul_inv_cancel_left] at this

lemma map_cosetMeasure (g b : G) : (cosetMeasure U b).map (g * ·) = cosetMeasure U (g * b) := by
  rw [cosetMeasure, Measure.map_map (measurable_const_mul g) (measurable_coset U b), cosetMeasure]
  congr 1
  funext u
  simp [mul_assoc]

/-- Step 1. The invariant measure on `G`. -/
def muf : Measure G :=
  Measure.sum fun c : G ⧸ U => cosetMeasure U c.out

lemma cosetMeasure_smul (g : G) (c : G ⧸ U) :
    cosetMeasure U (g * c.out) = cosetMeasure U (g • c).out := by
  have h : ((g * c.out : G) : G ⧸ U) = g • c := by
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [← h, cosetMeasure_out]

lemma map_muf (g : G) : (muf U).map (g * ·) = muf U := by
  ext A hA
  have hA' : MeasurableSet ((g * ·) ⁻¹' A) := measurable_const_mul g hA
  rw [Measure.map_apply (measurable_const_mul g) hA, muf, Measure.sum_apply _ hA',
    Measure.sum_apply _ hA, 
    ← (MulAction.toPerm (β := G ⧸ U) g).tsum_eq fun c => cosetMeasure U c.out A]
  refine tsum_congr fun c => ?_
  rw [← Measure.map_apply (measurable_const_mul g) hA, map_cosetMeasure, cosetMeasure_smul]
  rfl

instance : (muf U).IsMulLeftInvariant := ⟨map_muf U⟩

/-- The integral over `G` is the sum over the cosets of the integrals over `U`. -/
lemma lintegral_muf {F : G → ENNReal} (hF : Measurable F) :
    ∫⁻ b, F b ∂muf U = ∑' c : G ⧸ U, ∫⁻ u, F (c.out * u.1) ∂(haarU U) := by
  rw [muf, lintegral_sum_measure]
  exact tsum_congr fun c => lintegral_map hF (measurable_coset U _)

lemma cosetMeasure_apply (b : G) {A : Set G} (hA : MeasurableSet A) :
    cosetMeasure U b A = (haarU U) ((fun u : U => b * u.1) ⁻¹' A) :=
  Measure.map_apply (measurable_coset U b) hA

lemma muf_U (hU : IsOpen (U : Set G)) : muf U U = 1 := by
  have hU : MeasurableSet (U : Set G) := hU.measurableSet
  rw [muf, Measure.sum_apply _ hU, tsum_eq_single ((1 : G) : G ⧸ U)]
  · rw [cosetMeasure_out U, cosetMeasure_apply U _ hU]
    have : (fun u : U => (1 : G) * u.1) ⁻¹' (U : Set G) = univ :=
      eq_univ_of_forall fun u => by simp
    rw [this, measure_univ]
  · intro c hc
    rw [cosetMeasure_apply U _ hU]
    have : (fun u : U => c.out * u.1) ⁻¹' (U : Set G) = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => hc ?_
      have h1 : c.out ∈ U := ((U).mul_mem_cancel_right u.2).1 hu
      rw [← QuotientGroup.out_eq' c]
      exact QuotientGroup.eq.2 (by simpa using h1)
    rw [this, measure_empty]

/-- Step 1. The measure on `G` is the only invariant one that gives `U` the measure `1`: it
must be the translate of the measure on `U` on each coset. -/
theorem muf_unique (hU : IsOpen (U : Set G)) (μ : Measure G)
    (h1 : ∀ b : G, μ.map (b * ·) = μ) (h2 : μ U = 1) : μ = muf U := by
  have := countable_cosets U hU
  have disc : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hU
  have hU := hU.measurableSet
  have emb : MeasurableEmbedding (Subtype.val : U → G) := MeasurableEmbedding.subtypeVal hU
  have : μ.IsMulLeftInvariant := ⟨h1⟩
  let ν : Measure (U) := μ.comap Subtype.val
  have hν : ν univ = 1 := by
    rw [emb.comap_apply, image_univ, Subtype.range_coe]; exact h2
  have : IsProbabilityMeasure ν := ⟨hν⟩
  have : ν.IsMulLeftInvariant := ⟨fun u => by
    ext A hA
    rw [Measure.map_apply (measurable_const_mul u) hA, emb.comap_apply, emb.comap_apply]
    have : (Subtype.val '' ((u * ·) ⁻¹' A) : Set G) = (u.1 * ·) ⁻¹' (Subtype.val '' A) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨u * y, hy, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        have hx : x = (u⁻¹ * y : U).1 := by
          have : x = u.1⁻¹ * y.1 := by rw [eq_inv_mul_iff_mul_eq]; exact hxy.symm
          simpa using this
        exact ⟨u⁻¹ * y, by simpa using hy, hx.symm⟩
    rw [this, measure_preimage_mul]⟩
  have : ν.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior ν univ isCompact_univ
    (by simp) (by rw [hν]; exact one_ne_zero) (by rw [hν]; exact ENNReal.one_ne_top)
  have e : ν = (haarU U) := Measure.isHaarMeasure_eq_of_isProbabilityMeasure ν (haarU U)
  -- the restriction to each coset
  let C : G ⧸ U → Set G := fun c => QuotientGroup.mk ⁻¹' {c}
  have hC (c) : MeasurableSet (C c) := by
    exact ((isOpen_discrete {c}).preimage QuotientGroup.continuous_mk).measurableSet
  have r (c) : μ.restrict (C c) = cosetMeasure U c.out := by
    have h3 : cosetMeasure U c.out = (μ.restrict (U)).map (c.out * ·) := by
      have h4 : (haarU U).map Subtype.val = μ.restrict (U) := by
        rw [← e]; exact map_comap_subtypeVal hU μ
      rw [← h4, Measure.map_map (measurable_const_mul _) measurable_subtypeVal]; rfl
    ext A hA
    rw [h3, Measure.map_apply (measurable_const_mul _) hA,
      Measure.restrict_apply ((measurable_const_mul _) hA), Measure.restrict_apply hA]
    have h5 : (c.out * ·) ⁻¹' A ∩ (U : Set G) = (c.out * ·) ⁻¹' (A ∩ C c) := by
      ext x
      refine and_congr_right fun _ => ?_
      have : x ∈ U ↔ ((c.out * x : G) : G ⧸ U) = c := by
        conv_rhs => rhs; rw [← QuotientGroup.out_eq' c]
        rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact this
    rw [h5, measure_preimage_mul]
  have cover : ⋃ c, C c = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, rfl⟩
  have disj : Pairwise (Function.onFun Disjoint C) := fun c d hcd =>
    Set.disjoint_left.2 fun x hx hx' => hcd (hx.symm.trans hx')
  rw [← Measure.restrict_univ (μ := μ), ← cover, Measure.restrict_iUnion disj hC, muf]
  simp only [r]

end Arche.Lessons.TateThesis.Cosets
