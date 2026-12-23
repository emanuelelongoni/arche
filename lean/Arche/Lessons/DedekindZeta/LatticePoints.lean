import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! Lattice points in large multiples of a bounded set with a null boundary
(`nt.dedekind-zeta.lattice-points`). -/

namespace Arche.Lessons.DedekindZeta.LatticePoints

open MeasureTheory Filter Topology Set Module

section Cube

variable {ι : Type*} [Fintype ι]

/-- An integer vector as a real vector. -/
def real (z : ι → ℤ) : ι → ℝ := fun i ↦ (z i : ℝ)

omit [Fintype ι] in
theorem real_injective : Function.Injective (real (ι := ι)) := fun a b h ↦ by
  ext i
  have : (a i : ℝ) = b i := congrFun h i
  exact_mod_cast this

/-- The integer point `z_t(y)` with `t y ∈ z_t(y) + [0,1)^n`. -/
noncomputable def corner (t : ℝ) (y : ι → ℝ) : ι → ℤ := fun i ↦ ⌊t * y i⌋

omit [Fintype ι] in
/-- The points `y` with `z_t(y) = z` form a cube. -/
theorem corner_eq_iff {t : ℝ} (ht : 0 < t) (z : ι → ℤ) :
    {y | corner t y = z} = Set.univ.pi fun i ↦ Ico ((z i : ℝ) / t) ((z i + 1) / t) := by
  ext y
  simp only [mem_ofPred_eq, Set.mem_univ_pi, mem_Ico, funext_iff, corner, Int.floor_eq_iff,
    div_le_iff₀ ht, lt_div_iff₀ ht, mul_comm t]

/-- That cube has the volume `t⁻ⁿ`. -/
theorem volume_corner {t : ℝ} (ht : 0 < t) (z : ι → ℤ) :
    volume.real {y | corner t y = z} = (t ^ Fintype.card ι)⁻¹ := by
  have h (i : ι) : ((z i : ℝ) + 1) / t - z i / t = t⁻¹ := by field_simp; ring
  rw [corner_eq_iff ht, measureReal_def, volume_pi_pi]
  simp [Real.volume_Ico, h, ENNReal.toReal_ofReal (inv_nonneg.2 ht.le)]

theorem measurable_corner (t : ℝ) (z : ι → ℤ) : MeasurableSet {y | corner t y = z} := by
  have : {y | corner t y = z} = ⋂ i, {y : ι → ℝ | ⌊t * y i⌋ = z i} := by
    ext y; simp [corner, funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i ↦
    (Int.measurable_floor.comp (measurable_const.mul (measurable_pi_apply i)))
      (measurableSet_singleton (z i))

/-- The distance of `z_t(y)/t` and `y` is at most `1/t` in the maximum norm. -/
theorem dist_corner {t : ℝ} (ht : 0 < t) (y : ι → ℝ) :
    dist (t⁻¹ • real (corner t y)) y ≤ t⁻¹ := by
  refine (dist_pi_le_iff (inv_nonneg.2 ht.le)).2 fun i ↦ ?_
  have h1 := Int.floor_le (t * y i)
  have h2 := Int.lt_floor_add_one (t * y i)
  have e : (t⁻¹ • real (corner t y)) i - y i = t⁻¹ * (⌊t * y i⌋ - t * y i) := by
    simp only [Pi.smul_apply, smul_eq_mul, real, corner]
    field_simp
  rw [Real.dist_eq, e, abs_mul, abs_of_pos (inv_pos.2 ht)]
  refine mul_le_of_le_one_right (inv_pos.2 ht).le ?_
  rw [abs_le]; constructor <;> linarith

/-- The set where the function `f_t` of the prose is `1`. -/
def near (B : Set (ι → ℝ)) (t : ℝ) : Set (ι → ℝ) := {y | t⁻¹ • real (corner t y) ∈ B}

theorem finite_points {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) {t : ℝ} (ht : 0 < t) :
    {z : ι → ℤ | t⁻¹ • real z ∈ B}.Finite := by
  obtain ⟨M, hM⟩ := hB.exists_norm_le
  refine (Set.Finite.pi' fun _ : ι ↦ Set.finite_Icc (-⌈t * M⌉) ⌈t * M⌉).subset fun z hz i ↦ ?_
  have h := (norm_le_pi_norm _ i).trans (hM _ hz)
  simp only [Pi.smul_apply, smul_eq_mul, real, norm_mul, norm_inv, Real.norm_eq_abs,
    abs_of_pos ht] at h
  rw [inv_mul_le_iff₀ ht, abs_le] at h
  have := Int.le_ceil (t * M)
  constructor
  · have : (-⌈t * M⌉ : ℝ) ≤ z i := by linarith
    exact_mod_cast this
  · have : (z i : ℝ) ≤ ⌈t * M⌉ := by linarith
    exact_mod_cast this

omit [Fintype ι] in
theorem near_eq (B : Set (ι → ℝ)) (t : ℝ) :
    near B t = ⋃ z ∈ {z : ι → ℤ | t⁻¹ • real z ∈ B}, {y | corner t y = z} := by
  ext y; simp [near]

/-- `∫ f_t = |ℤⁿ ∩ tB| / tⁿ`. -/
theorem volume_near {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) {t : ℝ} (ht : 0 < t) :
    volume.real (near B t) =
      Nat.card {z : ι → ℤ | t⁻¹ • real z ∈ B} / t ^ Fintype.card ι := by
  have hf := finite_points hB ht
  have e : near B t = ⋃ z ∈ hf.toFinset, {y | corner t y = z} := by
    rw [near_eq]; ext y; simp
  have hfin : ∀ z ∈ hf.toFinset, volume {y | corner t y = z} ≠ ⊤ := by
    intro z _
    rw [corner_eq_iff ht, volume_pi_pi]
    exact ENNReal.prod_ne_top fun i _ ↦ by simp
  rw [e, measureReal_biUnion_finset _ _ hfin]
  · simp_rw [volume_corner ht]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hf,
      div_eq_mul_inv]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun y (h : corner t y = a) (h' : corner t y = b) ↦ hab (h ▸ h')
  · exact fun z _ ↦ measurable_corner t z

/-- Step 2. The statement for the lattice `ℤⁿ`. -/
theorem integer_points {B : Set (ι → ℝ)} (hB : Bornology.IsBounded B) (hm : MeasurableSet B)
    (hf : volume (frontier B) = 0) :
    Tendsto (fun t : ℝ ↦ (Nat.card {z : ι → ℤ | t⁻¹ • real z ∈ B} : ℝ) / t ^ Fintype.card ι)
      atTop (𝓝 (volume.real B)) := by
  have hball : Bornology.IsBounded (Metric.cthickening 1 B) := hB.cthickening
  have key : Tendsto (fun t : ℝ ↦ volume (near B t)) atTop (𝓝 (volume B)) := by
    refine tendsto_measure_of_ae_tendsto_indicator (B := Metric.cthickening 1 B) atTop hm
      (fun t ↦ ?_) Metric.isClosed_cthickening.measurableSet hball.measure_lt_top.ne ?_ ?_
    · rw [near_eq]
      exact MeasurableSet.biUnion (Set.to_countable _) fun z _ ↦ measurable_corner t z
    · filter_upwards [eventually_ge_atTop 1] with t ht y hy
      refine Metric.mem_cthickening_of_dist_le _ _ _ _ hy ?_
      rw [dist_comm]
      exact (dist_corner (by linarith) y).trans (inv_le_one_of_one_le₀ ht)
    · have h0 : ∀ᵐ y, y ∉ frontier B := measure_eq_zero_iff_ae_notMem.1 hf
      filter_upwards [h0] with y hy
      have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • real (corner t y)) atTop (𝓝 y) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ tendsto_inv_atTop_zero
        filter_upwards [eventually_gt_atTop 0] with t ht using dist_corner ht y
      by_cases hyB : y ∈ B
      · have : y ∈ interior B := by
          by_contra h; exact hy ⟨subset_closure hyB, h⟩
        filter_upwards [hlim (mem_interior_iff_mem_nhds.1 this)] with t ht
        exact ⟨fun _ ↦ hyB, fun _ ↦ ht⟩
      · have : y ∈ (closure B)ᶜ := fun h ↦ hy ⟨h, fun h' ↦ hyB (interior_subset h')⟩
        filter_upwards [hlim (isClosed_closure.isOpen_compl.mem_nhds this)] with t ht
        exact ⟨fun h ↦ absurd (subset_closure (s := B) h) ht, fun h ↦ absurd h hyB⟩
  have := (ENNReal.tendsto_toReal hB.measure_lt_top.ne).comp key
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using volume_near hB ht

end Cube

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `nt.dedekind-zeta.lattice-points.proof`. For a lattice `L` in a real vector space `E` of
finite dimension, with any translation invariant volume `μ`, and a bounded Borel set `B` whose
boundary is a null set, `|L ∩ tB| / tⁿ → vol(B) / v`. -/
theorem latticePoints (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] {B : Set E} (hB : Bornology.IsBounded B)
    (hm : MeasurableSet B) (hf : μ (frontier B) = 0) :
    Tendsto (fun t : ℝ ↦ (Nat.card {x : E | x ∈ L ∧ ∃ y ∈ B, x = t • y} : ℝ) / t ^ finrank ℝ E)
      atTop (𝓝 (μ.real B / ZLattice.covolume L μ)) := by
  classical
  -- Step 1. A basis of the lattice carries it to `ℤⁿ`.
  let b := Module.Free.chooseBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  let V : E ≃L[ℝ] (Module.Free.ChooseBasisIndex ℤ L → ℝ) := bR.equivFunL
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = finrank ℝ E :=
    (Module.finrank_eq_card_basis bR).symm
  have hmem (x : E) : x ∈ L ↔ ∃ z, V x = real z := by
    constructor
    · intro hx
      refine ⟨fun i ↦ b.repr ⟨x, hx⟩ i, ?_⟩
      ext i
      exact b.ofZLatticeBasis_repr_apply ℝ L ⟨x, hx⟩ i
    · rintro ⟨z, hz⟩
      have : x = ∑ i, z i • (b i : E) := by
        rw [← bR.sum_equivFun x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h : bR.equivFun x i = z i := congrFun hz i
        rw [h, b.ofZLatticeBasis_apply ℝ L i, Int.cast_smul_eq_zsmul]
      rw [this]
      exact Submodule.sum_mem _ fun i _ ↦ L.smul_mem _ (b i).2
  let B' := V '' B
  have hB' : Bornology.IsBounded B' := V.toContinuousLinearMap.lipschitzWith.isBounded_image hB
  have hm' : MeasurableSet B' := V.toHomeomorph.measurableEmbedding.measurableSet_image.2 hm
  -- the volume of the image
  have hmap : μ.map V = ENNReal.ofReal (ZLattice.covolume L μ) • volume := by
    have h1 := Measure.isAddLeftInvariant_eq_smul (μ.map V) volume
    set c := Measure.addHaarScalarFactor (μ.map V) volume
    let Q : Set (Module.Free.ChooseBasisIndex ℤ L → ℝ) := Set.univ.pi fun _ ↦ Ico 0 1
    have hQ : volume Q = 1 := by simp [Q, volume_pi_pi]
    have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have h2 : μ.map V Q = c := by rw [h1]; simp [hQ]
    have h3 : μ.map V Q = μ (ZSpan.fundamentalDomain bR) := by
      rw [Measure.map_apply V.continuous.measurable hQm]
      congr 1; ext x
      simp [Q, ZSpan.mem_fundamentalDomain, V]
    have h4 : ZLattice.covolume L μ = μ.real (ZSpan.fundamentalDomain bR) :=
      ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)
    rw [h1, h4, measureReal_def, ← h3, h2]
    simp
  have hv := ZLattice.covolume_pos L μ
  have hpre (S : Set E) : V ⁻¹' (V '' S) = S := V.injective.preimage_image S
  have hf' : volume (frontier B') = 0 := by
    have h1 : frontier B' = V '' frontier B := (V.toHomeomorph.image_frontier B).symm
    have h2 : μ.map V (frontier B') = 0 := by
      rw [Measure.map_apply V.continuous.measurable isClosed_frontier.measurableSet, h1, hpre, hf]
    rw [hmap] at h2
    simpa [hv.not_ge] using h2
  have hvol : volume.real B' = μ.real B / ZLattice.covolume L μ := by
    have h2 : μ.map V B' = μ B := by rw [Measure.map_apply V.continuous.measurable hm', hpre]
    rw [hmap] at h2
    rw [eq_div_iff hv.ne', measureReal_def, measureReal_def, ← h2]
    simp [ENNReal.toReal_ofReal hv.le, mul_comm]
  have main := integer_points hB' hm' hf'
  rw [hvol, hcard] at main
  refine main.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  congr 2
  refine Nat.card_congr (Equiv.ofBijective
    (fun z ↦ ⟨V.symm (real z.1), (hmem _).2 ⟨z.1, by simp⟩, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨y, hy, hyz⟩ := z.2
    refine ⟨y, hy, ?_⟩
    rw [V.symm_apply_eq, map_smul, hyz, smul_inv_smul₀ ht.ne']
  · intro z w h
    exact Subtype.ext (real_injective (V.symm.injective (congrArg Subtype.val h)))
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨z, hz⟩ := (hmem _).1 hx
    refine ⟨⟨z, y, hy, ?_⟩, Subtype.ext ?_⟩
    · rw [← hz, map_smul, inv_smul_smul₀ ht.ne']
    · simp [← hz]

end Lattice

end Arche.Lessons.DedekindZeta.LatticePoints
