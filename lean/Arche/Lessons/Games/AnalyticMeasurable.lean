import Arche.Lessons.Games.Suslin

namespace Arche.Lessons.Games.AnalyticMeasurable
open Set MeasureTheory Hierarchy Function PiNat
open scoped ENNReal

section Outer
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The infimum of the measures of the Borel sets that contain `E`. -/
noncomputable def outer (E : Set X) : ℝ≥0∞ := ⨅ C : {C : Set X // MeasurableSet C ∧ E ⊆ C}, μ C.val

lemma outer_le {E C : Set X} (hC : MeasurableSet C) (h : E ⊆ C) : outer μ E ≤ μ C :=
  iInf_le (fun C : {C : Set X // MeasurableSet C ∧ E ⊆ C} => μ C.val) ⟨C,hC,h⟩

variable [IsFiniteMeasure μ]

/-- The infimum is attained, by an intersection of countably many sets. -/
lemma attained (E : Set X) : ∃ C, MeasurableSet C ∧ E ⊆ C ∧ μ C = outer μ E := by
  have fin : outer μ E ≠ ∞ :=
    ((outer_le μ MeasurableSet.univ (subset_univ E)).trans_lt (measure_lt_top μ univ)).ne
  have h (n : ℕ) : ∃ C : {C : Set X // MeasurableSet C ∧ E ⊆ C},
      μ C.val < outer μ E + (n+1 : ℝ≥0∞)⁻¹ :=
    iInf_lt_iff.mp (ENNReal.lt_add_right fin (by simp))
  choose C hC using h
  have m : MeasurableSet (⋂ n, (C n).val) := MeasurableSet.iInter fun n => (C n).property.1
  have sub : E ⊆ ⋂ n, (C n).val := subset_iInter fun n => (C n).property.2
  refine ⟨_,m,sub,le_antisymm ?_ (outer_le μ m sub)⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
  calc μ (⋂ n, (C n).val) ≤ μ (C n).val := measure_mono (iInter_subset _ n)
    _ ≤ outer μ E + (n+1 : ℝ≥0∞)⁻¹ := (hC n).le
    _ ≤ outer μ E + ε := by
      gcongr
      exact (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le

/-- The outer measure of an increasing union is the supremum. -/
lemma increasing {E : ℕ → Set X} (hE : Monotone E) :
    outer μ (⋃ n, E n) = ⨆ n, outer μ (E n) := by
  choose C hC sub best using fun n => attained μ (E n)
  let D := fun n => ⋂ m : {m // n ≤ m}, C m.val
  have mD (n) : MeasurableSet (D n) := MeasurableSet.iInter fun m => hC m.val
  have mono : Monotone D := fun a b h =>
    subset_iInter fun m => iInter_subset (fun m : {m // a ≤ m} => C m.val) ⟨m.val,h.trans m.property⟩
  have cover (n) : E n ⊆ D n := subset_iInter fun m => (hE m.property).trans (sub m.val)
  have same (n) : μ (D n) = outer μ (E n) := le_antisymm
    ((measure_mono (iInter_subset (fun m : {m // n ≤ m} => C m.val) ⟨n,le_rfl⟩)).trans (best n).le)
    (outer_le μ (mD n) (cover n))
  apply le_antisymm
  · calc outer μ (⋃ n, E n) ≤ μ (⋃ n, D n) :=
          outer_le μ (MeasurableSet.iUnion mD) (iUnion_mono cover)
      _ = ⨆ n, μ (D n) := mono.measure_iUnion
      _ = ⨆ n, outer μ (E n) := by simp only [same]
  · refine iSup_le fun n => ?_
    obtain ⟨T,hT,s,b⟩ := attained μ (⋃ n, E n)
    exact (outer_le μ hT ((subset_iUnion E n).trans s)).trans b.le

/-- Step 1. Bounds `k₀, k₁, …` for the terms such that the image of the sequences whose first `n`
terms keep the bounds has almost the full outer measure, for all `n`. -/
lemma step1 (f : N → X) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k : ℕ → ℕ, ∀ n, outer μ (range f) < outer μ (f '' {y | ∀ i < n, y i ≤ k i}) + ε := by
  let P := {S : Set N // outer μ (range f) < outer μ (f '' S) + ε}
  have step (n : ℕ) (S : P) : ∃ k : ℕ,
      outer μ (range f) < outer μ (f '' (S.val ∩ {y | y n ≤ k})) + ε := by
    have e : f '' S.val = ⋃ k, f '' (S.val ∩ {y | y n ≤ k}) := by
      rw [← image_iUnion,← inter_iUnion]
      congr 1
      exact (inter_eq_left.mpr fun y _ => mem_iUnion.mpr ⟨y n,show y n ≤ y n from le_rfl⟩).symm
    have h := S.property
    have mono : Monotone fun k => f '' (S.val ∩ {y | y n ≤ k}) := fun a b h =>
      image_mono fun y hy => ⟨hy.1,show y n ≤ b from le_trans hy.2 h⟩
    rw [e,increasing μ mono,ENNReal.iSup_add] at h
    exact lt_iSup_iff.mp h
  choose K hK using step
  have fin : outer μ (range f) ≠ ∞ :=
    ((outer_le μ MeasurableSet.univ (subset_univ _)).trans_lt (measure_lt_top μ univ)).ne
  let T : ℕ → P := Nat.rec ⟨univ,by rw [image_univ]; exact ENNReal.lt_add_right fin hε⟩
    fun n S => ⟨_,hK n S⟩
  refine ⟨fun n => K n (T n),fun n => ?_⟩
  have e : (T n).val = {y | ∀ i < n, y i ≤ K i (T i)} := by
    induction n with
    | zero => ext; simp [T]
    | succ n ih =>
      change (T n).val ∩ {y | y n ≤ K n (T n)} = _
      rw [ih]
      ext y
      simp only [mem_inter_iff,mem_ofPred_eq,Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h i hi => hi.elim (h.1 i) fun e => e ▸ h.2,
        fun h => ⟨fun i hi => h i (.inl hi),h n (.inr rfl)⟩⟩
  rw [← e]
  exact (T n).property

end Outer

variable {X : Type*} [TopologicalSpace X]

/-- The set of the sequences with the bounds `k` is compact. -/
lemma compactBox (k : ℕ → ℕ) : IsCompact {y : N | ∀ i, y i ≤ k i} := by
  have h := isCompact_univ_pi fun i => (finite_Iic (k i)).isCompact
  convert h using 1
  ext y
  simp [Pi.le_def]

/-- Step 2, the intersection: `f(S) = ⋂ closure f(Sₙ)`. -/
lemma squeeze [T2Space X] {f : N → X} (hf : Continuous f) (k : ℕ → ℕ) :
    f '' {y | ∀ i, y i ≤ k i} = ⋂ n, closure (f '' {y | ∀ i < n, y i ≤ k i}) := by
  apply Subset.antisymm
  · refine subset_iInter fun n => Subset.trans (image_mono ?_) subset_closure
    exact fun y (h : ∀ i, y i ≤ k i) i _ => h i
  intro x hx
  by_contra out
  obtain ⟨U,V,oU,oV,KU,xV,dis⟩ := SeparatedNhds.of_isCompact_isCompact
    ((compactBox k).image hf) isCompact_singleton (disjoint_singleton_right.mpr out)
  have away : x ∉ closure U := fun h =>
    disjoint_left.mp (dis.closure_left oV) h (xV rfl)
  have near (y : N) : ∃ m, y ∈ {y : N | ∀ i, y i ≤ k i} → f '' cylinder y m ⊆ U := by
    by_cases h : y ∈ {y : N | ∀ i, y i ≤ k i}
    · obtain ⟨m,hm⟩ := Suslin.near hf oU (KU (mem_image_of_mem f h))
      exact ⟨m,fun _ => hm m le_rfl⟩
    · exact ⟨0,fun j => (h j).elim⟩
  choose m hm using near
  obtain ⟨t,ht,cov⟩ := (compactBox k).elim_nhds_subcover (fun y => cylinder y (m y))
    fun y _ => (isOpen_cylinder _ y (m y)).mem_nhds (self_mem_cylinder y (m y))
  let n := t.sup m
  have inside : f '' {y | ∀ i < n, y i ≤ k i} ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    let w : N := fun i => if i < n then z i else 0
    have hw : ∀ i, w i ≤ k i := fun i => by
      by_cases h : i < n
      · simpa [w,h] using hz i h
      · simp [w,h]
    obtain ⟨y,hy,c⟩ := mem_iUnion₂.mp (cov hw)
    refine hm y (ht y hy) (mem_image_of_mem f (mem_cylinder_iff.mpr fun i hi => ?_))
    have lt : i < n := hi.trans_le (Finset.le_sup hy)
    rw [← mem_cylinder_iff.mp c i hi]
    simp [w,lt]
  exact away (closure_mono inside (mem_iInter.mp hx n))

variable [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Step 2. A compact set inside `A` with almost the full outer measure. -/
lemma step2 (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : AnalyticSet A) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ K ⊆ A, IsCompact K ∧ outer μ A ≤ μ K + ε := by
  rw [AnalyticSet] at hA
  rcases hA with rfl|⟨f,hf,rfl⟩
  · refine ⟨∅,Subset.rfl,isCompact_empty,(outer_le μ MeasurableSet.empty Subset.rfl).trans ?_⟩
    exact le_self_add
  obtain ⟨k,hk⟩ := step1 μ f hε
  refine ⟨_,image_subset_range f {y | ∀ i, y i ≤ k i},(compactBox k).image hf,?_⟩
  have anti : Antitone fun n => closure (f '' {y | ∀ i < n, y i ≤ k i}) := fun a b h =>
    closure_mono (image_mono fun y hy i hi => hy i (hi.trans_le h))
  rw [squeeze hf,anti.measure_iInter (fun n => isClosed_closure.measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top μ _⟩,ENNReal.iInf_add]
  exact le_iInf fun n => (hk n).le.trans (by
    gcongr
    exact outer_le μ isClosed_closure.measurableSet subset_closure)

/-- Step 3, for finite measures. -/
lemma step3 (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : AnalyticSet A) :
    ∃ B C, MeasurableSet B ∧ MeasurableSet C ∧ B ⊆ A ∧ A ⊆ C ∧ μ (C \ B) = 0 := by
  obtain ⟨C,hC,sub,best⟩ := attained μ A
  choose K inside cpt big using fun n : ℕ => step2 μ hA (ε := (n+1 : ℝ≥0∞)⁻¹) (by simp)
  refine ⟨⋃ n, K n,C,MeasurableSet.iUnion fun n => (cpt n).measurableSet,hC,
    iUnion_subset inside,sub,le_antisymm ?_ zero_le⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
  rw [zero_add]
  calc μ (C \ ⋃ n, K n) ≤ μ (C \ K n) := measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))
    _ = μ C - μ (K n) := measure_sdiff ((inside n).trans sub)
        (cpt n).measurableSet.nullMeasurableSet (measure_ne_top μ _)
    _ ≤ (n+1 : ℝ≥0∞)⁻¹ := by
      rw [best]
      exact tsub_le_iff_left.mpr (big n)
    _ ≤ ε := (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le

/-- Step 3, for the Lebesgue measure: divide `ℝⁿ` into countably many cubes. -/
lemma lebesgue (n : ℕ) {A : Set (Fin n → ℝ)} (hA : AnalyticSet A) :
    ∃ B C, MeasurableSet B ∧ MeasurableSet C ∧ B ⊆ A ∧ A ⊆ C ∧ volume (C \ B) = 0 := by
  let Q := fun z : Fin n → ℤ => {x : Fin n → ℝ | ∀ i, ⌊x i⌋ = z i}
  have mQ (z) : MeasurableSet (Q z) := by
    have e : Q z = ⋂ i, (fun x : Fin n → ℝ => ⌊x i⌋) ⁻¹' {z i} := by
      ext x
      simp [Q]
    rw [e]
    exact MeasurableSet.iInter fun i =>
      (Int.measurable_floor.comp (measurable_pi_apply i)) (measurableSet_singleton _)
  have small (z) : IsFiniteMeasure (volume.restrict (Q z)) := by
    refine isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top ?_ (measure_mono
      (show Q z ⊆ Icc (fun i => (z i : ℝ)) (fun i => z i + 1) from fun x hx =>
        ⟨fun i => (Int.floor_eq_iff.mp (hx i)).1,fun i => (Int.floor_eq_iff.mp (hx i)).2.le⟩)))
    exact isCompact_Icc.measure_ne_top
  choose B C mB mC BA AC null using fun z => step3 (volume.restrict (Q z)) hA
  refine ⟨⋃ z, B z ∩ Q z,⋃ z, C z ∩ Q z,MeasurableSet.iUnion fun z => (mB z).inter (mQ z),
    MeasurableSet.iUnion fun z => (mC z).inter (mQ z),
    iUnion_subset fun z => inter_subset_left.trans (BA z),
    fun x hx => mem_iUnion.mpr ⟨fun i => ⌊x i⌋,AC _ hx,fun _ => rfl⟩,?_⟩
  refine measure_mono_null (t := ⋃ z, (C z \ B z) ∩ Q z) ?_ (measure_iUnion_null fun z => ?_)
  · rintro x ⟨h,no⟩
    obtain ⟨z,hC,hQ⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨z,⟨hC,fun hB => no (mem_iUnion.mpr ⟨z,hB,hQ⟩)⟩,hQ⟩
  · rw [← Measure.restrict_apply ((mC z).diff (mB z))]
    exact null z

/-- `logic.games.measurable.proof`. -/
theorem measurable :
    (∀ (X : Type*) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), μ univ < ∞ → ∀ A : Set X, AnalyticSet A →
      (∀ ε : ℝ, 0 < ε → ∃ K C : Set X, IsCompact K ∧ K ⊆ A ∧ MeasurableSet C ∧ A ⊆ C ∧
        μ C ≤ μ K + ENNReal.ofReal ε) ∧
      ∃ B C : Set X, MeasurableSet B ∧ MeasurableSet C ∧ B ⊆ A ∧ A ⊆ C ∧ μ (C \ B) = 0) ∧
    (∀ (n : ℕ) (A : Set (Fin n → ℝ)), AnalyticSet A →
      (∃ B C, MeasurableSet B ∧ MeasurableSet C ∧ B ⊆ A ∧ A ⊆ C ∧ volume (C \ B) = 0) ∧
      NullMeasurableSet A volume) := by
  constructor
  · intro X _ _ _ _ μ fin A hA
    have : IsFiniteMeasure μ := ⟨fin⟩
    refine ⟨fun ε hε => ?_,step3 μ hA⟩
    obtain ⟨C,hC,sub,best⟩ := attained μ A
    obtain ⟨K,inside,cpt,big⟩ := step2 μ hA (ENNReal.ofReal_pos.mpr hε).ne'
    exact ⟨K,C,cpt,inside,hC,sub,best.le.trans big⟩
  · intro n A hA
    obtain ⟨B,C,mB,mC,BA,AC,null⟩ := lebesgue n hA
    refine ⟨⟨B,C,mB,mC,BA,AC,null⟩,?_⟩
    have e : A = B ∪ (A \ B) := (union_sdiff_cancel BA).symm
    rw [e]
    exact mB.nullMeasurableSet.union
      (NullMeasurableSet.of_null (measure_mono_null (sdiff_subset_sdiff_left AC) null))

end Arche.Lessons.Games.AnalyticMeasurable
