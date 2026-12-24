import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Fractals.Rules
noncomputable section
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The sum of a covering; an empty set counts nothing, also for `s = 0`. -/
def cost (s : ℝ) (U : ℕ → Set X) : ℝ≥0∞ := ∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ s

/-- `H^s_δ`. -/
def content (s : ℝ) (δ : ℝ≥0∞) (E : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ n, U n) (_ : ∀ n, ediam (U n) ≤ δ), cost s U

omit [MeasurableSpace X] [BorelSpace X] in
lemma content_le {s : ℝ} {δ : ℝ≥0∞} {E : Set X} (U : ℕ → Set X) (h : E ⊆ ⋃ n, U n)
    (d : ∀ n, ediam (U n) ≤ δ) : content s δ E ≤ cost s U :=
  iInf_le_of_le U (iInf_le_of_le h (iInf_le_of_le d le_rfl))

omit [MeasurableSpace X] [BorelSpace X] in
lemma le_mul_content {s : ℝ} {δ a b : ℝ≥0∞} {E : Set X} (h0 : a ≠ 0) (h1 : a ≠ ∞)
    (h : ∀ U : ℕ → Set X, E ⊆ ⋃ n, U n → (∀ n, ediam (U n) ≤ δ) → b ≤ a * cost s U) :
    b ≤ a * content s δ E := by
  simp only [content, ENNReal.mul_iInf_of_ne h0 h1]
  exact le_iInf fun U => le_iInf fun c => le_iInf fun d => h U c d

lemma measure_eq (s : ℝ) (E : Set X) : μH[s] E = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), content s δ E :=
  hausdorffMeasure_apply s E

lemma content_le_measure (s : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) (E : Set X) : content s δ E ≤ μH[s] E := by
  rw [measure_eq]; exact le_iSup₂_of_le δ hδ le_rfl

omit [MeasurableSpace X] [BorelSpace X] in
lemma content_anti (s : ℝ) {δ δ' : ℝ≥0∞} (h : δ ≤ δ') (E : Set X) :
    content s δ' E ≤ content s δ E :=
  le_iInf fun U => le_iInf fun c => le_iInf fun d => content_le U c fun n => (d n).trans h

/-- A covering of a set covers its subsets. -/
lemma measure_mono' (s : ℝ) {E F : Set X} (h : E ⊆ F) : μH[s] E ≤ μH[s] F := by
  rw [measure_eq, measure_eq]
  exact iSup₂_mono fun δ _ => le_iInf fun U => le_iInf fun c => le_iInf fun d =>
    content_le U (h.trans c) d

omit [MeasurableSpace X] [BorelSpace X] in
/-- Finitely many sets are a covering. -/
lemma content_finset {ι : Type*} (T : Finset ι) (U : ι → Set X) (s : ℝ) {δ : ℝ≥0∞}
    (d : ∀ i ∈ T, ediam (U i) ≤ δ) {E : Set X} (h : E ⊆ ⋃ i ∈ T, U i) :
    content s δ E ≤ ∑ i ∈ T, ediam (U i) ^ s := by
  let V : ℕ → Set X := fun n => if h : n < T.card then U (T.equivFin.symm ⟨n, h⟩) else ∅
  refine (content_le V (fun x hx => ?_) fun n => ?_).trans ?_
  · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (h hx)
    exact mem_iUnion.mpr ⟨T.equivFin ⟨i, hi⟩, by simpa [V] using hx⟩
  · by_cases h : n < T.card
    · simpa [V, h] using d _ (T.equivFin.symm ⟨n, h⟩).2
    · simp [V, h]
  · unfold cost
    rw [tsum_eq_sum (s := Finset.range T.card), Finset.sum_range]
    · rw [← Finset.sum_coe_sort T, ← T.equivFin.symm.sum_comp]
      refine Finset.sum_le_sum fun n _ => iSup_le fun _ => ?_
      simp [V]
    · intro n hn
      have : ¬ n < T.card := by simpa using hn
      simp [V, this]

/-! ### Step 1 -/

omit [MeasurableSpace X] [BorelSpace X] in
lemma content_iUnion (s : ℝ) (δ : ℝ≥0∞) (E : ℕ → Set X) :
    content s δ (⋃ j, E j) ≤ ∑' j, content s δ (E j) := by
  by_cases top : ∑' j, content s δ (E j) = ∞
  · rw [top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨e, he, hs⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' ℕ
  have near (j) : ∃ U : ℕ → Set X, E j ⊆ ⋃ n, U n ∧ (∀ n, ediam (U n) ≤ δ) ∧
      cost s U < content s δ (E j) + e j := by
    have lt : content s δ (E j) < content s δ (E j) + e j :=
      ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top top j)
        (ENNReal.coe_pos.mpr (he j)).ne'
    conv at lt => lhs; unfold content
    simpa only [iInf_lt_iff, exists_prop] using lt
  choose U cov small cheap using near
  let V : ℕ → Set X := fun n => U (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2
  have hV : content s δ (⋃ j, E j) ≤ cost s V := by
    refine content_le V ?_ fun n => small _ _
    refine iUnion_subset fun j x hx => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp (cov j hx)
    exact mem_iUnion.mpr ⟨Nat.pairEquiv (j, n), by simpa [V] using hn⟩
  have eq : cost s V = ∑' j, cost s (U j) := by
    unfold cost
    rw [← ENNReal.tsum_prod]
    exact Nat.pairEquiv.symm.tsum_eq
      (fun p : ℕ × ℕ => ⨆ _ : (U p.1 p.2).Nonempty, ediam (U p.1 p.2) ^ s)
  calc content s δ (⋃ j, E j) ≤ ∑' j, cost s (U j) := hV.trans_eq eq
    _ ≤ ∑' j, (content s δ (E j) + e j) := ENNReal.tsum_le_tsum fun j => (cheap j).le
    _ = _ + ∑' j, (e j : ℝ≥0∞) := ENNReal.tsum_add
    _ ≤ _ := by gcongr

/-- Part (a), sequences of sets. -/
theorem unions (s : ℝ) (E : ℕ → Set X) : μH[s] (⋃ j, E j) ≤ ∑' j, μH[s] (E j) := by
  rw [measure_eq]
  exact iSup₂_le fun δ hδ => (content_iUnion s δ E).trans
    (ENNReal.tsum_le_tsum fun j => content_le_measure s hδ _)

lemma union_two (s : ℝ) (E F : Set X) : μH[s] (E ∪ F) ≤ μH[s] E + μH[s] F := by
  have empty : μH[s] (∅ : Set X) = 0 := by
    rw [measure_eq]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ _ => ?_)
    exact (content_le (fun _ => ∅) (empty_subset _) (by simp)).trans (by simp [cost])
  let G : ℕ → Set X := fun n => if n = 0 then E else if n = 1 then F else ∅
  have h : E ∪ F ⊆ ⋃ n, G n := union_subset (subset_iUnion_of_subset 0 (by simp [G]))
    (subset_iUnion_of_subset 1 (by simp [G]))
  refine (measure_mono' s h).trans ((unions s G).trans_eq ?_)
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, G]
  · intro n hn
    have : n ≠ 0 ∧ n ≠ 1 := by simp at hn; omega
    simp [G, this.1, this.2, empty]

omit [MeasurableSpace X] [BorelSpace X] in
/-- No covering set of diameter below `η` meets both sets, so the covering splits. -/
lemma content_split (s : ℝ) {η δ : ℝ≥0∞} (hδ : δ < η) {E F : Set X}
    (sep : ∀ x ∈ E, ∀ y ∈ F, η ≤ edist x y) :
    content s δ E + content s δ F ≤ content s δ (E ∪ F) := by
  classical
  refine le_iInf fun U => le_iInf fun cov => le_iInf fun small => ?_
  let part (A : Set X) : ℕ → Set X := fun n => if (U n ∩ A).Nonempty then U n else ∅
  have bound (A : Set X) (hA : A ⊆ E ∪ F) : content s δ A ≤ cost s (part A) := by
    refine content_le _ (fun x hx => ?_) fun n => ?_
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (cov (hA hx))
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have : (U n ∩ A).Nonempty := ⟨x, hn, hx⟩
      simpa [part, this] using hn
    · by_cases h : (U n ∩ A).Nonempty
      · simpa [part, h] using small n
      · simp [part, h]
  refine (add_le_add (bound E subset_union_left) (bound F subset_union_right)).trans ?_
  unfold cost
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hE : (U n ∩ E).Nonempty
  · have hF : ¬ (U n ∩ F).Nonempty := by
      rintro ⟨y, hy, hyF⟩
      obtain ⟨x, hx, hxE⟩ := hE
      exact ((sep x hxE y hyF).trans ((edist_le_ediam_of_mem hx hy).trans (small n))).not_gt hδ
    simp [part, hE, hF]
  · by_cases hF : (U n ∩ F).Nonempty <;> simp [part, hE, hF]

/-- Part (a), sets at a positive distance. -/
theorem separated (s : ℝ) {η : ℝ} (hη : 0 < η) {E F : Set X}
    (sep : ∀ x ∈ E, ∀ y ∈ F, η ≤ dist x y) : μH[s] (E ∪ F) = μH[s] E + μH[s] F := by
  refine le_antisymm (union_two s E F) ?_
  have sep' : ∀ x ∈ E, ∀ y ∈ F, ENNReal.ofReal η ≤ edist x y := fun x hx y hy => by
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (sep x hx y hy)
  have pos : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  rw [measure_eq s E, measure_eq s F]
  refine ENNReal.biSup_add_biSup_le' ⟨1, one_pos⟩ ⟨1, one_pos⟩ fun δ hδ δ' hδ' => ?_
  let ε := min (min δ δ') (ENNReal.ofReal η / 2)
  have hε : 0 < ε := lt_min (lt_min hδ hδ') (ENNReal.half_pos pos.ne')
  have small : ε < ENNReal.ofReal η :=
    (min_le_right _ _).trans_lt (ENNReal.half_lt_self pos.ne' ENNReal.ofReal_ne_top)
  exact (add_le_add (content_anti s ((min_le_left _ _).trans (min_le_left _ _)) E)
    (content_anti s ((min_le_left _ _).trans (min_le_right _ _)) F)).trans
    ((content_split s small sep').trans (content_le_measure s hε _))

/-! ### Step 2 -/

omit [MeasurableSpace X] [BorelSpace X] in
lemma content_jump {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (δ : ℝ≥0∞) (h0 : 0 < δ) (hδ : δ ≠ ∞)
    (E : Set X) : content t δ E ≤ δ ^ (t - s) * content s δ E := by
  have fin : δ ^ (t - s) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hδ
  refine le_mul_content (ENNReal.rpow_pos h0 hδ).ne' fin fun U cov small => ?_
  refine (content_le U cov small).trans ?_
  unfold cost
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => iSup_le fun hn => ?_
  simp only [hn, iSup_pos]
  calc ediam (U n) ^ t = ediam (U n) ^ (t - s) * ediam (U n) ^ s := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hs]; ring_nf
    _ ≤ _ := by gcongr; exact small n

/-- Part (b), the jump. -/
theorem jump {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {E : Set X} (fin : μH[s] E ≠ ∞) :
    μH[t] E = 0 := by
  rw [measure_eq]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ₀ hδ₀ => ?_)
  have lim : Tendsto (fun δ : ℝ≥0∞ => δ ^ (t - s) * μH[s] E) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ≥0∞ => δ ^ (t - s)) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := t - s)).tendsto 0
      rwa [ENNReal.zero_rpow_of_pos (by linarith)] at this
    simpa using ENNReal.Tendsto.mul_const (h.mono_left nhdsWithin_le_nhds) (.inr fin)
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ₀),
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1 h2
  exact (content_anti t (le_of_lt h1) E).trans ((content_jump hs hst δ h0
    (ne_top_of_lt h2) E).trans (by gcongr; exact content_le_measure s h0 E))

/-- The dimension as the atom defines it. -/
def dim (E : Set X) : ℝ≥0∞ := ⨅ (s : ℝ≥0) (_ : μH[s] E = 0), (s : ℝ≥0∞)

lemma zero_of_dim_lt {E : Set X} {s : ℝ≥0} (h : dim E < s) : μH[s] E = 0 := by
  simp only [dim, iInf_lt_iff] at h
  obtain ⟨t, ht, lt⟩ := h
  exact jump t.2 (by exact_mod_cast lt) (by simp [ht])

lemma top_of_lt_dim {E : Set X} {s : ℝ≥0} (h : (s : ℝ≥0∞) < dim E) : μH[s] E = ∞ := by
  by_contra fin
  obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  exact h2.not_ge (iInf₂_le t (jump s.2 (by exact_mod_cast h1) fin))

/-- The definition of the atom and that of Mathlib agree. -/
theorem dim_eq (E : Set X) : dim E = dimH E := by
  rw [dimH_def]
  apply le_antisymm
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    exact le_iSup₂_of_le s (top_of_lt_dim hs) le_rfl
  · refine iSup₂_le fun s hs => ?_
    by_contra! h
    simp [zero_of_dim_lt h] at hs

lemma dim_le {E : Set X} {a : ℝ≥0∞} (h : ∀ t : ℝ≥0, a < t → μH[t] E = 0) : dim E ≤ a := by
  by_contra! lt
  obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp lt
  exact h2.not_ge (iInf₂_le t (h t h1))

/-! ### Step 3 -/

lemma dim_mono {E F : Set X} (h : E ⊆ F) : dim E ≤ dim F :=
  dim_le fun _ ht => nonpos_iff_eq_zero.mp ((measure_mono' _ h).trans_eq (zero_of_dim_lt ht))

/-- Part (c). -/
theorem dim_unions (E : ℕ → Set X) : dim (⋃ j, E j) = ⨆ j, dim (E j) := by
  apply le_antisymm
  · refine dim_le fun t ht => nonpos_iff_eq_zero.mp ((unions t E).trans_eq ?_)
    exact ENNReal.tsum_eq_zero.mpr fun j => zero_of_dim_lt ((le_iSup (fun j => dim (E j)) j).trans_lt ht)
  · exact iSup_le fun j => dim_mono (subset_iUnion E j)

lemma dim_point (x : X) : dim {x} = 0 := by
  refine nonpos_iff_eq_zero.mp (dim_le fun t ht => ?_)
  rw [measure_eq]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ _ => ?_)
  refine (content_le (fun _ => {x}) (subset_iUnion (fun _ : ℕ => ({x} : Set X)) 0) (by simp)).trans ?_
  have : 0 < (t : ℝ) := by exact_mod_cast ht
  simp [cost, ENNReal.zero_rpow_of_pos this]

/-- Part (c), countable sets. -/
theorem dim_countable {E : Set X} (h : E.Countable) : dim E = 0 := by
  rcases E.eq_empty_or_nonempty with rfl | hn
  · refine nonpos_iff_eq_zero.mp (dim_le fun t _ => ?_)
    simp
  · obtain ⟨f, rfl⟩ := h.exists_eq_range hn
    have : range f = ⋃ j, {f j} := by ext; simp [eq_comm]
    rw [this, dim_unions]
    simp [dim_point]

/-! ### Step 4 -/

/-- Part (d), the measures. -/
theorem maps {E : Set X} {f : X → Y} {C α : ℝ≥0} (hC : 0 < C) (hα : 0 < α)
    (hf : ∀ x ∈ E, ∀ y ∈ E, edist (f x) (f y) ≤ C * edist x y ^ (α : ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    μH[s / α] (f '' E) ≤ (C : ℝ≥0∞) ^ (s / α) * μH[s] E := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hsa : 0 ≤ s / α := by positivity
  have fin : (C : ℝ≥0∞) ^ (s / α) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hsa ENNReal.coe_ne_top
  have diam (U : Set X) : ediam (f '' (U ∩ E)) ≤ C * ediam U ^ (α : ℝ) := by
    refine ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine (hf x hx.2 y hy.2).trans ?_
    gcongr
    exact edist_le_ediam_of_mem hx.1 hy.1
  have one (δ : ℝ≥0∞) : content (s / α) (C * δ ^ (α : ℝ)) (f '' E) ≤
      (C : ℝ≥0∞) ^ (s / α) * content s δ E := by
    refine le_mul_content (ENNReal.rpow_pos (by exact_mod_cast hC) ENNReal.coe_ne_top).ne' fin
      fun U cov small => ?_
    refine (content_le (fun n => f '' (U n ∩ E)) ?_ fun n => (diam _).trans ?_).trans ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (cov hx)
      exact mem_iUnion.mpr ⟨n, x, ⟨hn, hx⟩, rfl⟩
    · gcongr; exact small n
    unfold cost
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => iSup_le fun hn => ?_
    have hU : (U n).Nonempty := (hn.of_image).mono inter_subset_left
    simp only [hU, iSup_pos]
    calc ediam (f '' (U n ∩ E)) ^ (s / α) ≤ (C * ediam (U n) ^ (α : ℝ)) ^ (s / α) := by
          gcongr; exact diam _
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hsa, ← ENNReal.rpow_mul, mul_div_cancel₀ _ ha.ne']
  rw [measure_eq (s / α)]
  refine iSup₂_le fun δ' hδ' => ?_
  have lim : Tendsto (fun δ : ℝ≥0∞ => (C : ℝ≥0∞) * δ ^ (α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ≥0∞ => δ ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := (α : ℝ))).tendsto 0
      rwa [ENNReal.zero_rpow_of_pos ha] at this
    simpa using ENNReal.Tendsto.const_mul (h.mono_left nhdsWithin_le_nhds)
      (.inr (ENNReal.coe_ne_top (r := C)))
  obtain ⟨δ, h1, h0⟩ := ((lim.eventually (Iio_mem_nhds hδ')).and self_mem_nhdsWithin).exists
  exact (content_anti _ (le_of_lt h1) _).trans ((one δ).trans (by
    gcongr; exact content_le_measure s h0 E))

/-- Part (d), the dimensions. -/
theorem dim_maps {E : Set X} {f : X → Y} {C α : ℝ≥0} (hC : 0 < C) (hα : 0 < α)
    (hf : ∀ x ∈ E, ∀ y ∈ E, edist (f x) (f y) ≤ C * edist x y ^ (α : ℝ)) :
    dim (f '' E) ≤ (α : ℝ≥0∞)⁻¹ * dim E := by
  refine dim_le fun t ht => ?_
  have h : dim E < (α * t : ℝ≥0) := by
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (.inl (by simpa using hα.ne'))
      (.inl ENNReal.coe_ne_top)] at ht
    rwa [mul_comm, ENNReal.coe_mul]
  have ha : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  have := maps hC hα hf (s := (α * t : ℝ≥0)) (NNReal.coe_nonneg _)
  rw [zero_of_dim_lt h, mul_zero, NNReal.coe_mul, mul_div_cancel_left₀ _ ha] at this
  exact nonpos_iff_eq_zero.mp this

/-! ### Step 5 -/

variable {d : ℕ}

def cube (z : Fin d → ℝ) (l : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (z i) (z i + l)}

lemma diam_cube (z : Fin d → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ediam (cube z l) ≤ ENNReal.ofReal (√d * l) := by
  refine ediam_le fun x hx y hy => ?_
  rw [edist_dist, EuclideanSpace.dist_eq]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, l ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have : dist (x i) (y i) ≤ l := by
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
        gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; simp

/-- A cube with the side 1 is covered by `k ^ d` cubes with the diameter `√d / k`. -/
lemma measure_cube (z : Fin d → ℝ) : μH[d] (cube z 1) ≤ ENNReal.ofReal (√d ^ d) := by
  let r (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (√d * (1 / ((k : ℝ) + 1)))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul √d)
  have h := hausdorffMeasure_le_liminf_sum (d : ℝ) (cube z 1) r hr
    (fun k (j : Fin d → Fin (k+1)) => cube (fun i => z i + j i * (1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1)))
    (.of_forall fun k j => diam_cube _ (by positivity)) (.of_forall fun k x hx => ?_)
  · refine h.trans (liminf_le_of_le (h := fun b hb => ?_))
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ((Finset.sum_le_card_nsmul _ _ (r k ^ (d : ℝ)) fun j _ => ?_).trans_eq ?_)
    · gcongr; exact diam_cube _ (by positivity)
    · have : (0 : ℝ) < k + 1 := by positivity
      rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      rw [mul_pow, one_div, inv_pow]
      field_simp
  · have pos : (0 : ℝ) < k + 1 := by positivity
    have pick (i : Fin d) : ∃ j : Fin (k+1), x i ∈ Icc (z i + j * (1 / ((k : ℝ) + 1)))
        (z i + j * (1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1)) := by
      have h0 : 0 ≤ (x i - z i) * (k + 1) := mul_nonneg (by linarith [(hx i).1]) pos.le
      have h1 : (x i - z i) * (k + 1) ≤ k + 1 := by nlinarith [(hx i).2]
      by_cases e : (x i - z i) * (k + 1) < k + 1
      · refine ⟨⟨⌊(x i - z i) * (k + 1)⌋₊, (Nat.floor_lt h0).mpr (by exact_mod_cast e)⟩, ?_, ?_⟩
        · have := Nat.floor_le h0
          have := (div_le_iff₀ pos).mpr this
          simp only [one_div, ← div_eq_mul_inv]; linarith
        · have := (Nat.lt_floor_add_one ((x i - z i) * (k + 1))).le
          have := (le_div_iff₀ pos).mpr this
          rw [add_div] at this
          simp only [one_div, ← div_eq_mul_inv] at *; linarith
      · refine ⟨Fin.last k, ?_, ?_⟩
        · have := (div_le_iff₀ pos).mpr (show (k : ℝ) ≤ (x i - z i) * (k + 1) by linarith)
          simp only [one_div, ← div_eq_mul_inv, Fin.val_last]; linarith
        · have : (k : ℝ) * (1 / (k + 1)) + 1 / (k + 1) = 1 := by field_simp
          simp only [Fin.val_last]; linarith [(hx i).2]
    choose j hj using pick
    exact mem_iUnion.mpr ⟨j, hj⟩

lemma dim_le_dimension (E : Set (EuclideanSpace ℝ (Fin d))) : dim E ≤ d := by
  have cover : (univ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ⋃ j : ℕ, cube (fun i => (((Encodable.decode j).getD 0 : Fin d → ℤ) i : ℝ)) 1 := by
    intro x _
    refine mem_iUnion.mpr ⟨Encodable.encode fun i => ⌊x i⌋, fun i => ?_⟩
    simp only [Encodable.encodek, Option.getD_some]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  refine (dim_mono ((subset_univ E).trans cover)).trans ((dim_unions _).trans_le (iSup_le fun j => ?_))
  refine dim_le fun t ht => jump (Nat.cast_nonneg d) (by exact_mod_cast ht)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (measure_cube _))

/-- The volume of a ball bounds every covering from below. -/
lemma measure_ball_pos (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < μH[d] (ball x ρ) := by
  let v : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv : v ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hv' : v ≠ ∞ := measure_ball_lt_top.ne
  refine (ENNReal.div_pos (Metric.measure_ball_pos volume x hρ).ne' hv').trans_le ?_
  refine le_trans ?_ (content_le_measure (d : ℝ) one_pos _)
  refine le_iInf fun U => le_iInf fun cov => le_iInf fun small => ?_
  rw [ENNReal.div_le_iff hv hv', cost, ← ENNReal.tsum_mul_right]
  refine (measure_mono cov).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  rcases (U n).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h]
  have fin : ediam (U n) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (small n)
  have inBall : U n ⊆ closedBall y (diam (U n)) := fun w hw =>
    dist_le_diam_of_mem' fin hw hy
  refine (measure_mono inBall).trans_eq ?_
  rw [Measure.addHaar_closedBall _ _ diam_nonneg, finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow diam_nonneg, diam, ENNReal.ofReal_toReal fin]
  have ne : (U n).Nonempty := ⟨y, hy⟩
  simp [ne, v]

/-- Part (e). -/
theorem dim_of_ball {E : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ball x ρ ⊆ E) : dim E = d := by
  refine le_antisymm (dim_le_dimension E) ?_
  by_contra! lt
  have := zero_of_dim_lt (E := E) (s := (d : ℝ≥0)) (by simpa using lt)
  exact ((measure_ball_pos x hρ).trans_le (measure_mono' _ h)).ne' (by simpa using this)

/-- ana.fractals.rules.proof. All parts, with the dimension of Mathlib. -/
theorem rules :
    (∀ (s : ℝ) (E : ℕ → Set X), 0 ≤ s → μH[s] (⋃ j, E j) ≤ ∑' j, μH[s] (E j)) ∧
    (∀ (s η : ℝ) (E F : Set X), 0 ≤ s → 0 < η → (∀ x ∈ E, ∀ y ∈ F, η ≤ dist x y) →
      μH[s] (E ∪ F) = μH[s] E + μH[s] F) ∧
    (∀ (s : ℝ) (E : Set X), 0 ≤ s → μH[s] E < ∞ → ∀ t > s, μH[t] E = 0) ∧
    (∀ (s : ℝ≥0) (E : Set X), (s < dimH E → μH[s] E = ∞) ∧ (dimH E < s → μH[s] E = 0)) ∧
    (∀ E : ℕ → Set X, dimH (⋃ j, E j) = ⨆ j, dimH (E j)) ∧
    (∀ E : Set X, E.Countable → dimH E = 0) ∧
    (∀ (E : Set X) (f : X → Y) (C α : ℝ≥0), 0 < C → 0 < α →
      (∀ x ∈ E, ∀ y ∈ E, edist (f x) (f y) ≤ C * edist x y ^ (α : ℝ)) →
      (∀ s : ℝ, 0 ≤ s → μH[s / α] (f '' E) ≤ (C : ℝ≥0∞) ^ (s / α) * μH[s] E) ∧
      dimH (f '' E) ≤ (α : ℝ≥0∞)⁻¹ * dimH E) ∧
    (∀ (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
      0 < ρ → ball x ρ ⊆ E → dimH E = d) := by
  simp only [← dim_eq]
  exact ⟨fun s E _ => unions s E, fun s η E F _ h sep => separated s h sep,
    fun s E hs fin t ht => jump hs ht fin.ne, fun s E => ⟨top_of_lt_dim, zero_of_dim_lt⟩,
    dim_unions, fun E => dim_countable,
    fun E f C α hC ha hf => ⟨fun s hs => maps hC ha hf hs, dim_maps hC ha hf⟩,
    fun d E x ρ => dim_of_ball⟩

end
end Arche.Lessons.Fractals.Rules
