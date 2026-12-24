import Arche.Lessons.IntegralGeometry.CauchySurface
import Arche.Lessons.Fractals.Rules
import Arche.Lessons.LebesgueMeasure.Caratheodory
import Arche.Lessons.LebesgueMeasure.Unique

/-!
# Area by coverings (`geo.integral.hausdorff-area`)
-/

namespace Arche.Lessons.IntegralGeometry.HausdorffArea
open Set Real MeasureTheory Metric Measure Filter CauchyMean CauchySurface
open Fractals.Rules (cost content content_le le_mul_content measure_eq unions separated measure_mono')
open LebesgueMeasure (Caratheodory.cuts)
open scoped ENNReal RealInnerProductSpace Topology Function
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- `H²_δ(E)`: the infimum of `∑ |Uᵢ|²` over all sequences of sets of diameter at most `δ` that
cover `E`. -/
def Hd (δ : ℝ≥0∞) (E : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ i, U i) (_ : ∀ i, ediam (U i) ≤ δ), ∑' i, ediam (U i) ^ 2

/-- `H²(E)`, the supremum of `H²_δ(E)` over all `δ > 0`. -/
def H (E : Set X) : ℝ≥0∞ := ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), Hd δ E

lemma cost_two (U : ℕ → Set X) : cost 2 U = ∑' i, ediam (U i) ^ 2 := by
  refine tsum_congr fun i => ?_
  rcases (U i).eq_empty_or_nonempty with h|h
  · simp [h]
  · simp only [h,iSup_pos]; exact_mod_cast ENNReal.rpow_natCast _ 2

lemma Hd_eq (δ : ℝ≥0∞) (E : Set X) : Hd δ E = content 2 δ E := by
  simp only [Hd,content,cost_two]

/-- The measure `H²` defined by coverings is Mathlib's Hausdorff measure, on all sets. -/
theorem H_eq [MeasurableSpace X] [BorelSpace X] (E : Set X) : H E = μH[2] E := by
  rw [measure_eq]; simp only [H,Hd_eq]

lemma Hd_le {δ : ℝ≥0∞} {E : Set X} (U : ℕ → Set X) (h : E ⊆ ⋃ i, U i) (d : ∀ i, ediam (U i) ≤ δ) :
    Hd δ E ≤ ∑' i, ediam (U i) ^ 2 := by
  rw [Hd_eq,← cost_two]; exact content_le U h d

lemma Hd_le_H {δ : ℝ≥0∞} (h : 0 < δ) (E : Set X) : Hd δ E ≤ H E := le_iSup₂_of_le δ h le_rfl

/-! ### Step 1: Borel sets are measurable

The facts used are the three that the prose takes from `ana.fractals.rules`: monotony, countable
subadditivity, and additivity for two sets at a positive distance. -/

section borel
variable [MeasurableSpace X] [BorelSpace X]

/-- `H²` as an outer measure. -/
def outer (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : OuterMeasure X where
  measureOf := H
  empty := le_antisymm (iSup₂_le fun δ _ => (Hd_le (fun _ => ∅) (empty_subset _) (by simp)).trans
    (by simp)) bot_le
  mono {E F} h := by rw [H_eq,H_eq]; exact measure_mono' 2 h
  iUnion_nat E _ := by simp only [H_eq]; exact unions 2 E

lemma mono {E F : Set X} (h : E ⊆ F) : H E ≤ H F := (outer X).mono h

lemma apart {η : ℝ} (hη : 0 < η) {E F : Set X} (h : ∀ x ∈ E, ∀ y ∈ F, η ≤ dist x y) :
    H (E ∪ F) = H E + H F := by
  rw [H_eq,H_eq,H_eq]; exact separated 2 hη h

/-- The points of `A` at a distance of at least `1/(k+1)` from `C`. -/
def far (A C : Set X) (k : ℕ) : Set X := {x ∈ A | 1/((k:ℝ)+1) ≤ infDist x C}

/-- The layers `Rₖ`. -/
def layer (A C : Set X) (k : ℕ) : Set X := far A C (k+1) \ far A C k

variable {A C : Set X}

omit [MeasurableSpace X] [BorelSpace X] in
lemma far_mono {k l : ℕ} (h : k ≤ l) : far A C k ⊆ far A C l := fun _ hx =>
  ⟨hx.1,(one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)).trans hx.2⟩

omit [MeasurableSpace X] [BorelSpace X] in
lemma layer_bounds {k : ℕ} {x : X} (hx : x ∈ layer A C k) :
    1/((k:ℝ)+2) ≤ infDist x C ∧ infDist x C < 1/((k:ℝ)+1) := by
  refine ⟨?_,by_contra fun h => hx.2 ⟨hx.1.1,not_lt.mp h⟩⟩
  have := hx.1.2
  push_cast at this
  rwa [add_assoc,one_add_one_eq_two] at this

lemma add_far (k : ℕ) : H (A ∩ C) + H (far A C k) ≤ H A := by
  rw [← apart (η := 1/((k:ℝ)+1)) (by positivity) fun x hx y hy => by
    rw [dist_comm]; exact hy.2.trans (infDist_le_dist_of_mem hx.2)]
  exact mono (union_subset inter_subset_left fun x hx => hx.1)

/-- Every second layer: the sum over finitely many of them is at most `H²(A)`. -/
lemma add_layers (p m : ℕ) : ∑ i ∈ Finset.range m, H (layer A C (2*i+p)) ≤ H A := by
  have h : ∑ i ∈ Finset.range m, H (layer A C (2*i+p)) =
      H (⋃ i ∈ Finset.range m, layer A C (2*i+p)) := by
    induction m with
    | zero =>
      rw [Finset.sum_range_zero,show (⋃ i ∈ Finset.range 0, layer A C (2*i+p)) = ∅ by simp]
      exact (outer X).empty.symm
    | succ m ih =>
      have hη : 0 < 1/(2*(m:ℝ)+p+1/2) - 1/(2*(m:ℝ)+p+1) :=
        sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
      rw [Finset.sum_range_succ,ih,Finset.range_add_one,Finset.set_biUnion_insert,union_comm]
      refine (apart hη fun x hx y hy => ?_).symm
      simp only [mem_iUnion,Finset.mem_range] at hx
      obtain ⟨i,hi,hx⟩ := hx
      have h1 := (layer_bounds hx).1
      have h2 := (layer_bounds hy).2
      have h3 : infDist x C ≤ infDist y C + dist x y := infDist_le_infDist_add_dist
      have h4 : 1/(2*(m:ℝ)+p+1/2) ≤ 1/(((2*i+p:ℕ):ℝ)+2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
        push_cast; linarith
      push_cast at h2 h4
      push_cast at h1
      linarith
  rw [h]
  exact mono (iUnion₂_subset fun i _ x hx => hx.1.1)

lemma sum_layers (hA : H A ≠ ∞) : ∑' k, H (layer A C k) ≠ ∞ := by
  rw [← tsum_even_add_odd (f := fun k => H (layer A C k)) CompleteLattice.summable CompleteLattice.summable]
  refine ENNReal.add_ne_top.mpr ⟨?_,?_⟩
  · exact ne_top_of_le_ne_top hA (ENNReal.tsum_le_of_sum_range_le fun m => add_layers 0 m)
  · exact ne_top_of_le_ne_top hA (ENNReal.tsum_le_of_sum_range_le fun m => add_layers 1 m)

/-- What lies outside the closed set is reached by one `Aₖ` and the later layers. -/
lemma rest (hC : IsClosed C) (hn : C.Nonempty) (k : ℕ) :
    H (A \ C) ≤ H (far A C k) + ∑' j, H (layer A C (j+k)) := by
  have hs : A \ C ⊆ far A C k ∪ ⋃ j, layer A C (j+k) := by
    rintro x ⟨hx,hxC⟩
    have hpos : 0 < infDist x C := (hC.notMem_iff_infDist_pos hn).mp hxC
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hpos
    classical
    have hex : ∃ m, x ∈ far A C m := ⟨m,hx,hm.le⟩
    by_cases h : x ∈ far A C k
    · exact .inl h
    have hk : k < Nat.find hex := by
      by_contra! hc; exact h (far_mono hc (Nat.find_spec hex))
    refine .inr (mem_iUnion.mpr ⟨Nat.find hex-1-k,?_⟩)
    have e : Nat.find hex-1-k+k+1 = Nat.find hex := by omega
    exact ⟨by rw [e]; exact Nat.find_spec hex,Nat.find_min hex (by omega)⟩
  refine (mono hs).trans ((measure_union_le (μ := outer X) _ _).trans ?_)
  exact add_le_add le_rfl (measure_iUnion_le (μ := outer X) _)

/-- Every closed set is measurable in the sense of Carathéodory. -/
theorem closed_cut (hC : IsClosed C) : (outer X).IsCaratheodory C := by
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro A
  change H (A ∩ C) + H (A \ C) ≤ H A
  rcases C.eq_empty_or_nonempty with rfl|hn
  · rw [inter_empty,sdiff_empty,show H (∅ : Set X) = 0 from (outer X).empty,zero_add]
  by_cases hA : H A = ∞
  · rw [hA]; exact le_top
  have hlim : Tendsto (fun k => H A + ∑' j, H (layer A C (j+k))) atTop (𝓝 (H A + 0)) :=
    (ENNReal.tendsto_sum_nat_add _ (sum_layers hA)).const_add _
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun k => ?_
  calc H (A ∩ C) + H (A \ C) ≤ H (A ∩ C) + (H (far A C k) + ∑' j, H (layer A C (j+k))) := by
        gcongr; exact rest hC hn k
    _ = (H (A ∩ C) + H (far A C k)) + ∑' j, H (layer A C (j+k)) := (add_assoc _ _ _).symm
    _ ≤ _ := by gcongr; exact add_far k

/-- Every Borel set is measurable in the sense of Carathéodory. -/
theorem borel_cut {B : Set X} (hB : MeasurableSet B) : (outer X).IsCaratheodory B := by
  have hc := Caratheodory.cuts (outer X)
  rw [BorelSpace.measurable_eq (α := X),borel_eq_generateFrom_isClosed] at hB
  induction B,hB using MeasurableSpace.generateFrom_induction with
  | hC t ht => exact closed_cut ht
  | empty => exact hc.2.2.2.2.2 _ (outer X).empty
  | compl t _ ih => exact hc.2.2.1 t ih
  | iUnion s _ ih => exact hc.2.2.2.1 s ih

/-- `H²` as a measure on the Borel sets. -/
def meas (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  (outer X).toMeasure fun _ hB => borel_cut hB

lemma meas_apply {B : Set X} (hB : MeasurableSet B) : meas X B = H B :=
  toMeasure_apply _ _ hB

end borel

/-! ### Step 2: planes -/

/-- A map that keeps distances keeps `H²`. -/
lemma H_isometry {g : X → Y} (hg : Isometry g) (E : Set X) : H (g '' E) = H E := by
  unfold H
  refine iSup_congr fun δ => iSup_congr fun _ => le_antisymm ?_ ?_
  · refine le_iInf fun U => le_iInf fun h => le_iInf fun d => ?_
    refine (Hd_le (fun i => g '' U i) ?_ fun i => (hg.ediam_image _).trans_le (d i)).trans_eq ?_
    · rw [← image_iUnion]; exact image_mono h
    · simp only [hg.ediam_image]
  · refine le_iInf fun V => le_iInf fun h => le_iInf fun d => ?_
    have hV (i) : ediam (g ⁻¹' V i) ≤ ediam (V i) := by
      rw [← hg.ediam_image]; exact ediam_mono (image_preimage_subset _ _)
    refine (Hd_le (fun i => g ⁻¹' V i) ?_ fun i => (hV i).trans (d i)).trans ?_
    · rw [← preimage_iUnion]; exact image_subset_iff.mp h
    · exact tsum_le_tsum fun i => by gcongr; exact hV i

/-- The plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The half-open unit square `W = [0,1)²`. -/
def W : Set Plane := WithLp.ofLp ⁻¹' LebesgueMeasure.Unique.Q (Fin 2)

lemma volume_W : volume W = 1 := by
  rw [W,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  simp [volume_pi_pi]

/-- The covering of the unit square by `k²` small squares. -/
lemma W_le : H W ≤ 2 := by
  have h := Fractals.Rules.measure_cube (d := 2) 0
  rw [Nat.cast_ofNat,← H_eq,Real.sq_sqrt (by norm_num),ENNReal.ofReal_ofNat] at h
  have hs : W ⊆ Fractals.Rules.cube 0 1 := fun x hx i => by
    have := hx i trivial
    exact ⟨this.1,by simpa using this.2.le⟩
  exact (mono hs).trans h

/-- A set lies in a closed square with the side `2|U|`. -/
lemma volume_le (U : Set Plane) : volume U ≤ 4 * ediam U ^ 2 := by
  rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  by_cases hU : ediam U = ∞
  · simp [hU]
  have hs : U ⊆ WithLp.ofLp ⁻¹' univ.pi fun i => Icc (x i-diam U) (x i+diam U) := by
    intro y hy i _
    have h1 : |y i-x i| ≤ dist y x := by
      rw [dist_eq_norm]; exact PiLp.norm_apply_le (y-x) i
    have h2 := abs_le.mp (h1.trans (dist_le_diam_of_mem' hU hy hx))
    constructor <;> linarith [h2.1,h2.2]
  refine (measure_mono hs).trans_eq ?_
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,volume_pi_pi]
  have e (i : Fin 2) : volume (Icc (x i-diam U) (x i+diam U)) = 2*ediam U := by
    rw [Real.volume_Icc,show x i+diam U-(x i-diam U) = 2*diam U by ring,
      ENNReal.ofReal_mul (by norm_num),diam,ENNReal.ofReal_toReal hU,ENNReal.ofReal_ofNat]
  simp only [e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_pow]; norm_num

lemma le_W : 1/4 ≤ H W := by
  refine le_trans (le_iInf fun U => le_iInf fun h => le_iInf fun _ => ?_) (Hd_le_H one_pos W)
  have h1 : 1 ≤ 4 * ∑' i, ediam (U i) ^ 2 := by
    rw [← volume_W,← ENNReal.tsum_mul_left]
    exact (measure_mono h).trans ((measure_iUnion_le _).trans
      (tsum_le_tsum fun i => volume_le _))
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num),mul_comm]
  exact h1

lemma W_pos : H W ≠ 0 := (lt_of_lt_of_le (by simp) le_W).ne'
lemma W_fin : H W ≠ ∞ := ne_top_of_le_ne_top (by norm_num) W_le

/-- On the Borel sets of `ℝ²` the measure `H²` is a multiple of the area, by the uniqueness of
translation invariant measures. -/
lemma plane {B : Set Plane} (hB : MeasurableSet B) : H B = H W * volume B := by
  let e : Plane → Fin 2 → ℝ := WithLp.ofLp
  have he : Measurable e := (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  let μ : Measure (Fin 2 → ℝ) := (meas Plane).map e
  have hμ {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S) : μ S = H (e ⁻¹' S) := by
    rw [Measure.map_apply he hS,meas_apply (he hS)]
  have : μ.IsAddLeftInvariant := ⟨fun v => by
    ext S hS
    have hm : Measurable fun x : Fin 2 → ℝ => v+x := measurable_const_add v
    rw [Measure.map_apply hm hS,hμ (hm hS),hμ hS,
      ← H_isometry (isometry_add_left (WithLp.toLp 2 v : Plane))]
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hx
      refine ⟨-WithLp.toLp 2 v+x,?_,by simp⟩
      change v+(-v+e x) ∈ S
      rwa [add_neg_cancel_left]⟩
  have hQ : MeasurableSet (LebesgueMeasure.Unique.Q (Fin 2)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hc : μ (LebesgueMeasure.Unique.Q (Fin 2)) = H W := hμ hQ
  have hu := LebesgueMeasure.Unique.unique μ (by rw [hc]; exact W_fin.lt_top)
  have ht : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) :=
    (PiLp.volume_preserving_toLp (Fin 2)).measurable
  have h := congrArg (fun m => m (WithLp.toLp 2 ⁻¹' B)) hu
  simp only [smul_apply,hc,smul_eq_mul] at h
  rw [hμ (ht hB),(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hB.nullMeasurableSet] at h
  exact h

/-- Every plane in `ℝ³` is the image of `ℝ²` under a map that keeps distances. -/
lemma plane_map {n : Space} (hn : ‖n‖ = 1) (d : ℝ) :
    ∃ g : Plane → Space, Isometry g ∧ range g = {x | ⟪n,x⟫ = d} := by
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ n)ᗮ).reindex (finCongr (dim_plane hn))
  refine ⟨fun y => d • n + (b.repr.symm y : Space),
    (isometry_add_left (d • n)).comp (isometry_subtypeVal.comp b.repr.symm.isometry),?_⟩
  rw [flat hn (d := d) (s := {x | ⟪n,x⟫ = d}) fun x hx => hx]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨b.repr.symm y,?_,rfl⟩
    rw [mem_ofPred_eq,mem_ofPred_eq,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm y).2]
    ring
  · rintro ⟨y,-,rfl⟩
    exact ⟨b.repr y,by simp⟩

/-- The area `α(E) = H²(E)/c` with `c = H²(W)`. -/
def α (E : Set Space) : ℝ≥0∞ := H E / H W

/-- The formula of part (b) for a Borel set `B` in a plane with the coordinates `g`. -/
lemma in_plane {g : Plane → Space} (hg : Isometry g) {B : Set Space} (hB : MeasurableSet B)
    (h : B ⊆ range g) : H B = H W * volume (g ⁻¹' B) := by
  rw [← plane (hg.continuous.measurable hB),← H_isometry hg,image_preimage_eq_of_subset h]

/-- The area is the normalised Hausdorff measure of Mathlib, on all sets. -/
lemma α_eq (E : Set Space) : α E = μHE[2] E := by
  obtain ⟨k,h⟩ : ∃ k : ℝ≥0∞, ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (E : Set X), μHE[2] E = k * H E := by
    refine ⟨(addHaarScalarFactor (volume : Measure Plane) μH[((2:ℕ):ℝ)] : NNReal),fun X _ _ _ E => ?_⟩
    have e : H E = μH[((2:ℕ):ℝ)] E := by rw [H_eq,Nat.cast_ofNat]
    rw [euclideanHausdorffMeasure_def,smul_apply,← e,ENNReal.smul_def,smul_eq_mul]
  have h1 := h Plane W
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,volume_W] at h1
  rw [h,α,ENNReal.eq_inv_of_mul_eq_one_left h1.symm,mul_comm,div_eq_mul_inv]

/-! ### Step 3: maps that do not stretch -/

lemma H_map {E : Set X} {f : X → Y} {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) ≤ q * dist x y) :
    H (f '' E) ≤ ENNReal.ofReal q ^ 2 * H E := by
  have hf' : ∀ x ∈ E, ∀ y ∈ E, edist (f x) (f y) ≤ ENNReal.ofReal q * edist x y := by
    intro x hx y hy
    rw [edist_dist,edist_dist,← ENNReal.ofReal_mul hq]
    exact ENNReal.ofReal_le_ofReal (hf x hx y hy)
  have hd (U : Set X) : ediam (f '' (U ∩ E)) ≤ ENNReal.ofReal q * ediam U := by
    refine ediam_le ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hf' x hx.2 y hy.2).trans (by gcongr; exact edist_le_ediam_of_mem hx.1 hy.1)
  refine iSup₂_le fun δ hδ => ?_
  rcases hq.eq_or_lt with rfl|hq
  · -- the image has at most one point
    have h0 : ediam (f '' E) ≤ 0 := by simpa using hd univ
    refine (Hd_le (fun i => f '' E) (subset_iUnion (fun _ : ℕ => f '' E) 0)
      fun _ => h0.trans hδ.le).trans ?_
    simp [nonpos_iff_eq_zero.mp h0]
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hδ' : 0 < δ / ENNReal.ofReal q := ENNReal.div_pos hδ.ne' ENNReal.ofReal_ne_top
  refine le_trans ?_ (mul_le_mul_right (Hd_le_H hδ' E) _)
  rw [Hd_eq (δ / ENNReal.ofReal q)]
  refine le_mul_content (pow_ne_zero 2 hq0) (by finiteness) fun U h d => ?_
  refine (Hd_le (fun i => f '' (U i ∩ E)) ?_ fun i => (hd _).trans ?_).trans ?_
  · rw [← image_iUnion,← iUnion_inter]; exact image_mono (subset_inter h le_rfl)
  · refine (mul_le_mul_right (d i) _).trans_eq (ENNReal.mul_div_cancel hq0 ENNReal.ofReal_ne_top)
  · rw [cost_two,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i => (pow_le_pow_left (hd (U i)) 2).trans_eq (mul_pow _ _ _)

/-- Certifies `geo.integral.hausdorff-area.proof`. Here `H` is `H²`, defined by coverings and
diameters on all subsets, and it is Mathlib's `μH[2]`.
(a) `H²` is an outer measure, every Borel set `B` cuts every set `A` additively, and `H²` is
countably additive on the Borel sets.
(b) Every plane is the image of `ℝ²` under a map `g` that keeps distances. For every such map and
every Borel set `B` in its image, `H²(B)` is `c` times the area of `B`, with one number
`c = H²([0,1)²)` between `1/4` and `2`. So `α = H²/c` is the usual area on planes. On all subsets
of `ℝ³` this `α` is Mathlib's measure `μHE[2]`.
(c) A map on `E` that multiplies distances by at most `q` multiplies the area by at most `q²`. -/
theorem hausdorff_area :
    (∀ E : Set Space, H E = μH[2] E) ∧
    (H (∅ : Set Space) = 0 ∧ (∀ E F : Set Space, E ⊆ F → H E ≤ H F) ∧
      (∀ E : ℕ → Set Space, H (⋃ i, E i) ≤ ∑' i, H (E i)) ∧
      (∀ B : Set Space, MeasurableSet B → ∀ A, H A = H (A ∩ B) + H (A \ B)) ∧
      ∀ B : ℕ → Set Space, (∀ i, MeasurableSet (B i)) → Pairwise (Disjoint on B) →
        H (⋃ i, B i) = ∑' i, H (B i)) ∧
    ((∀ (n : Space) (d : ℝ), ‖n‖ = 1 →
        ∃ g : Plane → Space, Isometry g ∧ range g = {x | ⟪n,x⟫ = d}) ∧
      1/4 ≤ H W ∧ H W ≤ 2 ∧
      (∀ g : Plane → Space, Isometry g → ∀ B ⊆ range g, MeasurableSet B →
        H B = H W * volume (g ⁻¹' B) ∧ α B = volume (g ⁻¹' B)) ∧
      ∀ E : Set Space, α E = μHE[2] E) ∧
    ∀ (E : Set Space) (f : Space → Space) (q : ℝ), 0 ≤ q →
      (∀ x ∈ E, ∀ y ∈ E, ‖f x-f y‖ ≤ q*‖x-y‖) → α (f '' E) ≤ ENNReal.ofReal q ^ 2 * α E := by
  have hc := Caratheodory.cuts (outer Space)
  refine ⟨H_eq,⟨(outer Space).empty,fun _ _ => mono,fun E => measure_iUnion_le (μ := outer Space) E,
    fun B hB => borel_cut hB,fun B hB hd => hc.2.2.2.2.1 B (fun i => borel_cut (hB i)) hd⟩,
    ⟨fun n d hn => plane_map hn d,le_W,W_le,fun g hg B h hB => ?_,α_eq⟩,fun E f q hq hf => ?_⟩
  · have h1 := in_plane hg hB h
    refine ⟨h1,?_⟩
    rw [α,h1,mul_comm,ENNReal.mul_div_cancel_right W_pos W_fin]
  · unfold α
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (H_map hq (by simpa only [dist_eq_norm] using hf)) _

end
end Arche.Lessons.IntegralGeometry.HausdorffArea
