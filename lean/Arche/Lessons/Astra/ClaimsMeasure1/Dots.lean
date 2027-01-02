import Mathlib
import Arche.Lessons.DedekindZeta.LatticePoints
set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsMeasure1.Dots

open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section

abbrev Plane := Fin 2 → ℝ
abbrev Grid := Fin 2 → ℤ

open Arche.Lessons.DedekindZeta.LatticePoints

/-- Count integer indices whose grid dot belongs to the figure. -/
def dots (A : Set Plane) (n : ℕ) : ℝ :=
  ({z : Grid | (n:ℝ)⁻¹ • real z ∈ A}.ncard : ℝ) / (n:ℝ)^2

def HasSize (A : Set Plane) (a : ℝ) := Tendsto (dots A) atTop (𝓝 a)

/-- Half-open chessboard squares are indexed by their lower left corner.
A square is counted once whenever it meets the border. -/
def Thin (A : Set Plane) : Prop :=
  Tendsto (fun n : ℕ => ((corner n '' frontier A).ncard : ℝ) / (n:ℝ)^2) atTop (𝓝 0)

def Figure (A : Set Plane) := Bornology.IsBounded A ∧ Thin A

variable {A B : Set Plane}

private def region (A : Set Plane) (t : ℝ) := {y | corner t y ∈ corner t '' A}

private lemma region_bounds (A : Set Plane) {t : ℝ} (ht : 0 < t) :
    A ⊆ region A t ∧ region A t ⊆ Metric.cthickening (2*t⁻¹) A := by
  refine ⟨fun y hy => ⟨y,hy,rfl⟩,?_⟩
  rintro y ⟨x,hx,e⟩
  apply Metric.mem_cthickening_of_dist_le y x _ _ hx
  have a := dist_corner ht x
  rw [e] at a
  exact (dist_triangle_left y x (t⁻¹ • real (corner t y))).trans (by linarith [dist_corner ht y])

private lemma region_volume (h : Bornology.IsBounded A) {t : ℝ} (ht : 0 < t) :
    volume.real (region A t) = ((corner t '' A).ncard : ℝ) / t^2 := by
  have bb : Bornology.IsBounded (Metric.cthickening t⁻¹ A) := h.cthickening
  have fin : (corner t '' A).Finite := by
    apply (finite_points bb ht).subset
    rintro _ ⟨x,hx,rfl⟩
    exact Metric.mem_cthickening_of_dist_le _ x _ _ hx (dist_corner ht x)
  have e : region A t = ⋃ z ∈ fin.toFinset, {y | corner t y = z} := by
    ext y
    simp [region,eq_comm]
  have hfin : ∀ z ∈ fin.toFinset, volume {y | corner t y = z} ≠ ⊤ := by
    intro z _
    rw [corner_eq_iff ht, volume_pi_pi]
    exact ENNReal.prod_ne_top fun i _ => by simp
  rw [e, measureReal_biUnion_finset _ _ hfin]
  · simp_rw [volume_corner ht]
    rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ fin, div_eq_mul_inv]
    simp
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun y (h : corner t y = a) (h' : corner t y = b) =>
      hab (h.symm.trans h')
  · exact fun z _ => measurable_corner t z

private lemma cell_limit (h : IsCompact A) :
    Tendsto (fun n : ℕ => ((corner n '' A).ncard : ℝ) / (n:ℝ)^2) atTop
      (𝓝 (volume.real A)) := by
  have lim : Tendsto (fun n : ℕ => 2 * (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2)
  have lim' := (ENNReal.tendsto_toReal (h.measure_lt_top (μ := volume)).ne).comp
    ((tendsto_measure_cthickening_of_isCompact h).comp lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [← region_volume h.isBounded pos]
    have sub := region_bounds A pos
    exact measureReal_mono sub.1
      (h.isBounded.cthickening.subset sub.2).measure_lt_top.ne
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [← region_volume h.isBounded pos]
    exact measureReal_mono (region_bounds A pos).2 h.isBounded.cthickening.measure_lt_top.ne

theorem thin_iff (h : Bornology.IsBounded A) : Thin A ↔ volume (frontier A) = 0 := by
  have hc : IsCompact (frontier A) := h.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hl := cell_limit hc
  rw [← measureReal_eq_zero_iff hc.measure_lt_top.ne]
  exact ⟨fun t => tendsto_nhds_unique hl t,fun e => by rw [e] at hl; exact hl⟩

private lemma borel_limit (hb : Bornology.IsBounded A) (hm : MeasurableSet A)
    (hf : volume (frontier A) = 0) : HasSize A (volume.real A) := by
  unfold HasSize dots
  simpa [Function.comp_def,Nat.card_coe_set_eq] using
    (integer_points hb hm hf).comp tendsto_natCast_atTop_atTop

private lemma dots_mono (hs : A ⊆ B) (hb : Bornology.IsBounded B) (n : ℕ) (hn : 0 < n) :
    dots A n ≤ dots B n := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold dots
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ hz => hs hz) (finite_points hb ht))

/-- The sandwich by interior and closure includes figures with arbitrary
choices of boundary points, even when they are not Borel sets. -/
theorem size (h : Figure A) : HasSize A (volume.real A) := by
  have hf := (thin_iff h.1).mp h.2
  have a := borel_limit (h.1.subset interior_subset) isOpen_interior.measurableSet
    (measure_mono_null frontier_interior_subset hf)
  have b := borel_limit h.1.closure isClosed_closure.measurableSet
    (measure_mono_null frontier_closure_subset hf)
  rw [measureReal_congr (interior_ae_eq_of_null_frontier hf)] at a
  rw [measureReal_congr (closure_ae_eq_of_null_frontier hf)] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
    ((eventually_gt_atTop 0).mono (dots_mono interior_subset h.1))
    ((eventually_gt_atTop 0).mono (dots_mono subset_closure h.1.closure))

theorem additive (ha : Figure A) (hb : Figure B) (hd : volume (A ∩ B) = 0) :
    Figure (A ∪ B) ∧ HasSize (A ∪ B) (volume.real A + volume.real B) := by
  have a := (thin_iff ha.1).mp ha.2
  have b := (thin_iff hb.1).mp hb.2
  have hu : Figure (A ∪ B) := by
    refine ⟨ha.1.union hb.1,(thin_iff (ha.1.union hb.1)).mpr ?_⟩
    exact measure_mono_null (frontier_union_subset A B)
      (measure_union_null (measure_mono_null inter_subset_left a)
        (measure_mono_null inter_subset_right b))
  have eq := measureReal_union₀ (s := A) (nullMeasurableSet_of_null_frontier b) hd
    ha.1.measure_lt_top.ne hb.1.measure_lt_top.ne
  exact ⟨hu, by rw [← eq]; exact size hu⟩

private lemma image_figure (h : Figure A) (f : Plane ≃ₜ Plane)
    (null : volume (f '' frontier A) = 0) : Figure (f '' A) := by
  have b := (h.1.isCompact_closure.image f.continuous).isBounded.subset
    (image_mono (subset_closure (s := A)))
  rw [f.image_frontier] at null
  exact ⟨b,(thin_iff b).mpr null⟩

theorem linear (h : Figure A) (f : Plane →ₗ[ℝ] Plane) (hf : LinearMap.det f ≠ 0) :
    Figure (f '' A) ∧ volume.real (f '' A) = |LinearMap.det f| * volume.real A ∧
    HasSize (f '' A) (|LinearMap.det f| * volume.real A) := by
  have null : volume (f '' frontier A) = 0 := by
    rw [Measure.addHaar_image_linearMap, (thin_iff h.1).mp h.2, mul_zero]
  have hi : Figure (f '' A) := image_figure h
    (f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph null
  have eq : volume.real (f '' A) = |LinearMap.det f| * volume.real A := by
    rw [measureReal_def,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _),measureReal_def]
  exact ⟨hi,eq,by rw [← eq]; exact size hi⟩

theorem translate (h : Figure A) (a : Plane) :
    Figure ((fun x => x+a) '' A) ∧ HasSize ((fun x => x+a) '' A) (volume.real A) := by
  have eq (s : Set Plane) : volume ((fun x => x+a) '' s) = volume s := by
    rw [show (fun x => x+a) '' s = (fun x => x+(-a)) ⁻¹' s by
      ext x
      simp only [mem_image,mem_preimage]
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa using hy
      · intro hx
        exact ⟨_,hx,by simp⟩]
    exact measure_preimage_add_right volume _ _
  have f : Figure ((fun x => x+a) '' A) := image_figure h (Homeomorph.addRight a)
    ((eq _).trans ((thin_iff h.1).mp h.2))
  refine ⟨f,?_⟩
  have hs := size f
  rwa [measureReal_def,eq] at hs

def turn (α : ℝ) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin' !![Real.cos α, -Real.sin α; Real.sin α, Real.cos α]

theorem move (h : Figure A) (α : ℝ) (a : Plane) :
    Figure ((fun x => turn α x + a) '' A) ∧
    HasSize ((fun x => turn α x + a) '' A) (volume.real A) := by
  have hd : LinearMap.det (turn α) = 1 := by
    simp [turn,Matrix.det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq α]
  obtain ⟨b,eq,_⟩ := linear h (turn α) (by rw [hd]; norm_num)
  have f := translate b a
  rw [image_image,eq,hd,abs_one,one_mul] at f
  exact f

def rect (s t a b : ℝ) : Set Plane :=
  univ.pi ![Ico s (s+a),Ico t (t+b)]

theorem rectangle (s t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Figure (rect s t a b) ∧ HasSize (rect s t a b) (a*b) := by
  have bound : Bornology.IsBounded (rect s t a b) := by
    apply Bornology.isBounded_pi.mpr
    right
    intro i
    fin_cases i <;> exact Metric.isBounded_Ico _ _
  have cv : Convex ℝ (rect s t a b) := by
    apply convex_pi
    intro i _
    fin_cases i <;> exact convex_Ico _ _
  have fig : Figure (rect s t a b) := ⟨bound,(thin_iff bound).mpr (cv.addHaar_frontier volume)⟩
  have eq : volume.real (rect s t a b) = a*b := by
    rw [rect,measureReal_def,volume_pi_pi,Fin.prod_univ_two]
    simp [Real.volume_Ico, ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  exact ⟨fig,by rw [← eq]; exact size fig⟩

/-- The same count for arbitrary choices on the four sides, by comparison
with the open and closed rectangles. -/
theorem boxed (s t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set Plane)
    (lo : univ.pi ![Ioo s (s+a),Ioo t (t+b)] ⊆ A)
    (hi : A ⊆ univ.pi ![Icc s (s+a),Icc t (t+b)]) : HasSize A (a*b) := by
  let U : Set Plane := univ.pi ![Ioo s (s+a),Ioo t (t+b)]
  let K : Set Plane := univ.pi ![Icc s (s+a),Icc t (t+b)]
  have bk : Bornology.IsBounded K := by
    refine Bornology.isBounded_pi.mpr (Or.inr fun i => ?_)
    fin_cases i <;> exact Metric.isBounded_Icc _ _
  have ba := bk.subset hi
  have cu : Convex ℝ U := by
    apply convex_pi
    intro i _
    fin_cases i <;> exact convex_Ioo _ _
  have ck : Convex ℝ K := by
    apply convex_pi
    intro i _
    fin_cases i <;> exact convex_Icc _ _
  have lu := size (A := U) ⟨ba.subset lo,(thin_iff (ba.subset lo)).mpr (cu.addHaar_frontier volume)⟩
  have lk := size (A := K) ⟨bk,(thin_iff bk).mpr (ck.addHaar_frontier volume)⟩
  have eu : volume.real U = a*b := by
    rw [measureReal_def,volume_pi_pi,Fin.prod_univ_two]
    simp [Real.volume_Ioo, ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  have ek : volume.real K = a*b := by
    rw [measureReal_def,volume_pi_pi,Fin.prod_univ_two]
    simp [Real.volume_Icc, ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rw [eu] at lu
  rw [ek] at lk
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lu lk
    ((eventually_gt_atTop 0).mono (dots_mono lo ba))
    ((eventually_gt_atTop 0).mono (dots_mono hi bk))

theorem certificate :
    (type_of% rectangle) ∧ (type_of% boxed) ∧ (type_of% (@thin_iff)) ∧ (type_of% (@size)) ∧
    (type_of% (@additive)) ∧ (type_of% (@move)) :=
  ⟨rectangle,boxed,@thin_iff,@size,@additive,@move⟩

end
end Arche.Lessons.Astra.ClaimsMeasure1.Dots
