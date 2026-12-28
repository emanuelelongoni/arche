import Arche.Lessons.Packing.Density

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory Filter Topology WithLp
open Arche.Lessons.Packing.Density

namespace Arche.Lessons.Astra.GeoEight1.Periodic

variable {n N : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def point (A : Mat n) (m : Fin n → ℤ) : Space n :=
  toLp 2 (A.mulVec (fun i => (m i : ℝ)))

def coset (A : Mat n) (v : Space n) : Set (Space n) :=
  range fun m => v + point A m

def unionSet (A : Mat n) (v : Fin N → Space n) : Set (Space n) :=
  ⋃ i, coset A (v i)

def box (n : ℕ) (S : ℝ) : Set (Fin n → ℝ) :=
  Set.pi univ fun _ => Ico 0 S

def cube (n : ℕ) (S : ℝ) : Set (Space n) :=
  ofLp ⁻¹' box n S

def cell (A : Mat n) : Set (Space n) :=
  ofLp ⁻¹' (A.mulVecLin '' box n 1)

lemma box_meas (n : ℕ) (S : ℝ) : MeasurableSet (box n S) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

lemma box_vol (n : ℕ) (S : ℝ) : volume (box n S) = (ENNReal.ofReal S)^n := by
  unfold box
  rw [Real.volume_pi_Ico (a := fun _ : Fin n => 0) (b := fun _ => S)]
  simp

lemma box_sub (n : ℕ) (S : ℝ) :
    box n S ⊆ Icc 0 (fun _ => S) := by
  intro p hp
  exact ⟨fun i => (hp i trivial).1, fun i => (hp i trivial).2.le⟩

lemma bound (A : Mat n) (S : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ofLp ⁻¹' (A.mulVecLin '' box n S) ⊆ closedBall (0 : Space n) d := by
  have hc := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => S)).image
    ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp A.mulVecLin.continuous_of_finiteDimensional)
  obtain ⟨d,hd,hs⟩ := hc.isBounded.subset_closedBall_lt 0 0
  refine ⟨d,hd,?_⟩
  rintro p ⟨q,hq,eq⟩
  exact hs ⟨q, box_sub _ _ hq, congrArg (toLp 2) eq⟩

lemma cell_props {A : Mat n} (ha : A.det ≠ 0) :
    MeasurableSet (cell A) ∧ volume.real (cell A) = |A.det| ∧ volume (cell A) ≠ ⊤ := by
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)
  let e := LinearEquiv.ofBijective A.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  have hm : MeasurableSet (A.mulVecLin '' box n 1) :=
    e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image'
      (box_meas _ _)
  have he : volume (cell A) = ENNReal.ofReal |A.det| := by
    unfold cell
    rw [(PiLp.volume_preserving_ofLp _).measure_preimage hm.nullMeasurableSet,
      Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, box_vol]
    simp
  exact ⟨hm.preimage (PiLp.volume_preserving_ofLp _).measurable,
    by rw [measureReal_def, he, ENNReal.toReal_ofReal (abs_nonneg _)], by simp [he]⟩

/-- Flooring the coordinates after applying the inverse matrix gives a unique tile. -/
lemma tile {A : Mat n} (ha : A.det ≠ 0) (v y : Space n) :
    ∃! x : Space n, x ∈ coset A v ∧ y - x ∈ cell A := by
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)
  obtain ⟨u,hu'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (ofLp (y - v))
  let m (i : Fin n) := ⌊u i⌋
  have eq (z : Fin n → ℤ) :
      ofLp (y - (v + point A z)) = A.mulVecLin (u - fun i => (z i : ℝ)) := by
    rw [map_sub, Matrix.mulVecLin_apply, hu', sub_add_eq_sub_sub]
    rfl
  refine ⟨v + point A m, ⟨⟨m,rfl⟩, ?_⟩, ?_⟩
  · exact ⟨_, fun i _ => ⟨sub_nonneg.mpr (Int.floor_le _),
      sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩, (eq m).symm⟩
  · rintro x ⟨⟨z,rfl⟩,q,hq,h⟩
    rw [eq] at h
    have e : q = u - fun i => (z i : ℝ) := Matrix.mulVec_injective_iff_isUnit.mpr hu h
    subst q
    have ez : m = z := by
      funext i
      exact Int.floor_eq_iff.mpr ⟨sub_nonneg.mp (hq i trivial).1,
        sub_lt_iff_lt_add'.mp (hq i trivial).2⟩
    rw [ez]

lemma estimates {A : Mat n} (ha : A.det ≠ 0) {v : Space n} (hp : Packing (coset A v))
    {d R : ℝ} (hd : 0 < d) (hb : cell A ⊆ closedBall 0 d) (hR : d < R) :
    (R-d)^n * V n ≤ (cut (coset A v) R).ncard * |A.det| ∧
    (cut (coset A v) R).ncard * |A.det| ≤ (R+d)^n * V n := by
  let s := (finite_cut hp R).toFinset
  have mem (x) : x ∈ s ↔ x ∈ cut (coset A v) R := Finite.mem_toFinset _
  let f (x : Space n) := (fun z => z - x) ⁻¹' cell A
  obtain ⟨hm,hv,hfin⟩ := cell_props ha
  have eq (x) : volume (f x) = volume (cell A) :=
    (measurePreserving_sub_right volume x).measure_preimage hm.nullMeasurableSet
  have dis : (↑s : Set (Space n)).PairwiseDisjoint f := by
    intro x hx y hy hn
    apply Set.disjoint_left.mpr
    intro z h1 h2
    exact hn ((tile ha v z).unique ⟨((mem x).mp hx).1,h1⟩ ⟨((mem y).mp hy).1,h2⟩)
  have he : volume.real (⋃ x ∈ s, f x) = (cut (coset A v) R).ncard * |A.det| := by
    rw [measureReal_biUnion_finset dis
      (fun x _ => hm.preimage (measurePreserving_sub_right volume x).measurable)
      (fun x _ => by rw [eq]; exact hfin), ncard_eq_toFinset_card _ (finite_cut hp R)]
    have e (x) : volume.real (f x) = |A.det| := by rw [measureReal_def, eq]; exact hv
    simp [e,s]
  have low : closedBall 0 (R-d) ⊆ ⋃ x ∈ s, f x := by
    intro z hz
    obtain ⟨x, ⟨hx,hzx⟩, _⟩ := tile ha v z
    refine mem_iUnion₂.mpr ⟨x,(mem x).mpr ⟨hx,mem_closedBall.mpr ?_⟩,hzx⟩
    have H := mem_closedBall.mp (hb hzx)
    rw [dist_zero_right, ← dist_eq_norm] at H
    linarith [mem_closedBall.mp hz, dist_triangle_left x 0 z, dist_comm x z, dist_comm 0 z]
  have up : (⋃ x ∈ s, f x) ⊆ closedBall 0 (R+d) := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp hz
    have H := mem_closedBall.mp (hb hzx)
    rw [dist_zero_right, ← dist_eq_norm] at H
    apply mem_closedBall.mpr
    linarith [mem_closedBall.mp ((mem x).mp hx).2, dist_triangle z x 0]
  have h1 := measureReal_mono (μ := volume) low
    (measure_ne_top_of_subset up measure_closedBall_lt_top.ne)
  have h2 := measureReal_mono (μ := volume) up measure_closedBall_lt_top.ne
  rw [vol _ (by linarith), he] at h1 h2
  exact ⟨h1,h2⟩

lemma shift (d : ℝ) : Tendsto (fun r : ℝ => (r+d)/r) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := d)).div_atTop tendsto_id)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp [add_div,hr.ne']

lemma limit {A : Mat n} (ha : A.det ≠ 0) {v : Space n} (hp : Packing (coset A v)) :
    Tendsto (ratio (coset A v)) atTop (𝓝 (V n / |A.det|)) := by
  obtain ⟨d,hd,hb⟩ := bound A 1
  have hs (c : ℝ) : Tendsto (fun r : ℝ => ((r+c)/r)^n * V n / |A.det|)
      atTop (𝓝 (V n / |A.det|)) := by
    simpa using (((shift c).pow n).mul_const (V n)).div_const |A.det|
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hs (-d)) (hs d)
  · filter_upwards [eventually_gt_atTop d] with r hr
    have h := (estimates ha hp hd hb hr).1
    have h1 := pow_pos (hd.trans hr) n
    rw [ratio, ← sub_eq_add_neg, div_pow, div_mul_eq_mul_div,
      div_right_comm, div_le_div_iff_of_pos_right h1, div_le_iff₀ (abs_pos.mpr ha)]
    exact h
  · filter_upwards [eventually_gt_atTop d] with r hr
    have h := (estimates ha hp hd hb hr).2
    have h1 := pow_pos (hd.trans hr) n
    rw [ratio, div_pow, div_mul_eq_mul_div, div_right_comm _ _ |A.det|,
      div_le_div_iff_of_pos_right h1, le_div_iff₀ (abs_pos.mpr ha)]
    exact h

/-- Part (a). Each coset has a true limiting density. -/
theorem density {A : Mat n} (ha : A.det ≠ 0) {v : Fin N → Space n}
    (hd : Pairwise fun i j => Disjoint (coset A (v i)) (coset A (v j)))
    (hp : Packing (unionSet A v)) :
    upperDensity (unionSet A v) = N * V n / |A.det| := by
  have hc (i) : Packing (coset A (v i)) :=
    fun _ hx _ hy h => hp (mem_iUnion.mpr ⟨i,hx⟩) (mem_iUnion.mpr ⟨i,hy⟩) h
  have eq (R : ℝ) : ratio (unionSet A v) R = ∑ i, ratio (coset A (v i)) R := by
    have d : Pairwise fun i j =>
        Disjoint (cut (coset A (v i)) R) (cut (coset A (v j)) R) :=
      fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
    have e : cut (unionSet A v) R = ⋃ i, cut (coset A (v i)) R := by
      simp only [cut, unionSet, iUnion_inter]
    simp only [ratio, e, ncard_iUnion_of_finite (fun i => finite_cut (hc i) R) d,
      finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_div]
  have h := tendsto_finsetSum Finset.univ fun i _ => limit ha (hc i)
  rw [upperDensity, funext eq, h.limsup_eq]
  simp [mul_div_assoc]

lemma cube_props (n : ℕ) {S : ℝ} (hS : 0 < S) :
    MeasurableSet (cube n S) ∧ volume.real (cube n S) = S^n ∧
    ∃ d : ℝ, 0 < d ∧ cube n S ⊆ closedBall 0 d := by
  refine ⟨(box_meas _ _).preimage (PiLp.volume_preserving_ofLp _).measurable, ?_, ?_⟩
  · rw [measureReal_def, cube, (PiLp.volume_preserving_ofLp _).measure_preimage
      (box_meas _ _).nullMeasurableSet, box_vol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hS.le]
  · obtain ⟨d,hd,h⟩ := bound (1 : Mat n) S
    refine ⟨d,hd,fun x hx => h ⟨ofLp x,hx,?_⟩⟩
    simp

/-- The extra constant in the averaging radius can be any fixed bound
for the distance from the origin to points of the cube. -/
lemma large_cut {P : Set (Space n)} {η : ℝ} (hη : η < upperDensity P) (d : ℝ) :
    ∃ R : ℝ, 0 < R ∧ η * (R+d)^n < (cut P R).ncard := by
  obtain ⟨b,hb,hb'⟩ := exists_between hη
  have hc : IsCoboundedUnder (· ≤ ·) atTop (ratio P) :=
    (show IsBoundedUnder (· ≥ ·) atTop (ratio P) from by
      refine ⟨0,eventually_map.mpr ?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      change 0 ≤ ratio P r
      unfold ratio
      positivity).isCoboundedUnder_le
  have ht : Tendsto (fun r : ℝ => η * ((r+d)/r)^n) atTop (𝓝 η) := by
    simpa using ((shift d).pow n).const_mul η
  obtain ⟨R,hr,h1,h2⟩ := ((frequently_lt_of_lt_limsup hc hb').and_eventually
    ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds hb)))).exists
  refine ⟨R,h1,?_⟩
  have h := h2.trans hr
  rw [ratio, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right (pow_pos h1 _)] at h
  exact h

def inCube (P : Set (Space n)) (S : ℝ) (u : Space n) : Set (Space n) :=
  {p ∈ P | p - u ∈ cube n S}

lemma finite_cube {P : Set (Space n)} (hp : Packing P) {S : ℝ} (hS : 0 < S) (u : Space n) :
    (inCube P S u).Finite := by
  obtain ⟨_,_,d,_,hd⟩ := cube_props n hS
  apply (finite_cut hp (d + ‖u‖)).subset
  intro p h
  have h1 := mem_closedBall.mp (hd h.2)
  rw [dist_zero_right, ← dist_eq_norm] at h1
  exact ⟨h.1, mem_closedBall.mpr ((dist_triangle p u 0).trans
    (add_le_add h1 (dist_zero_right u).le))⟩

/-- Step 2. Integrate over the negative of the translation parameter:
a fixed p contributes on the cube Q - p of volume S^n. -/
theorem good_cube {P : Set (Space n)} (hp : Packing P) {η : ℝ} (hη : η < upperDensity P)
    {S : ℝ} (hS : 0 < S) :
    ∃ u : Space n, η * S^n / V n < (inCube P S u).ncard := by
  classical
  obtain ⟨hm,hv,d,hd,hb⟩ := cube_props n hS
  obtain ⟨R,hR,hr⟩ := large_cut hη d
  let T := (finite_cut hp R).toFinset
  let B := closedBall (0 : Space n) (R+d)
  let W (p : Space n) := (fun z => z+p) ⁻¹' cube n S
  let f (p : Space n) := (W p).indicator (fun _ => (1:ℝ))
  have sub (p) (hp' : p ∈ T) : W p ⊆ B := by
    intro z hz
    have hz' := mem_closedBall.mp (hb hz)
    have h := mem_closedBall.mp ((Finite.mem_toFinset _).mp hp').2
    rw [dist_zero_right] at hz' h
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    linarith [norm_sub_le (z+p) p, show ‖z+p-p‖ = ‖z‖ by simp]
  have hw (p) : MeasurableSet (W p) := hm.preimage (measurePreserving_add_right volume p).measurable
  have hi (p) (h : p ∈ T) : Integrable (f p) volume :=
    (integrable_indicator_iff (hw p)).mpr
      (integrableOn_const (measure_ne_top_of_subset (sub p h) measure_closedBall_lt_top.ne))
  let C := η * S^n / V n
  by_contra! h
  have hm' : (fun z => ∑ p ∈ T, f p z) ≤ B.indicator (fun _ => C) := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have hsub : (↑(T.filter (fun p => z ∈ W p)) : Set (Space n)) ⊆ inCube P S (-z) := by
        intro p h'
        obtain ⟨ht,hw'⟩ := Finset.mem_filter.mp h'
        exact ⟨((Finite.mem_toFinset _).mp ht).1, by rw [sub_neg_eq_add, add_comm]; exact hw'⟩
      have hn := ncard_le_ncard hsub (finite_cube hp hS _)
      rw [ncard_coe_finset] at hn
      simp only [f, indicator, Finset.sum_boole]
      exact (Nat.cast_le.mpr hn).trans (h (-z))
    · rw [indicator_of_notMem hz]
      exact le_of_eq (Finset.sum_eq_zero fun p ht =>
        indicator_of_notMem (fun hz' => hz (sub p ht hz')) _)
  have hc : Integrable (B.indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have H := integral_mono (integrable_finsetSum T hi) hc hm'
  have I (p) : (∫ z, f p z) = S^n := by
    rw [show f p = _ from rfl, integral_indicator_const _ (hw p), smul_eq_mul, mul_one,
      measureReal_def, measure_preimage_add_right]
    exact hv
  rw [integral_finsetSum T hi, integral_indicator_const _ measurableSet_closedBall,
    vol _ (by positivity), smul_eq_mul] at H
  simp only [I, Finset.sum_const, nsmul_eq_mul] at H
  have hvp : 0 < V n := V_pos
  have e : (R+d)^n * V n * C = η * (R+d)^n * S^n := by
    unfold C
    field_simp
  rw [e] at H
  rw [ncard_eq_toFinset_card _ (finite_cut hp R)] at hr
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hr (pow_pos hS n))) H

lemma coord (L : ℝ) (m : Fin n → ℤ) (i : Fin n) :
    point (L • (1 : Mat n)) m i = L * (m i : ℝ) := by
  simp [point, Matrix.smul_mulVec]

/-- Points in different copies are separated by a border in some coordinate. -/
lemma border {S : ℝ} (hS : 0 < S) {u x y : Space n}
    (hx : x - u ∈ cube n S) (hy : y - u ∈ cube n S) {m z : Fin n → ℤ} (hne : m ≠ z) :
    2 < dist (x + point ((S+2) • (1 : Mat n)) m) (y + point ((S+2) • (1 : Mat n)) z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hx' : x i - u i ∈ Ico 0 S := hx i trivial
  have hy' : y i - u i ∈ Ico 0 S := hy i trivial
  rw [dist_eq_norm]
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ i)
  simp only [PiLp.sub_apply, PiLp.add_apply, coord, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hi with h | h
  · have hm : (m i : ℝ) + 1 ≤ z i := by exact_mod_cast Int.add_one_le_of_lt h
    apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith [hx'.2,hy'.1,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ S + 2)]
  · have hm : (z i : ℝ) + 1 ≤ m i := by exact_mod_cast Int.add_one_le_of_lt h
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith [hy'.2,hx'.1,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ S + 2)]

def Success (n : ℕ) (η : ℝ) : Prop :=
  ∃ (L : ℝ) (N : ℕ) (v : Fin N → Space n), 0 < L ∧ 0 < N ∧
    (Pairwise fun i j => Disjoint (coset (L • (1 : Mat n)) (v i))
      (coset (L • (1 : Mat n)) (v j))) ∧
    Packing (unionSet (L • (1 : Mat n)) v) ∧ η < N * V n / L^n ∧
    upperDensity (unionSet (L • (1 : Mat n)) v) = N * V n / L^n

lemma repeat_cube {S : ℝ} (hS : 0 < S) {u : Space n} {v : Fin N → Space n}
    (hN : 0 < N) (hv : ∀ i, v i - u ∈ cube n S)
    (sep : ∀ i j, i ≠ j → 2 ≤ dist (v i) (v j))
    {η : ℝ} (hη : η < N * V n / (S+2)^n) : Success n η := by
  let A := (S+2) • (1 : Mat n)
  have he : A.det = (S+2)^n := by simp [A]
  have hA : 0 < A.det := by rw [he]; positivity
  have dis : Pairwise fun i j => Disjoint (coset A (v i)) (coset A (v j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨m,rfl⟩ ⟨z,hz⟩
    change v j + point A z = v i + point A m at hz
    by_cases h : z = m
    · subst z
      have := sep i j hij
      rw [add_right_cancel hz,dist_self] at this
      norm_num at this
    · have h' : 2 < dist (v j + point A z) (v i + point A m) :=
        border hS (hv j) (hv i) h
      rw [hz,dist_self] at h'
      norm_num at h'
  have pack : Packing (unionSet A v) := by
    intro x hx y hy hxy
    obtain ⟨i,m,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j,z,rfl⟩ := mem_iUnion.mp hy
    by_cases h : m = z
    · subst z
      rw [dist_add_right]
      exact sep i j (fun e => hxy (by rw [e]))
    · exact (border hS (hv i) (hv j) h).le
  refine ⟨S+2,N,v,by positivity,hN,dis,pack,hη,?_⟩
  have e := density hA.ne' dis pack
  rw [abs_of_pos hA, he] at e
  exact e

/-- Part (b), with an axis-aligned lattice and explicit density. -/
theorem approx {P : Set (Space n)} (hp : Packing P) {η : ℝ} (hη : η < upperDensity P) :
    Success n η := by
  have hv : 0 < V n := V_pos
  by_cases hn : η < 0
  · refine repeat_cube (n := n) (S := 1) (u := 0) (N := 1) (v := fun _ => 0)
      one_pos one_pos ?_ ?_ (hn.trans (by positivity))
    · intro i j _
      simp
    · exact fun i j hij => (hij (Subsingleton.elim _ _)).elim
  obtain ⟨b,hb,hb'⟩ := exists_between hη
  have pb := lt_of_le_of_lt (not_lt.mp hn) hb
  have ht : Tendsto (fun r : ℝ => η * ((r+2)/r)^n) atTop (𝓝 η) := by
    simpa using ((shift 2).pow n).const_mul η
  obtain ⟨S,hS,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds hb))).exists
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hS _)] at he
  obtain ⟨u,hu⟩ := good_cube hp hb' hS
  rw [div_lt_iff₀ hv] at hu
  let s := (finite_cube hp hS u).toFinset
  rw [ncard_eq_toFinset_card _ (finite_cube hp hS u)] at hu
  have hs : 0 < s.card := by
    by_contra! h
    have e : s.card = 0 := by omega
    change b * S^n < (s.card : ℝ) * V n at hu
    rw [e,Nat.cast_zero,zero_mul] at hu
    exact (not_lt_of_ge (by positivity)) hu
  let v (i : Fin s.card) : Space n := s.equivFin.symm i
  have hm (i) : v i ∈ inCube P S u :=
    (Finite.mem_toFinset _).mp (s.equivFin.symm i).property
  refine repeat_cube (u := u) (v := v) hS hs (fun i => (hm i).2) ?_ ?_
  · intro i j hij
    exact hp (hm i).1 (hm j).1 fun h => hij (s.equivFin.symm.injective (Subtype.ext h))
  · exact (lt_div_iff₀ (by positivity)).mpr (he.trans hu)

theorem certificate (n : ℕ) :
    (∀ (N : ℕ) (A : Mat n) (v : Fin N → Space n), A.det ≠ 0 →
      (Pairwise fun i j => Disjoint (coset A (v i)) (coset A (v j))) →
      Packing (unionSet A v) → upperDensity (unionSet A v) = N * V n / |A.det|) ∧
    (∀ (P : Set (Space n)), Packing P → ∀ η : ℝ, η < upperDensity P →
      ∀ S : ℝ, 0 < S → ∃ u : Space n, η * S^n / V n < (inCube P S u).ncard) ∧
    (∀ (P : Set (Space n)), Packing P → ∀ η : ℝ, η < upperDensity P → Success n η) :=
  ⟨fun _ _ _ a d h => density a d h,
    fun _ h _ a _ s => good_cube h a s, fun _ h _ a => approx h a⟩

end Arche.Lessons.Astra.GeoEight1.Periodic
