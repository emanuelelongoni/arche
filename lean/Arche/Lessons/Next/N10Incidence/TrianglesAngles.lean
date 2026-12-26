import Arche.Lessons.Next.N10Incidence.TrianglesBoundary
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Steps 2 and 3 of `geo.incidence.triangles.proof`: the angles of all triangles of a division,
added by points and added by triangles. An angle is twice the area that its sector cuts out of the
unit disc, so a full turn is `2π`. -/

namespace Arche.Lessons.Next.N10Incidence.TrianglesAngles

open Set Filter Topology MeasureTheory SharedA TrianglesBoundary

open scoped Pointwise

/-- The size of an angle, given as the set of the directions in it. -/
noncomputable def ang (C : Set ℂ) : ℝ := 2 * volume.real (C ∩ Metric.ball 0 1)

/-- The directions in which `X` can be entered from `p`. -/
def dir (X : Set ℂ) (p : ℂ) : Set ℂ := {v | ∃ ε : ℝ, 0 < ε ∧ p + ε • v ∈ X}

lemma fin (C : Set ℂ) : volume (C ∩ Metric.ball 0 1) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne

lemma line_null {u : ℂ} (hu : u ≠ 0) : volume {y | cr u y = 0} = 0 := by
  let f : ℂ →ₗ[ℝ] ℝ := u.re • Complex.imLm - u.im • Complex.reLm
  have h : {y | cr u y = 0} = (LinearMap.ker f : Set ℂ) := by
    ext y; simp [f, cr]
  rw [h]
  refine Measure.addHaar_submodule _ _ fun ht => ?_
  have : Complex.I * u ∈ LinearMap.ker f := by rw [ht]; trivial
  have h2 := cr_I_pos hu
  simp [f] at this
  simp [cr] at h2
  linarith

lemma cr_cont (u : ℂ) : Continuous (cr u) := by unfold cr; fun_prop
lemma cr_cont' (u : ℂ) : Continuous fun y => cr y u := by unfold cr; fun_prop

lemma ang_union {A B : Set ℂ} (hB : IsClosed B) {u : ℂ} (hu : u ≠ 0)
    (h : A ∩ B ⊆ {y | cr u y = 0}) : ang (A ∪ B) = ang A + ang B := by
  have h1 : AEDisjoint volume (A ∩ Metric.ball 0 1) (B ∩ Metric.ball 0 1) :=
    measure_mono_null (fun y hy => h ⟨hy.1.1, hy.2.1⟩) (line_null hu)
  unfold ang
  rw [union_inter_distrib_right, measureReal_union₀
    (hB.measurableSet.inter measurableSet_ball).nullMeasurableSet h1 (fin _) (fin _)]
  ring

lemma ang_univ : ang univ = 2 * Real.pi := by
  simp [ang, Measure.real, Complex.volume_ball]

lemma ang_neg (A : Set ℂ) : ang (-A) = ang A := by
  unfold ang Measure.real
  have : -A ∩ Metric.ball (0 : ℂ) 1 = -(A ∩ Metric.ball 0 1) := by
    ext y; simp
  rw [this, Measure.measure_neg]

/-- A half-plane is a straight angle. -/
lemma ang_half {u : ℂ} (hu : u ≠ 0) : ang {y | 0 ≤ cr u y} = Real.pi := by
  have hn : ∀ y, cr u (-y) = -cr u y := by intro y; coords; ring
  have h1 : {y | 0 ≤ cr u y} ∪ -{y | 0 ≤ cr u y} = univ := by
    ext y
    simp only [mem_union, mem_ofPred_eq, Set.mem_neg, hn, mem_univ, iff_true]
    rcases le_total 0 (cr u y) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hc : IsClosed {y | 0 ≤ cr u y} := isClosed_le continuous_const (cr_cont u)
  have h2 := ang_union (A := {y | 0 ≤ cr u y}) (B := -{y | 0 ≤ cr u y}) hc.neg hu (by
    rintro y ⟨h1, h2⟩
    simp only [mem_ofPred_eq, Set.mem_neg, hn] at *
    linarith)
  rw [h1, ang_univ, ang_neg] at h2
  linarith

lemma dir_comb {S : Finset ℂ} {p a b : ℂ} (hp : p ∈ S) (ha : a ∈ S) (hb : b ∈ S) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) : s • (a - p) + t • (b - p) ∈ dir (hull S) p := by
  have h0 : 0 < 1 + s + t := by positivity
  refine ⟨1 / (1 + s + t), by positivity, ?_⟩
  have : p + (1 / (1 + s + t)) • (s • (a - p) + t • (b - p)) =
      (1 / (1 + s + t)) • p + (s / (1 + s + t)) • a + (t / (1 + s + t)) • b := by
    apply Complex.ext <;> coords <;> field_simp <;> ring
  rw [this]
  exact comb3 (convex_convexHull _ _) (mem_hull hp) (mem_hull ha) (mem_hull hb) (by positivity)
    (by positivity) (by positivity) (by field_simp)

/-- The angle of the hull at a boundary point `p`, between the directions to `u` and `v`. If these
are opposite, it is a half-plane. -/
lemma dir_eq {S : Finset ℂ} {p u v w : ℂ} (hp : p ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hvp : v ≠ p) (h1 : ∀ x ∈ S, 0 ≤ ori p u x) (h2 : ∀ x ∈ S, 0 ≤ ori v p x)
    (h3 : 0 < ori p u w) :
    dir (hull S) p = {y | 0 ≤ cr (u - p) y} ∩ {y | 0 ≤ cr y (v - p)} := by
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨ε, hε, hy⟩
    have a1 := hull_left h1 _ hy
    have a2 := hull_left h2 _ hy
    have e1 : ori p u (p + ε • y) = ε * cr (u - p) y := by coords; ring
    have e2 : ori v p (p + ε • y) = ε * cr y (v - p) := by coords; ring
    rw [e1] at a1; rw [e2] at a2
    exact ⟨nonneg_of_mul_nonneg_right a1 hε, nonneg_of_mul_nonneg_right a2 hε⟩
  · rintro ⟨a1, a2⟩
    have hd : 0 ≤ cr (u - p) (v - p) := h1 v hv
    have h3' : 0 < cr (u - p) (w - p) := h3
    have cramer : ∀ x : ℂ, cr (u - p) (x - p) ≠ 0 →
        y = (cr y (x - p) / cr (u - p) (x - p)) • (u - p) +
          (cr (u - p) y / cr (u - p) (x - p)) • (x - p) := by
      intro x hx
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul] <;> field_simp <;> (coords; ring)
    rcases hd.eq_or_lt with h0 | h0
    · have hup : u - p ≠ 0 := by
        intro h; rw [h] at h3'; simp [cr] at h3'
      obtain ⟨t, ht⟩ := exists_smul hup h0.symm
      have ht0 : t < 0 := by
        have a := h2 w hw
        have e : ori v p w = -t * cr (u - p) (w - p) := by
          have : ori v p w = cr (w - p) (v - p) := by coords; ring
          rw [this, ht]; coords; ring
        rw [e] at a
        refine lt_of_le_of_ne (by by_contra hc; nlinarith [not_le.1 hc]) ?_
        rintro rfl
        rw [zero_smul] at ht
        exact hvp (sub_eq_zero.1 ht)
      rw [cramer w h3'.ne']
      rcases le_total 0 (cr y (w - p) / cr (u - p) (w - p)) with h | h
      · exact dir_comb hp hu hw h (by positivity)
      · have : (cr y (w - p) / cr (u - p) (w - p)) • (u - p) =
            ((cr y (w - p) / cr (u - p) (w - p)) / t) • (v - p) := by
          rw [ht, smul_smul, div_mul_cancel₀ _ ht0.ne]
        rw [this]
        exact dir_comb hp hv hw (div_nonneg_of_nonpos h ht0.le) (by positivity)
    · rw [cramer v h0.ne']
      exact dir_comb hp hu hv (by positivity) (by positivity)

/-- The angle of a triangle at a corner. -/
lemma dir_tri {a b c : ℂ} (h : 0 < ori a b c) :
    dir (hull {a, b, c}) a = {y | 0 ≤ cr (b - a) y} ∩ {y | 0 ≤ cr y (c - a)} := by
  have e := ori_cyc' a b c
  refine dir_eq (w := c) (by simp) (by simp) (by simp) (by simp) (ne_of_ori h).2.2 ?_ ?_ h <;>
    (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
     rcases hx with rfl | rfl | rfl <;> simp [h.le, e])

lemma sector_closed (u v : ℂ) : IsClosed ({y | 0 ≤ cr u y} ∩ {y | 0 ≤ cr y v}) :=
  (isClosed_le continuous_const (cr_cont u)).inter (isClosed_le continuous_const (cr_cont' v))

/-- The angles of a triangle add up to a straight angle: at `a` the parallel to `bc`,
after a half-turn of one angle, shows the three side by side. -/
lemma tri_sum {T : Finset ℂ} (hT : IsTri T) : ∑ p ∈ T, ang (dir (hull T) p) = Real.pi := by
  obtain ⟨a, b, c, rfl, h⟩ := hT.orient
  obtain ⟨n1, n2, n3⟩ := ne_of_ori h
  rw [Finset.sum_insert (by simp [n1, n3.symm]), Finset.sum_insert (by simp [n2]),
    Finset.sum_singleton]
  have ha := dir_tri h
  have hb := dir_tri (a := b) (b := c) (c := a) (by rwa [ori_cyc])
  have hc := dir_tri (a := c) (b := a) (c := b) (by rwa [ori_cyc'])
  rw [← rot] at hb
  rw [rot c a b] at hc
  have e1 : ang (dir (hull {a, b, c}) b ) =
      ang ({y | 0 ≤ cr y (b - a)} ∩ {y | 0 ≤ cr (b - c) y}) := by
    rw [← ang_neg, hb]
    congr 1
    ext y
    have x1 : cr (c - b) (-y) = cr (b - c) y := by coords; ring
    have x2 : cr (-y) (a - b) = cr y (b - a) := by coords; ring
    simp only [mem_inter_iff, Set.mem_neg, mem_ofPred_eq, x1, x2]; tauto
  rw [e1, ha, hc]
  have hca : a - c ≠ 0 := sub_ne_zero.2 n3.symm
  have hbc : b - c ≠ 0 := sub_ne_zero.2 n2
  have hab : b - a ≠ 0 := sub_ne_zero.2 n1.symm
  rw [← ang_half hca]
  have c1 : IsClosed ({y | 0 ≤ cr y (b - a)} ∩ {y | 0 ≤ cr (b - c) y}) :=
    (isClosed_le continuous_const (cr_cont' _)).inter (isClosed_le continuous_const (cr_cont _))
  rw [← ang_union (sector_closed _ _) hbc, ← ang_union (c1.union (sector_closed _ _)) hab]
  · congr 1
    ext y
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    have x1 : cr (a - c) y = cr y (c - a) := by coords; ring
    have x2 : cr y (b - a) = -cr (b - a) y := by coords; ring
    have x3 : cr y (b - c) = -cr (b - c) y := by coords; ring
    have x4 : cr (b - c) y = cr (b - a) y + cr (a - c) y := by coords; ring
    rw [x2, x3, ← x1]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    · intro h0
      rcases le_total 0 (cr (b - a) y) with h1 | h1
      · exact Or.inl ⟨h1, h0⟩
      · rcases le_total 0 (cr (b - c) y) with h2 | h2
        · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
        · exact Or.inr (Or.inr ⟨h0, by linarith⟩)
  · rintro y ⟨⟨h1, h2⟩, h3⟩
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq] at *
    have x1 : cr (a - c) y = cr y (c - a) := by coords; ring
    have x2 : cr y (b - a) = -cr (b - a) y := by coords; ring
    have x3 : cr y (b - c) = -cr (b - c) y := by coords; ring
    have x4 : cr (b - c) y = cr (b - a) y + cr (a - c) y := by coords; ring
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  · rintro y ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [mem_ofPred_eq] at *
    have x3 : cr y (b - c) = -cr (b - c) y := by coords; ring
    linarith

section division

variable {S : Finset ℂ} {D : Finset (Finset ℂ)}

/-- Two triangles of a division with the corner `p` have side by side angles there. -/
lemma dir_disj (hD : IsDivision S D) {p : ℂ} {T T' : Finset ℂ} (hT : T ∈ D) (hT' : T' ∈ D)
    (hne : T ≠ T') (hp : p ∈ T) (hp' : p ∈ T') :
    volume (dir (hull T) p ∩ dir (hull T') p) = 0 := by
  obtain ⟨b, c, rfl, h⟩ := (hD.corners T hT).2.orient_at hp
  obtain ⟨b', c', rfl, h'⟩ := (hD.corners T' hT').2.orient_at hp'
  obtain ⟨n1, -, n3⟩ := ne_of_ori h
  obtain ⟨n1', -, n3'⟩ := ne_of_ori h'
  rw [dir_tri h, dir_tri h']
  have hsub : ({y | 0 ≤ cr (b - p) y} ∩ {y | 0 ≤ cr y (c - p)}) ∩
      ({y | 0 ≤ cr (b' - p) y} ∩ {y | 0 ≤ cr y (c' - p)}) ⊆
      ({y | cr (b - p) y = 0} ∪ {y | cr (c - p) y = 0}) ∪
      ({y | cr (b' - p) y = 0} ∪ {y | cr (c' - p) y = 0}) := by
    rintro y ⟨⟨h1, h2⟩, h3, h4⟩
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or] at *
    have inside : ∀ {b c : ℂ}, 0 < ori p b c → 0 ≤ cr (b - p) y → 0 ≤ cr y (c - p) →
        cr (b - p) y ≠ 0 → cr (c - p) y ≠ 0 →
        ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • y ∈ interior (hull {p, b, c}) := by
      intro b c h h1 h2 h3 h4
      have e : cr y (c - p) = cr (p - c) y := by coords; ring
      have e' : cr (c - p) y = - cr (p - c) y := by coords; ring
      have a1 := pos_step (a := p) (b := b) (z := p) (v := y)
        (Or.inr ⟨by simp, lt_of_le_of_ne h1 h3.symm⟩)
      have a2 := pos_step (a := b) (b := c) (z := p) (v := y) (Or.inl (by rwa [ori_cyc]))
      have a3 := pos_step (a := c) (b := p) (z := p) (v := y)
        (Or.inr ⟨by simp, lt_of_le_of_ne (e ▸ h2) fun h0 => h4 (by rw [e', ← h0, neg_zero])⟩)
      filter_upwards [a1, a2, a3] with t b1 b2 b3
      simp only [hull, coe3]
      exact mem_int b1 b2 b3
    obtain ⟨t, ht, ht'⟩ :=
      ((inside h h1 h2 hc.1.1 hc.1.2).and (inside h' h3 h4 hc.2.1 hc.2.2)).exists
    exact Set.disjoint_left.1 (hD.disj _ hT _ hT' hne) ht ht'
  refine measure_mono_null hsub ?_
  simp only [measure_union_null_iff]
  exact ⟨⟨line_null (sub_ne_zero.2 n1.symm), line_null (sub_ne_zero.2 n3)⟩,
    line_null (sub_ne_zero.2 n1'.symm), line_null (sub_ne_zero.2 n3')⟩

open scoped Classical in
/-- Step 2: the angles at `p` fill the angle of the hull at `p`. -/
lemma point_sum (hD : IsDivision S D) {p : ℂ} (hp : p ∈ S) :
    ∑ T ∈ D.filter (p ∈ ·), ang (dir (hull T) p) = ang (dir (hull S) p) := by
  have hfill : dir (hull S) p = ⋃ T ∈ D.filter (p ∈ ·), dir (hull T) p := by
    apply Subset.antisymm
    · rintro y ⟨ε, hε, hy⟩
      obtain ⟨T, hT, hpT, t, ht, hmem⟩ := hD.enter (mem_hull hp) hε hy
      simp only [mem_iUnion, exists_prop, Finset.mem_filter]
      exact ⟨T, ⟨hT, hD.empty T hT p hp hpT⟩, t, ht, hmem⟩
    · refine iUnion₂_subset fun T hT => ?_
      rintro y ⟨ε, hε, hy⟩
      exact ⟨ε, hε, hD.sub (Finset.mem_filter.1 hT).1 hy⟩
  rw [hfill]
  unfold ang
  rw [← Finset.mul_sum, iUnion₂_inter, measureReal_biUnion_finset₀]
  · intro T hT T' hT' hne
    have h1 := Finset.mem_filter.1 hT
    have h2 := Finset.mem_filter.1 hT'
    refine measure_mono_null ?_ (dir_disj hD h1.1 h2.1 hne h1.2 h2.2)
    rintro y ⟨hy, hy'⟩
    exact ⟨hy.1, hy'.1⟩
  · intro T hT
    have h1 := Finset.mem_filter.1 hT
    obtain ⟨b, c, rfl, h⟩ := (hD.corners T h1.1).2.orient_at h1.2
    rw [dir_tri h]
    exact ((sector_closed _ _).measurableSet.inter measurableSet_ball).nullMeasurableSet

/-- At an inner point of the hull there is a full turn. -/
lemma ang_inner {p : ℂ} (hp : p ∈ interior (hull S)) : ang (dir (hull S) p) = 2 * Real.pi := by
  rw [← ang_univ]
  congr 1
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨t, ht, h0⟩ := ((int_step hp y).and self_mem_nhdsWithin).exists
  exact ⟨t, h0, ht⟩

/-- The outer angle at `p`, turned by a right angle: the directions `y` for which `p` is the last
point of `S` to the right of the lines parallel to `y`. -/
def outer (S : Finset ℂ) (p : ℂ) : Set ℂ := {y | ∀ x ∈ S, 0 ≤ cr (x - p) y}

lemma outer_closed (p : ℂ) : IsClosed (outer S p) := by
  have : outer S p = ⋂ x ∈ S, {y | 0 ≤ cr (x - p) y} := by ext y; simp [outer]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le continuous_const (cr_cont _)

/-- At a boundary point the angle and the outer angle give a straight angle. For a point that is
not a corner of the hull the outer angle is zero. -/
lemma ang_bdry (hS : ¬ Collinear ℝ (S : Set ℂ)) {p : ℂ} (hp : p ∈ S)
    (hb : p ∉ interior (hull S)) : ang (dir (hull S) p) + ang (outer S p) = Real.pi := by
  obtain ⟨w, hw, h⟩ := support hS hb
  obtain ⟨u, hu, hup, h1⟩ := turn_ray hS hw one_ne_zero (p := p)
    (by intro x hx; rw [one_mul]; exact h x (mem_hull hx))
  obtain ⟨v, hv, hvp, h2⟩ := turn_ray hS (neg_ne_zero.2 hw) (p := p) (σ := -1) (by norm_num)
    (by intro x hx
        have : -1 * cr (-w) (x - p) = cr w (x - p) := by coords; ring
        rw [this]; exact h x (mem_hull hx))
  simp only [one_mul] at h1
  have h2' : ∀ x ∈ S, 0 ≤ ori v p x := by
    intro x hx
    have : ori v p x = -1 * cr (v - p) (x - p) := by coords; ring
    rw [this]; exact h2 x hx
  obtain ⟨z, hz, hz0⟩ := exists_off hS hup.symm
  have hz1 : 0 < ori p u z := lt_of_le_of_ne (h1 z hz) hz0.symm
  have hK := dir_eq hp hu hv hz hvp h1 h2' hz1
  have hup' := sub_ne_zero.2 hup
  have sw : ∀ a b : ℂ, cr a b = -cr b a := by intro a b; coords; ring
  rw [← ang_half hup', ← ang_union (outer_closed p) (sub_ne_zero.2 hvp)]
  · congr 1
    ext y
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · rw [hK] at h; exact h.1
      · exact h u hu
    · intro hy
      by_cases hy2 : 0 ≤ cr y (v - p)
      · left; rw [hK]; exact ⟨hy, hy2⟩
      right
      intro x hx
      have hvy : 0 < cr (v - p) y := by rw [sw]; linarith [not_le.1 hy2]
      have a1 : 0 ≤ cr (u - p) (x - p) := h1 x hx
      have a2 : 0 ≤ cr (x - p) (v - p) := by
        have := h2 x hx; rw [sw] at this; linarith
      have key : cr (u - p) (v - p) * cr (x - p) y =
          cr (x - p) (v - p) * cr (u - p) y + cr (u - p) (x - p) * cr (v - p) y := by
        coords; ring
      rcases (h1 v hv : 0 ≤ cr (u - p) (v - p)).eq_or_lt with h0 | h0
      · -- then `v` lies opposite to `u`, and `y` cannot be to the left of both
        exfalso
        obtain ⟨t, ht⟩ := exists_smul hup' h0.symm
        have ht0 : t ≤ 0 := by
          have a := h2' z hz
          have e : ori v p z = -t * ori p u z := by
            have : ori v p z = cr (z - p) (v - p) := by coords; ring
            rw [this, ht]; coords; ring
          rw [e] at a
          by_contra hc; nlinarith [not_le.1 hc]
        have : cr (v - p) y = t * cr (u - p) y := by rw [ht]; coords; ring
        rw [this] at hvy
        nlinarith
      · by_contra hc
        nlinarith [mul_neg_of_pos_of_neg h0 (not_le.1 hc), mul_nonneg a2 hy,
          mul_nonneg a1 hvy.le]
  · rintro y ⟨hy, hy'⟩
    rw [hK] at hy
    have a := hy' v hv
    have b : 0 ≤ cr y (v - p) := hy.2
    rw [sw] at b
    change cr (v - p) y = 0
    linarith

lemma outer_inner {p : ℂ} (hp : p ∈ interior (hull S)) : ang (outer S p) = 0 := by
  have h : outer S p ⊆ {0} := by
    intro y hy
    by_contra h0
    have h1 : p ∈ interior {x | 0 ≤ cr (x - p) y} := by
      refine interior_mono (convexHull_min hy ?_) hp
      intro a ha b hb s t hs ht hst
      simp only [mem_ofPred_eq] at *
      obtain rfl : s = 1 - t := by linarith
      have : cr ((1 - t) • a + t • b - p) y = (1 - t) * cr (a - p) y + t * cr (b - p) y := by
        coords; ring
      rw [this]; positivity
    obtain ⟨t, ht, h2⟩ := ((int_step h1 (Complex.I * y)).and self_mem_nhdsWithin).exists
    have ht0 : (0 : ℝ) < t := h2
    have h3 : 0 ≤ cr (p + t • (Complex.I * y) - p) y := ht
    have h4 : cr (p + t • (Complex.I * y) - p) y = -(t * cr y (Complex.I * y)) := by
      simp [cr]; ring
    rw [h4] at h3
    nlinarith [mul_pos ht0 (cr_I_pos h0)]
  have : volume (outer S p ∩ Metric.ball 0 1) = 0 :=
    measure_mono_null (inter_subset_left.trans h) (by simp)
  simp [ang, Measure.real, this]

/-- The outer angles add up to a full turn: each direction belongs to one point of `S`. -/
lemma outer_sum (hne : S.Nonempty) : ∑ p ∈ S, ang (outer S p) = 2 * Real.pi := by
  have hfill : ⋃ p ∈ S, outer S p = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨p, hp, hm⟩ := S.exists_min_image (fun x => cr x y) hne
    simp only [mem_iUnion, exists_prop]
    refine ⟨p, hp, fun x hx => ?_⟩
    have := hm x hx
    have e : cr (x - p) y = cr x y - cr p y := by coords; ring
    rw [e]; linarith
  rw [← ang_univ, ← hfill]
  unfold ang
  rw [← Finset.mul_sum, iUnion₂_inter, measureReal_biUnion_finset₀]
  · intro p hp q hq hne
    refine measure_mono_null ?_ (line_null (sub_ne_zero.2 hne))
    rintro y ⟨hy, hy'⟩
    have a := hy.1 q hq
    have b := hy'.1 p hp
    have e : cr (q - p) y = - cr (p - q) y := by coords; ring
    change cr (p - q) y = 0
    linarith
  · exact fun p _ => ((outer_closed p).measurableSet.inter measurableSet_ball).nullMeasurableSet

open scoped Classical in
/-- Part (b): the angles counted by triangles and by points. -/
theorem card_triangles (hS : ¬ Collinear ℝ (S : Set ℂ)) (hD : IsDivision S D) :
    (D.card : ℤ) = 2 * S.card - (S.filter (· ∈ frontier (hull S))).card - 2 := by
  have hfr : ∀ p ∈ S, (p ∈ frontier (hull S) ↔ p ∉ interior (hull S)) := by
    intro p hp
    rw [(hull_closed S).frontier_eq]
    exact ⟨fun h => h.2, fun h => ⟨mem_hull hp, h⟩⟩
  -- by triangles
  have h1 : ∑ T ∈ D, ∑ p ∈ T, ang (dir (hull T) p) = D.card * Real.pi := by
    rw [Finset.sum_congr rfl fun T hT => tri_sum (hD.corners T hT).2]; simp
  -- by points
  have h2 : ∑ T ∈ D, ∑ p ∈ T, ang (dir (hull T) p) =
      ∑ p ∈ S, ∑ T ∈ D.filter (p ∈ ·), ang (dir (hull T) p) := by
    refine Finset.sum_comm' fun T p => ?_
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hT, hp⟩; exact ⟨⟨hT, hp⟩, (hD.corners T hT).1 hp⟩
    · rintro ⟨h, -⟩; exact h
  have h3 : ∀ p ∈ S, ∑ T ∈ D.filter (p ∈ ·), ang (dir (hull T) p) =
      2 * Real.pi - (if p ∈ frontier (hull S) then Real.pi else 0) - ang (outer S p) := by
    intro p hp
    rw [point_sum hD hp]
    split_ifs with h
    · have := ang_bdry hS hp ((hfr p hp).1 h); linarith
    · have hi : p ∈ interior (hull S) := by by_contra hc; exact h ((hfr p hp).2 hc)
      rw [ang_inner hi, outer_inner hi]; ring
  have hne : S.Nonempty := by obtain ⟨a, ha, -⟩ := exists_tri hS; exact ⟨a, ha⟩
  rw [h1, Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    outer_sum hne, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at h2
  have h4 : (D.card : ℝ) = 2 * S.card - (S.filter (· ∈ frontier (hull S))).card - 2 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [h2]; ring
  exact_mod_cast h4

end division

end Arche.Lessons.Next.N10Incidence.TrianglesAngles
