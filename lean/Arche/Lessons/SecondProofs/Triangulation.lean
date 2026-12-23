import Arche.Lessons.SecondProofs.Polygon
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Every simple polygon with `n` corners is cut into `n - 2` triangles by `n - 3` diagonals. -/

namespace Arche.Lessons.SecondProofs.Triangulation
open Set Topology Filter Bornology PolygonBasics Polygon

variable {n : ℕ}

/-- A diagonal: a segment between two different corners whose other points all lie inside. -/
def IsDiagonal (v : ZMod n → Pt) (p q : Pt) : Prop :=
  p ≠ q ∧ p ∈ range v ∧ q ∈ range v ∧ openSegment ℝ p q ⊆ inside v

/-! ### What is used about the inside and the outside -/

lemma inside_mem_comps {v : ZMod n → Pt} (h : IsSimple v) : inside v ∈ comps v := by
  have := (polygon h).1
  change comps v = _ at this
  rw [this]; exact Or.inl rfl

lemma outside_mem_comps {v : ZMod n → Pt} (h : IsSimple v) : outside v ∈ comps v := by
  have := (polygon h).1
  change comps v = _ at this
  rw [this]; exact Or.inr rfl

lemma comps_open {v : ZMod n → Pt} (h : IsSimple v) {C} (hC : C ∈ comps v) : IsOpen C := by
  obtain ⟨x, -, rfl⟩ := hC; exact comp_open (closed_poly h) x

lemma comps_conn {v : ZMod n → Pt} {C} (hC : C ∈ comps v) : IsPreconnected C := by
  obtain ⟨x, -, rfl⟩ := hC; exact isPreconnected_connectedComponentIn

lemma mem_trichotomy (v : ZMod n → Pt) (x : Pt) : x ∈ poly v ∨ x ∈ inside v ∨ x ∈ outside v := by
  by_cases h : x ∈ poly v
  · exact Or.inl h
  · by_cases hb : IsBounded (connectedComponentIn (poly v)ᶜ x)
    · exact Or.inr (Or.inl ⟨h, hb⟩)
    · exact Or.inr (Or.inr ⟨h, hb⟩)

lemma sub_inside {v : ZMod n → Pt} {S : Set Pt} (hS : IsPreconnected S) (hd : S ⊆ (poly v)ᶜ)
    (hm : (S ∩ inside v).Nonempty) : S ⊆ inside v := by
  obtain ⟨z, hz, hz'⟩ := hm
  intro y hy
  have := connectedComponentIn_eq (hS.subset_connectedComponentIn hz hd hy)
  exact ⟨hd hy, this ▸ hz'.2⟩

lemma sub_outside {v : ZMod n → Pt} {S : Set Pt} (hS : IsPreconnected S) (hd : S ⊆ (poly v)ᶜ)
    (hm : (S ∩ outside v).Nonempty) : S ⊆ outside v := by
  obtain ⟨z, hz, hz'⟩ := hm
  intro y hy
  have := connectedComponentIn_eq (hS.subset_connectedComponentIn hz hd hy)
  exact ⟨hd hy, this ▸ hz'.2⟩

lemma unbounded_outside {v : ZMod n → Pt} {S : Set Pt} (hS : IsPreconnected S)
    (hd : S ⊆ (poly v)ᶜ) (hu : ¬ IsBounded S) : S ⊆ outside v := fun _ hy =>
  ⟨hd hy, fun hb => hu (hb.subset (hS.subset_connectedComponentIn hy hd))⟩

/-! ### Step 1. A corner that points outwards -/

/-- There is a corner `b = v j` with neighbours `a = v (j + 1)` and `c = v (j - 1)`, not on a line,
such that the points of the triangle `abc` close to `b` lie inside. -/
theorem outward_corner {v : ZMod n → Pt} (h : IsSimple v) :
    ∃ j, det (v (j + 1) - v j) (v (j - 1) - v j) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (v j), 0 < cs (v j) (v (j + 1)) (v (j - 1)) z →
        0 < cr (v j) (v (j + 1)) (v (j - 1)) z → z ∈ inside v := by
  have := h.neZero
  -- smallest first coordinate, then smallest second coordinate
  obtain ⟨j, hj⟩ := Finite.exists_min (fun i => toLex (v i))
  -- a line turned slightly from the vertical
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ∀ i, i ≠ j → lev d (v j) < lev d (v i) := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, i ≠ j → lev d (v j) < lev d (v i) := by
      rw [eventually_all]; intro i
      by_cases hi : i = j
      · exact Eventually.of_forall fun _ e => absurd hi e
      · rcases (Prod.Lex.toLex_le_toLex.1 (hj i)) with h1 | ⟨h1, h2⟩
        · have c1 : Continuous fun d : ℝ => lev d (v j) := by unfold lev; fun_prop
          have c2 : Continuous fun d : ℝ => lev d (v i) := by unfold lev; fun_prop
          have : ∀ᶠ d in 𝓝 (0 : ℝ), lev d (v j) < lev d (v i) :=
            c1.continuousAt.eventually_lt c2.continuousAt (by simpa [lev] using h1)
          exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ e _ => e
        · filter_upwards [self_mem_nhdsWithin] with d hd _
          have hd : 0 < d := hd
          have h3 : (v j).2 < (v i).2 := lt_of_le_of_ne h2 fun e => hi (h.inj (Prod.ext h1 e)).symm
          simp only [lev]; rw [h1]; nlinarith
    exact this.exists
  set b := v j with hb
  set a := v (j + 1) with ha
  set c := v (j - 1) with hc
  have fa : lev d b < lev d a := hd _ (succ_ne h.three_le j)
  have fc : lev d b < lev d c := hd _ fun e => one_ne h.three_le (by linear_combination -e)
  have ne : det (a - b) (c - b) ≠ 0 := by
    refine (corner_shape h j).resolve_right ?_
    rintro ⟨x, y, hx, hy, hxy, e⟩
    have := congrArg (lev d) e
    rw [lev_comb] at this
    obtain rfl : x = 1 - y := by linarith
    nlinarith [mul_pos hx (sub_pos.2 fc), mul_pos hy (sub_pos.2 fa)]
  refine ⟨j, ne, ?_⟩
  -- no point of the polygon lies on the left side of the line
  have left : ∀ z ∈ poly v, lev d b ≤ lev d z := by
    intro z hz
    obtain ⟨i, x, y, hx, hy, hxy, rfl⟩ := mem_iUnion.1 hz
    have hall : ∀ i, lev d b ≤ lev d (v i) := fun i => by
      by_cases hi : i = j
      · rw [hi]
      · exact (hd i hi).le
    rw [lev_comb]
    obtain rfl : x = 1 - y := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (hall i) hx, mul_le_mul_of_nonneg_left (hall (i + 1)) hy]
  have hH : {z | lev d z < lev d b} ⊆ outside v := by
    refine unbounded_outside ?_ (fun z hz hz' => absurd (left z hz') (not_le.2 hz)) ?_
    · refine Convex.isPreconnected fun p hp q hq x y hx hy hxy => ?_
      simp only [mem_ofPred_eq] at *
      rw [lev_comb]; exact convex_Iio (lev d b) (show lev d p ∈ Iio _ from hp) (show lev d q ∈ Iio _ from hq) hx hy hxy
    · intro hbd
      obtain ⟨M, hM⟩ := hbd.exists_norm_le
      have := hM (-|M| - |lev d b| - 1, 0) (by
        simp only [mem_ofPred_eq]
        simp only [lev, mul_zero, add_zero]
        linarith [neg_abs_le (b.1 + d * b.2), abs_nonneg M])
      have h2 := (norm_fst_le _).trans this
      simp only [Real.norm_eq_abs] at h2
      linarith [neg_abs_le (-|M| - |lev d b| - 1), neg_le_abs (-|M| - |lev d b| - 1), le_abs_self M,
        abs_nonneg (lev d b)]
  -- the two sectors
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (near_corner h j)
  have na : 0 < ‖a - b‖ := norm_pos_iff.2 (by rintro e; simp [e, det] at ne)
  have nc : 0 < ‖c - b‖ := norm_pos_iff.2 (by rintro e; simp [e, det] at ne)
  set r := min ρ (min ‖a - b‖ ‖c - b‖) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨c1, c2, h3, -⟩ := sectors ne (r := r)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  have hP : ∀ z ∈ Metric.ball b r, z ∈ segment ℝ b a ∪ segment ℝ b c ↔ z ∈ poly v := fun z hz =>
    hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  have off : ∀ z, z ∈ Metric.ball b r \ (segment ℝ b a ∪ segment ℝ b c) → z ∈ (poly v)ᶜ :=
    fun z hz hz' => hz.2 ((hP z hz.1).2 hz')
  have hbr : b ∈ Metric.ball b r := Metric.mem_ball_self hr0
  -- the larger sector has points on the left side of the line
  have big : Metric.ball b r ∩ {z | cs b a c z < 0 ∨ cr b a c z < 0} ⊆ outside v := by
    refine sub_outside c2 (fun z hz => off z (h3 ▸ Or.inr hz)) ?_
    obtain ⟨t, ht, ht0⟩ := ((dir_mem Metric.isOpen_ball hbr (-(a - b))).and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := ht0
    refine ⟨b + t • (-(a - b)), ⟨ht, Or.inl ?_⟩, hH ?_⟩
    · have : b + t • (-(a - b)) = b + (-t) • (a - b) + (0 : ℝ) • (c - b) := by module
      rw [this, cs_eq ne]; linarith
    · have : lev d (b + t • (-(a - b))) = lev d b - t * (lev d a - lev d b) := by simp [lev]; ring
      simp only [mem_ofPred_eq]; rw [this]; nlinarith [mul_pos ht0 (sub_pos.2 fa)]
  -- `b` is a boundary point of the inside too
  have small : Metric.ball b r ∩ {z | 0 < cs b a c z ∧ 0 < cr b a c z} ⊆ inside v := by
    refine sub_inside c1 (fun z hz => off z (h3 ▸ Or.inl hz)) ?_
    have : b ∈ frontier (inside v) := by rw [(polygon h).2.2.2.2.1]; exact corner_mem v j
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 this.1 _ Metric.isOpen_ball hbr
    have : z ∈ Metric.ball b r \ (segment ℝ b a ∪ segment ℝ b c) :=
      ⟨hz, fun e => hz'.1 ((hP z hz).1 e)⟩
    rw [h3] at this
    rcases this with e | e
    · exact ⟨z, e, hz'⟩
    · exact absurd hz'.2 (big e).2
  filter_upwards [Metric.ball_mem_nhds b hr0] with z hz h1 h2 using small ⟨hz, h1, h2⟩

/-! ### Step 2. Sides cannot turn back in the triangle -/

/-- The distance from the line through `a` and `c`, divided by that of `b`. -/
noncomputable def hgt (b a c z : Pt) : ℝ := 1 - cs b a c z - cr b a c z

lemma hgt_comb (b a c p q : Pt) {x y : ℝ} (h : x + y = 1) :
    hgt b a c (x • p + y • q) = x * hgt b a c p + y * hgt b a c q := by
  simp only [hgt]; rw [cs_comb _ _ _ _ _ h, cr_comb _ _ _ _ _ h]
  obtain rfl : y = 1 - x := by linarith
  ring

@[fun_prop] lemma hgt_cont (b a c : Pt) : Continuous (hgt b a c) := by unfold hgt; fun_prop

/-- The closed triangle in these coordinates. -/
def tri (b a c : Pt) : Set Pt := {z | 0 ≤ cs b a c z ∧ 0 ≤ cr b a c z ∧ 0 ≤ hgt b a c z}

/-- Let `b` be the only corner in the triangle higher than `η ≥ 0`. A point of the triangle higher
than `η` and not on the two sides at `b` is not on the polygon. -/
theorem no_turn {v : ZMod n → Pt} (h : IsSimple v) {j : ZMod n}
    (hd : det (v (j + 1) - v j) (v (j - 1) - v j) ≠ 0) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ k, v k ∈ tri (v j) (v (j + 1)) (v (j - 1)) →
      η < hgt (v j) (v (j + 1)) (v (j - 1)) (v k) → k = j) {x : Pt}
    (xs : 0 < cs (v j) (v (j + 1)) (v (j - 1)) x) (xr : 0 < cr (v j) (v (j + 1)) (v (j - 1)) x)
    (xh : η < hgt (v j) (v (j + 1)) (v (j - 1)) x) : x ∉ poly v := by
  intro hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hba : side v j = segment ℝ (v j) (v (j + 1)) := rfl
  have hbc : side v (j - 1) = segment ℝ (v j) (v (j - 1)) := by
    rw [side, sub_add_cancel, segment_symm]
  -- the side is not one of the two sides at `b`
  have i1 : i ≠ j := by
    rintro rfl; rw [hba] at hi; linarith [((mem_ba hd).1 hi).1]
  have i2 : i ≠ j - 1 := by
    rintro rfl; rw [hbc] at hi; linarith [((mem_bc hd).1 hi).1]
  -- in the direction of each end it goes down to `η`
  have down : ∀ e, v e ∈ side v i → e ≠ j → hgt (v j) (v (j + 1)) (v (j - 1)) (v e) ≤ η := by
    intro e he hej
    by_contra! hlt
    have hneg : min (cs (v j) (v (j + 1)) (v (j - 1)) (v e)) (cr (v j) (v (j + 1)) (v (j - 1)) (v e)) ≤ 0 := by
      by_contra! hpos
      obtain ⟨p1, p2⟩ := lt_min_iff.1 hpos
      exact hej (hc e ⟨p1.le, p2.le, by linarith⟩ hlt)
    obtain ⟨y, hy, hy0⟩ := (convex_segment (v e) x).isPreconnected.intermediate_value
      (f := fun z => min (cs (v j) (v (j + 1)) (v (j - 1)) z) (cr (v j) (v (j + 1)) (v (j - 1)) z))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      (Continuous.continuousOn (by fun_prop)) ⟨hneg, (lt_min xs xr).le⟩
    have yi : y ∈ side v i := (convex_segment _ _).segment_subset he hi hy
    have yh : 0 < hgt (v j) (v (j + 1)) (v (j - 1)) y := by
      obtain ⟨α, β, h1, h2, h3, rfl⟩ := hy
      rw [hgt_comb _ _ _ _ _ h3]
      exact hη.trans_lt (convex_Ioi η hlt xh h1 h2 h3)
    simp only at hy0
    have y1 : 0 ≤ cs (v j) (v (j + 1)) (v (j - 1)) y := hy0 ▸ min_le_left _ _
    have y2 : 0 ≤ cr (v j) (v (j + 1)) (v (j - 1)) y := hy0 ▸ min_le_right _ _
    have yh' := yh
    simp only [hgt] at yh'
    -- it would leave through one of the two sides at `b`
    rcases min_choice (cs (v j) (v (j + 1)) (v (j - 1)) y) (cr (v j) (v (j + 1)) (v (j - 1)) y) with e1 | e1
    · have y0 : cs (v j) (v (j + 1)) (v (j - 1)) y = 0 := e1 ▸ hy0
      have : y ∈ side v (j - 1) := hbc ▸ (mem_bc hd).2 ⟨y0, y2, by linarith⟩
      rcases h.meet i (j - 1) y i2 yi this with ⟨-, e2⟩ | ⟨e2, -⟩
      · rw [e2, hgt, cs_c hd, cr_c hd] at yh; linarith
      · exact i1 (by rw [e2]; ring)
    · have y0 : cr (v j) (v (j + 1)) (v (j - 1)) y = 0 := e1 ▸ hy0
      have : y ∈ side v j := hba ▸ (mem_ba hd).2 ⟨y0, y1, by linarith⟩
      rcases h.meet i j y i1 yi this with ⟨e2, -⟩ | ⟨e2, e3⟩
      · exact i2 (by rw [e2]; ring)
      · rw [e3, e2, hgt, cs_a hd, cr_a hd] at yh; linarith
  have d1 := down i (left_mem v i) i1
  have d2 := down (i + 1) (right_mem v i) fun e => i2 (by rw [← e]; ring)
  obtain ⟨α, β, h1, h2, h3, rfl⟩ := hi
  rw [hgt_comb _ _ _ _ _ h3] at xh
  exact absurd xh (not_lt.2 (convex_Iic η d1 d2 h1 h2 h3))

/-! ### Step 3. A diagonal -/

theorem exists_diagonal {v : ZMod n → Pt} (h : IsSimple v) (hn : 4 ≤ n) :
    ∃ i j, IsDiagonal v (v i) (v j) := by
  have := h.neZero
  obtain ⟨j, hd, near⟩ := outward_corner h
  have three : (3 : ZMod n) ≠ 0 := by
    have := cast_ne (n := n) (k := 3) (by omega) (by omega); exact_mod_cast this
  have two := two_ne h.three_le
  have one := one_ne h.three_le
  have notba : ∀ k, k ≠ j → k ≠ j + 1 → v k ∉ segment ℝ (v j) (v (j + 1)) := fun k h1 h2 h3 =>
    (corner_side h h3).elim h1 h2
  have notbc : ∀ k, k ≠ j → k ≠ j - 1 → v k ∉ segment ℝ (v j) (v (j - 1)) := by
    intro k h1 h2 h3
    have : v k ∈ side v (j - 1) := by rw [side, sub_add_cancel, segment_symm]; exact h3
    rcases corner_side h this with e | e
    · exact h2 e
    · exact h1 (by rw [e]; ring)
  have sB := cs_b hd
  have rB := cr_b hd
  have sA := cs_a hd
  have rA := cr_a hd
  have sC := cs_c hd
  have rC := cr_c hd
  have mba := fun z => mem_ba hd (z := z)
  have mbc := fun z => mem_bc hd (z := z)
  have ext := fun p q => ext_coord hd (p := p) (q := q)
  have turn := fun η hη hc x => no_turn h hd (η := η) hη hc (x := x)
  have hs := fun p q x y e => cs_comb (v j) (v (j + 1)) (v (j - 1)) p q (x := x) (y := y) e
  have hr := fun p q x y e => cr_comb (v j) (v (j + 1)) (v (j - 1)) p q (x := x) (y := y) e
  have hh := fun p q x y e => hgt_comb (v j) (v (j + 1)) (v (j - 1)) p q (x := x) (y := y) e
  have cs' := cs_cont (v j) (v (j + 1)) (v (j - 1))
  have cr' := cr_cont (v j) (v (j + 1)) (v (j - 1))
  have hdef : ∀ z, hgt (v j) (v (j + 1)) (v (j - 1)) z =
    1 - cs (v j) (v (j + 1)) (v (j - 1)) z - cr (v j) (v (j + 1)) (v (j - 1)) z := fun _ => rfl
  have trid : ∀ z, z ∈ tri (v j) (v (j + 1)) (v (j - 1)) ↔ 0 ≤ cs (v j) (v (j + 1)) (v (j - 1)) z ∧
    0 ≤ cr (v j) (v (j + 1)) (v (j - 1)) z ∧ 0 ≤ hgt (v j) (v (j + 1)) (v (j - 1)) z := fun _ => Iff.rfl
  generalize cs (v j) (v (j + 1)) (v (j - 1)) = s at *
  generalize cr (v j) (v (j + 1)) (v (j - 1)) = r at *
  generalize hgt (v j) (v (j + 1)) (v (j - 1)) = g at *
  -- a corner in the triangle, other than `a`, `b`, `c`, is not on the two sides at `b`
  have pos : ∀ k, v k ∈ tri (v j) (v (j + 1)) (v (j - 1)) → k ≠ j → k ≠ j + 1 → k ≠ j - 1 →
      0 < s (v k) ∧ 0 < r (v k) := by
    intro k hk k1 k2 k3
    obtain ⟨h1, h2, h3⟩ := (trid _).1 hk
    rw [hdef] at h3
    refine ⟨lt_of_le_of_ne h1 fun e => notbc k k1 k3 ((mbc _).2 ⟨e.symm, h2, by linarith⟩),
      lt_of_le_of_ne h2 fun e => notba k k1 k2 ((mba _).2 ⟨e.symm, h1, by linarith⟩)⟩
  by_cases hex : ∃ k, v k ∈ tri (v j) (v (j + 1)) (v (j - 1)) ∧ k ≠ j ∧ k ≠ j + 1 ∧ k ≠ j - 1
  · -- the corner `d` in the triangle that is farthest from the line `ac`
    obtain ⟨k, ⟨hk, k1, k2, k3⟩, hmax⟩ := Set.exists_max_image
      {k | v k ∈ tri (v j) (v (j + 1)) (v (j - 1)) ∧ k ≠ j ∧ k ≠ j + 1 ∧ k ≠ j - 1}
      (fun k => g (v k)) (toFinite _) hex
    obtain ⟨p1, p2⟩ := pos k hk k1 k2 k3
    have p3 := ((trid _).1 hk).2.2
    refine ⟨j, k, h.inj.ne k1.symm, mem_range_self _, mem_range_self _, ?_⟩
    refine sub_inside (convex_openSegment _ _).isPreconnected ?_ ?_
    · rintro x ⟨α, β, h1, h2, h3, rfl⟩
      refine turn (g (v k)) p3 ?_ _ ?_ ?_ ?_
      · intro m hm hgm
        by_contra hmj
        by_cases m2 : m = j + 1
        · rw [m2, hdef (v (j + 1)), sA, rA] at hgm; linarith
        by_cases m3 : m = j - 1
        · rw [m3, hdef (v (j - 1)), sC, rC] at hgm; linarith
        · exact absurd (hmax m ⟨hm, hmj, m2, m3⟩) (not_le.2 hgm)
      · rw [hs _ _ _ _ h3, sB]; nlinarith [mul_pos h2 p1]
      · rw [hr _ _ _ _ h3, rB]; nlinarith [mul_pos h2 p2]
      · rw [hh _ _ _ _ h3, hdef (v j), sB, rB]
        have : g (v k) < 1 := by rw [hdef]; linarith
        obtain rfl : β = 1 - α := by linarith
        nlinarith [mul_pos h1 (sub_pos.2 this)]
    · have l1 := dir_mem isOpen_interior (mem_interior_iff_mem_nhds.2 near) (v k - v j)
      have l2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (l1.and l2 |>.and self_mem_nhdsWithin).exists
      have h3 : 0 < t := h3
      have e : v j + t • (v k - v j) = (1 - t) • v j + t • v k := by module
      have h1 := interior_subset h1
      rw [e] at h1
      refine ⟨_, ⟨1 - t, t, by linarith, h3, by ring, rfl⟩, h1 ?_ ?_⟩
      · rw [hs _ _ _ _ (by ring), sB]; nlinarith [mul_pos h3 p1]
      · rw [hr _ _ _ _ (by ring), rB]; nlinarith [mul_pos h3 p2]
  · -- no other corner: `ac` is a diagonal
    push Not at hex
    have t0 := turn 0 le_rfl (by
      intro m hm hgm
      by_contra hmj
      by_cases m2 : m = j + 1
      · rw [m2, hdef (v (j + 1)), sA, rA] at hgm; linarith
      · rw [hex m hm hmj m2, hdef (v (j - 1)), sC, rC] at hgm; linarith)
    -- the corners do not lie in the set `M`
    have noM : ∀ k, 0 < s (v k) → 0 < r (v k) → ¬ 0 ≤ g (v k) := by
      intro k h1 h2 h3
      by_cases k1 : k = j
      · rw [k1, sB] at h1; linarith
      by_cases k2 : k = j + 1
      · rw [k2, rA] at h2; linarith
      · rw [hex k ((trid _).2 ⟨h1.le, h2.le, h3⟩) k1 k2, sC] at h1; linarith
    -- a side through a point `x` strictly between `a` and `c` cannot go up
    have noup : ∀ i x, x ∈ side v i → 0 < s x → 0 < r x → g x = 0 → ∀ e, v e ∈ side v i → g (v e) ≤ 0 := by
      intro i x hx h1 h2 h3 e he
      by_contra! hlt
      have hop : IsOpen {z | 0 < s z ∧ 0 < r z} :=
        (isOpen_lt continuous_const cs').and (isOpen_lt continuous_const cr')
      have l1 := dir_mem hop ⟨h1, h2⟩ (v e - x)
      have l2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ⟨m1, m2⟩, m3⟩ := (l1.and l2 |>.and self_mem_nhdsWithin).exists
      have m3 : 0 < t := m3
      have e' : x + t • (v e - x) = (1 - t) • x + t • v e := by module
      rw [e'] at m1
      refine t0 _ m1.1 m1.2 ?_ (side_sub v i ((convex_segment _ _).segment_subset hx he
        ⟨1 - t, t, by linarith, m3.le, by ring, rfl⟩))
      rw [hh _ _ _ _ (by ring), h3]; nlinarith [mul_pos m3 hlt]
    have offM : {z | 0 < s z ∧ 0 < r z ∧ 0 ≤ g z} ⊆ (poly v)ᶜ := by
      rintro x ⟨h1, h2, h3⟩ hx
      rcases eq_or_lt_of_le h3 with h3 | h3
      swap
      · exact t0 x h1 h2 h3 hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have g1 := noup i x hi h1 h2 h3.symm i (left_mem v i)
      have g2 := noup i x hi h1 h2 h3.symm (i + 1) (right_mem v i)
      have hi' := hi
      obtain ⟨α, β, a1, a2, a3, rfl⟩ := hi'
      have nα : α ≠ 0 := by
        rintro rfl
        obtain rfl : β = 1 := by linarith
        rw [zero_smul, zero_add, one_smul] at h1 h2 h3
        exact noM _ h1 h2 h3.le
      have nβ : β ≠ 0 := by
        rintro rfl
        obtain rfl : α = 1 := by linarith
        rw [zero_smul, add_zero, one_smul] at h1 h2 h3
        exact noM _ h1 h2 h3.le
      have a1 : 0 < α := lt_of_le_of_ne a1 nα.symm
      have a2 : 0 < β := lt_of_le_of_ne a2 nβ.symm
      rw [hh _ _ _ _ a3] at h3
      rw [hs _ _ _ _ a3] at h1
      rw [hr _ _ _ _ a3] at h2
      -- so the side lies on the line through `a` and `c`
      have q1 : g (v i) = 0 := by nlinarith [mul_nonneg a2.le (neg_nonneg.2 g2)]
      have q2 : g (v (i + 1)) = 0 := by nlinarith [mul_nonneg a1.le (neg_nonneg.2 g1)]
      have n1 := fun h1 h2 => noM i h1 h2 q1.ge
      have n2 := fun h1 h2 => noM (i + 1) h1 h2 q2.ge
      have e1 := hdef (v i)
      have e2 := hdef (v (i + 1))
      rw [q1] at e1; rw [q2] at e2
      -- and it contains `a` and `c`
      have both : ∀ w, w = 0 ∨ w = 1 → ∃ y ∈ side v i, s y = w ∧ g y = 0 := by
        intro w hw
        have hmem : w ∈ s '' side v i := by
          have pc := (convex_segment (v i) (v (i + 1))).isPreconnected
          by_cases c1 : 0 < s (v i)
          · have c2 : r (v i) ≤ 0 := not_lt.1 (n1 c1)
            have c3 : s (v (i + 1)) ≤ 0 := by
              by_contra! c3
              have := not_lt.1 (n2 c3)
              nlinarith [mul_nonneg a1.le (neg_nonneg.2 c2), mul_nonneg a2.le (neg_nonneg.2 this)]
            exact pc.intermediate_value (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
              cs'.continuousOn (by rcases hw with rfl | rfl <;> constructor <;> linarith)
          · have c1 := not_lt.1 c1
            have c2 : 0 < s (v (i + 1)) := by
              by_contra! c2
              nlinarith [mul_nonneg a1.le (neg_nonneg.2 c1), mul_nonneg a2.le (neg_nonneg.2 c2)]
            have c3 := not_lt.1 (n2 c2)
            exact pc.intermediate_value (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
              cs'.continuousOn (by rcases hw with rfl | rfl <;> constructor <;> linarith)
        obtain ⟨y, hy, rfl⟩ := hmem
        refine ⟨y, hy, rfl, ?_⟩
        obtain ⟨α, β, -, -, a3, rfl⟩ := hy
        rw [hh _ _ _ _ a3, q1, q2]; ring
      have hA : v (j + 1) ∈ side v i := by
        obtain ⟨y, hy, y1, y2⟩ := both 1 (Or.inr rfl)
        rw [hdef] at y2
        rwa [ext (v (j + 1)) y (by rw [sA, y1]) (by rw [rA]; linarith)]
      have hC : v (j - 1) ∈ side v i := by
        obtain ⟨y, hy, y1, y2⟩ := both 0 (Or.inl rfl)
        rw [hdef] at y2
        rwa [ext (v (j - 1)) y (by rw [sC, y1]) (by rw [rC]; linarith)]
      -- then `n = 3`, which is excluded
      rcases corner_side h hA with e3 | e3 <;> rcases corner_side h hC with e4 | e4
      · exact two (by linear_combination e3 - e4)
      · exact three (by linear_combination e3 - e4)
      · exact one (by linear_combination e3 - e4)
      · exact two (by linear_combination e3 - e4)
    have hsub : {z | 0 < s z ∧ 0 < r z ∧ 0 ≤ g z} ⊆ inside v := by
      refine sub_inside (Convex.isPreconnected ?_) offM ?_
      · rintro p ⟨p1, p2, p3⟩ q ⟨q1, q2, q3⟩ x y hx hy hxy
        refine ⟨?_, ?_, ?_⟩
        · rw [hs _ _ _ _ hxy]; exact convex_Ioi (0 : ℝ) p1 q1 hx hy hxy
        · rw [hr _ _ _ _ hxy]; exact convex_Ioi (0 : ℝ) p2 q2 hx hy hxy
        · rw [hh _ _ _ _ hxy]; exact convex_Ici (0 : ℝ) p3 q3 hx hy hxy
      · -- a point near `b` on the way to the middle of `ac`
        set m : Pt := (1 / 2 : ℝ) • v (j + 1) + (1 / 2 : ℝ) • v (j - 1) with hm
        have m1 : s m = 1 / 2 := by rw [hs _ _ _ _ (by norm_num), sA, sC]; ring
        have m2 : r m = 1 / 2 := by rw [hr _ _ _ _ (by norm_num), rA, rC]; ring
        have m3 : g m = 0 := by rw [hdef, m1, m2]; ring
        have l1 := dir_mem isOpen_interior (mem_interior_iff_mem_nhds.2 near) (m - v j)
        have l2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
        obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (l1.and l2 |>.and self_mem_nhdsWithin).exists
        have h3 : 0 < t := h3
        have e : v j + t • (m - v j) = (1 - t) • v j + t • m := by module
        have h1 := interior_subset h1
        rw [e] at h1
        have w1 : 0 < s ((1 - t) • v j + t • m) := by
          rw [hs _ _ _ _ (by ring), sB, m1]; linarith
        have w2 : 0 < r ((1 - t) • v j + t • m) := by
          rw [hr _ _ _ _ (by ring), rB, m2]; linarith
        refine ⟨_, ⟨w1, w2, ?_⟩, h1 w1 w2⟩
        rw [hh _ _ _ _ (by ring), m3, hdef, sB, rB]; linarith
    refine ⟨j + 1, j - 1, h.inj.ne fun e => two (by linear_combination e), mem_range_self _,
      mem_range_self _, Subset.trans ?_ hsub⟩
    rintro x ⟨α, β, h1, h2, h3, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hs _ _ _ _ h3, sA, sC]; linarith
    · rw [hr _ _ _ _ h3, rA, rC]; linarith
    · rw [hh _ _ _ _ h3, hdef, hdef, sA, rA, sC, rC]; linarith

/-! ### Step 4. A diagonal divides the inside -/

/-- One half of Step 4: the inside of the first part lies in the inside of the whole polygon and
does not meet the second part. Here `P = Q₁ ∪ Q₂`, `P₁ = S ∪ Q₁`, `P₂ = S ∪ Q₂`, where `S` is the
diagonal and `Q₁`, `Q₂` are the two parts of `P`, whose common points are ends of `S`. -/
lemma half {n₁ n₂ : ℕ} {v : ZMod n → Pt} {u₁ : ZMod n₁ → Pt} {u₂ : ZMod n₂ → Pt} (h : IsSimple v)
    (h₁ : IsSimple u₁) {S Q₁ Q₂ : Set Pt} (hP : poly v = Q₁ ∪ Q₂)
    (p₁ : poly u₁ = S ∪ Q₁) (p₂ : poly u₂ = S ∪ Q₂) (hS : S ⊆ poly v ∪ inside v)
    (hQ : Q₁ ∩ Q₂ ⊆ S) : inside u₁ ⊆ inside v ∧ Disjoint (inside u₁) (poly u₂) := by
  have oE := outside_mem_comps h
  -- the outside of `P` lies outside `P₁`
  have E₁ : outside v ⊆ outside u₁ := by
    refine unbounded_outside (comps_conn oE) ?_ (polygon h).2.2.2.1
    intro x hx hx'
    rw [p₁] at hx'
    rcases hx' with e | e
    · rcases hS e with e' | e'
      · exact hx.1 e'
      · exact hx.2 e'.2
    · exact hx.1 (hP ▸ Or.inl e)
  -- so do the points of the second part
  have B₂ : Q₂ \ S ⊆ outside u₁ := by
    rintro x ⟨hx, hxS⟩
    have hx1 : x ∉ poly u₁ := by
      rw [p₁]; rintro (e | e)
      · exact hxS e
      · exact hxS (hQ ⟨e, hx⟩)
    rcases mem_trichotomy u₁ x with e | e | e
    · exact absurd e hx1
    · have : x ∈ frontier (outside v) := by rw [(polygon h).2.2.2.2.2, hP]; exact Or.inr hx
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 this.1 _ (comps_open h₁ (inside_mem_comps h₁)) e
      exact absurd y1.2 (E₁ y2).2
    · exact e
  have dis : ∀ x ∈ inside u₁, x ∉ poly u₂ := by
    intro x hx hx'
    rw [p₂] at hx'
    by_cases hxS : x ∈ S
    · exact hx.1 (p₁ ▸ Or.inl hxS)
    · exact (B₂ ⟨hx'.resolve_left hxS, hxS⟩).2 hx.2
  refine ⟨fun x hx => ?_, disjoint_left.2 dis⟩
  rcases mem_trichotomy v x with e | e | e
  · rw [hP] at e
    rcases e with e | e
    · exact absurd (p₁ ▸ Or.inr e) hx.1
    · exact absurd (p₂ ▸ Or.inr e) (dis x hx)
  · exact e
  · exact absurd hx.2 (E₁ e).2

/-- Step 4 for the sets: the inside without the diagonal is the disjoint union of the insides of the
two parts. `m` is a point strictly between the ends, and each part has a point off the other. -/
theorem divide {n₁ n₂ : ℕ} {v : ZMod n → Pt} {u₁ : ZMod n₁ → Pt} {u₂ : ZMod n₂ → Pt} (h : IsSimple v)
    (h₁ : IsSimple u₁) (h₂ : IsSimple u₂) {S Q₁ Q₂ : Set Pt} (hP : poly v = Q₁ ∪ Q₂)
    (p₁ : poly u₁ = S ∪ Q₁) (p₂ : poly u₂ = S ∪ Q₂) (hS : S ⊆ poly v ∪ inside v)
    (hQ : Q₁ ∩ Q₂ ⊆ S) (hm : (S ∩ inside v).Nonempty) (hb : (Q₁ \ (S ∪ Q₂)).Nonempty) :
    Disjoint (inside u₁) (inside u₂) ∧ inside v \ S = inside u₁ ∪ inside u₂ := by
  obtain ⟨s1, d1⟩ := half h h₁ hP p₁ p₂ hS hQ
  obtain ⟨s2, d2⟩ := half h h₂ (by rw [hP, union_comm]) p₂ p₁ hS (by rwa [inter_comm])
  have c1 := comps_conn (inside_mem_comps h₁)
  have c2 := comps_conn (inside_mem_comps h₂)
  have f1 := (polygon h₁).2.2.2.2.1
  have f2 := (polygon h₂).2.2.2.2.1
  -- the two insides are different components, since `P₁ ≠ P₂`
  have dis : Disjoint (inside u₁) (inside u₂) := by
    by_contra hne
    rw [not_disjoint_iff] at hne
    obtain ⟨z, z1, z2⟩ := hne
    have e1 := sub_inside c1 (fun x hx hx' => disjoint_left.1 d1 hx hx') ⟨z, z1, z2⟩
    have e2 := sub_inside c2 (fun x hx hx' => disjoint_left.1 d2 hx hx') ⟨z, z2, z1⟩
    rw [subset_antisymm e1 e2, f2] at f1
    obtain ⟨y, y1, y2⟩ := hb
    exact y2 (p₂ ▸ f1 ▸ p₁ ▸ Or.inr y1)
  refine ⟨dis, subset_antisymm ?_ ?_⟩
  swap
  · rintro x (hx | hx)
    · exact ⟨s1 hx, fun e => hx.1 (p₁ ▸ Or.inl e)⟩
    · exact ⟨s2 hx, fun e => hx.1 (p₂ ▸ Or.inl e)⟩
  rintro x ⟨hx, hxS⟩
  by_contra hcon
  -- `W` is another component of the plane without `P₁ ∪ P₂`
  have hcl : IsClosed (poly u₁ ∪ poly u₂) := (closed_poly h₁).union (closed_poly h₂)
  have hR : ∀ z, z ∉ poly v → z ∉ S → z ∈ (poly u₁ ∪ poly u₂)ᶜ := by
    rintro z z1 z2 (e | e)
    · rw [p₁] at e; exact e.elim z2 fun e => z1 (hP ▸ Or.inl e)
    · rw [p₂] at e; exact e.elim z2 fun e => z1 (hP ▸ Or.inr e)
  have hxR := hR x hx.1 hxS
  have hxW := mem_connectedComponentIn hxR
  have cW : IsPreconnected (connectedComponentIn (poly u₁ ∪ poly u₂)ᶜ x) :=
    isPreconnected_connectedComponentIn
  have oW := comp_open hcl x
  have sW := connectedComponentIn_subset (poly u₁ ∪ poly u₂)ᶜ x
  have W1 : ∀ z ∈ connectedComponentIn (poly u₁ ∪ poly u₂)ᶜ x, z ∉ inside u₁ ∧ z ∉ inside u₂ := by
    intro z hz
    exact ⟨fun e => hcon (Or.inl (sub_inside cW (fun y hy e' => sW hy (Or.inl e')) ⟨z, hz, e⟩ hxW)),
      fun e => hcon (Or.inr (sub_inside cW (fun y hy e' => sW hy (Or.inr e')) ⟨z, hz, e⟩ hxW))⟩
  -- a point of the diagonal inside `P` has a disc whose two halves lie in the two insides
  have nob : ∀ m ∈ S, m ∈ inside v → m ∉ closure (connectedComponentIn (poly u₁ ∪ poly u₂)ᶜ x) := by
    intro m mS mI mW
    have hm1 : m ∈ poly u₁ := p₁ ▸ Or.inl mS
    have hm2 : m ∈ poly u₂ := p₂ ▸ Or.inl mS
    obtain ⟨D, hDO, hD, hmD, S₁, S₂, k1, k2, k3, k4⟩ :=
      twoSided_poly h₁ hm1 _ ((closed_poly h).isOpen_compl.mem_nhds mI.1)
    have hDS : ∀ z ∈ D, z ∉ poly u₁ → z ∉ poly u₂ := by
      intro z z1 z2 z3
      rw [p₂] at z3
      rcases z3 with e | e
      · exact z2 (p₁ ▸ Or.inl e)
      · exact hDO z1 (hP ▸ Or.inr e)
    have t1 : ∀ z, z ∈ S₁ ∪ S₂ → z ∈ D ∧ z ∉ poly u₁ := fun z hz => (k3 ▸ hz : z ∈ D \ poly u₁)
    obtain ⟨ne1, ne2⟩ := k4 m ⟨hmD, hm1⟩
    have ne1 := closure_nonempty_iff.1 ⟨m, ne1⟩
    have ne2 := closure_nonempty_iff.1 ⟨m, ne2⟩
    have in1 : S₁ ⊆ inside u₁ ∨ S₂ ⊆ inside u₁ := by
      have : m ∈ frontier (inside u₁) := f1 ▸ hm1
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 this.1 D hD hmD
      have : y ∈ S₁ ∪ S₂ := k3 ▸ ⟨y1, y2.1⟩
      rcases this with e | e
      · exact Or.inl (sub_inside k1 (fun z hz => (t1 z (Or.inl hz)).2) ⟨y, e, y2⟩)
      · exact Or.inr (sub_inside k2 (fun z hz => (t1 z (Or.inr hz)).2) ⟨y, e, y2⟩)
    have in2 : S₁ ⊆ inside u₂ ∨ S₂ ⊆ inside u₂ := by
      have : m ∈ frontier (inside u₂) := f2 ▸ hm2
      obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 this.1 D hD hmD
      have : y ∈ S₁ ∪ S₂ := k3 ▸ ⟨y1, disjoint_left.1 d2 y2⟩
      rcases this with e | e
      · exact Or.inl (sub_inside k1 (fun z hz => hDS z (t1 z (Or.inl hz)).1 (t1 z (Or.inl hz)).2) ⟨y, e, y2⟩)
      · exact Or.inr (sub_inside k2 (fun z hz => hDS z (t1 z (Or.inr hz)).1 (t1 z (Or.inr hz)).2) ⟨y, e, y2⟩)
    have cover : ∀ z ∈ S₁ ∪ S₂, z ∈ inside u₁ ∨ z ∈ inside u₂ := by
      obtain ⟨y1, hy1⟩ := ne1
      obtain ⟨y2, hy2⟩ := ne2
      rcases in1 with a1 | a1 <;> rcases in2 with a2 | a2
      · exact absurd (a2 hy1) (disjoint_left.1 dis (a1 hy1))
      · rintro z (e | e)
        exacts [Or.inl (a1 e), Or.inr (a2 e)]
      · rintro z (e | e)
        exacts [Or.inr (a2 e), Or.inl (a1 e)]
      · exact absurd (a2 hy2) (disjoint_left.1 dis (a1 hy2))
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 mW D hD hmD
    have : y ∈ S₁ ∪ S₂ := k3 ▸ ⟨y1, fun e => sW y2 (Or.inl e)⟩
    exact (cover y this).elim (W1 y y2).1 (W1 y y2).2
  -- so `W` is open and closed in the connected set `I`, and `W = I`
  have hIW : inside v ⊆ connectedComponentIn (poly u₁ ∪ poly u₂)ᶜ x := by
    refine (comps_conn (inside_mem_comps h)).subset_of_closure_inter_subset oW ⟨x, hx, hxW⟩ ?_
    rintro y ⟨y1, y2⟩
    have yS : y ∉ S := fun e => nob y e y2 y1
    have yR := hR y y2.1 yS
    obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 y1 _ (comp_open hcl y) (mem_connectedComponentIn yR)
    rw [connectedComponentIn_eq z2, ← connectedComponentIn_eq z1]
    exact mem_connectedComponentIn yR
  obtain ⟨m, mS, mI⟩ := hm
  exact sW (hIW mI) (Or.inl (p₁ ▸ Or.inl mS))

/-! ### The two polygons on the sides of a diagonal -/

/-- The corners `v s, …, v (s + k)`, closed up by the segment from the last to the first. -/
def arc (v : ZMod n → Pt) (s : ZMod n) (k : ℕ) : ZMod (k + 1) → Pt := fun i => v (s + (i.val : ZMod n))

lemma cast_inj {a b : ℕ} (ha : a < n) (hb : b < n) (e : (a : ZMod n) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at e
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

lemma succ_val {k : ℕ} {i : ZMod (k + 1)} (hi : i.val < k) : (i + 1).val = i.val + 1 := by
  have : i + 1 = ((i.val + 1 : ℕ) : ZMod (k + 1)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.val_cast_of_lt (by omega)]

lemma succ_last {k : ℕ} {i : ZMod (k + 1)} (hi : i.val = k) : i + 1 = 0 := by
  rw [← ZMod.natCast_zmod_val i, hi]
  exact_mod_cast ZMod.natCast_self (k + 1)

lemma arc_side (v : ZMod n → Pt) (s : ZMod n) {k : ℕ} {i : ZMod (k + 1)} (hi : i.val < k) :
    side (arc v s k) i = side v (s + (i.val : ZMod n)) := by
  simp only [side, arc, succ_val hi, Nat.cast_add, Nat.cast_one, add_assoc]

lemma arc_last (v : ZMod n → Pt) (s : ZMod n) {k : ℕ} {i : ZMod (k + 1)} (hi : i.val = k) :
    side (arc v s k) i = segment ℝ (v s) (v (s + (k : ZMod n))) := by
  simp only [side, arc, succ_last hi, hi, ZMod.val_zero, Nat.cast_zero, add_zero]
  exact segment_symm ℝ _ _

/-- The part of the polygon from `v s` to `v (s + k)`. -/
def part (v : ZMod n → Pt) (s : ZMod n) (k : ℕ) : Set Pt := {x | ∃ j < k, x ∈ side v (s + (j : ZMod n))}

lemma poly_arc (v : ZMod n → Pt) (s : ZMod n) (k : ℕ) :
    poly (arc v s k) = segment ℝ (v s) (v (s + (k : ZMod n))) ∪ part v s k := by
  ext x
  simp only [poly, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (ZMod.val_lt i)) with e | e
    · exact Or.inr ⟨i.val, e, arc_side v s e ▸ hi⟩
    · exact Or.inl (arc_last v s e ▸ hi)
  · rintro (hx | ⟨j, hj, hx⟩)
    · have e : ((k : ZMod (k + 1))).val = k := ZMod.val_cast_of_lt (Nat.lt_succ_self k)
      exact ⟨(k : ZMod (k + 1)), by rw [arc_last v s e]; exact hx⟩
    · have e : ((j : ZMod (k + 1))).val = j := ZMod.val_cast_of_lt (by omega)
      exact ⟨(j : ZMod (k + 1)), by rw [arc_side v s (by rw [e]; exact hj), e]; exact hx⟩

/-- The closing segment meets the sides of the part only in its ends. -/
lemma closing {v : ZMod n → Pt} (h : IsSimple v) {s : ZMod n} {k : ℕ} (hk : k < n)
    (hS : Disjoint (openSegment ℝ (v s) (v (s + (k : ZMod n)))) (poly v)) {j : ℕ} (hj : j < k) {x : Pt}
    (hx : x ∈ segment ℝ (v s) (v (s + (k : ZMod n)))) (hx' : x ∈ side v (s + (j : ZMod n))) :
    (j = 0 ∧ x = v s) ∨ (j + 1 = k ∧ x = v (s + (k : ZMod n))) := by
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hx
  · left
    refine ⟨?_, rfl⟩
    rcases corner_side h hx' with e | e
    · exact cast_inj (n := n) (by omega) (by omega) (by push_cast; linear_combination -e)
    · exact absurd (show ((j + 1 : ℕ) : ZMod n) = 0 by push_cast; linear_combination -e)
        (cast_ne (by omega) (by omega))
  · right
    refine ⟨?_, rfl⟩
    rcases corner_side h hx' with e | e
    · have := cast_inj (n := n) hk (by omega) (show (k : ZMod n) = (j : ZMod n) by linear_combination e)
      omega
    · exact cast_inj (n := n) (by omega) hk (by push_cast; linear_combination -e)
  · exact absurd (side_sub v _ hx') (disjoint_left.1 hS hx)

/-- The polygon that a diagonal cuts off is simple. -/
lemma arc_simple {v : ZMod n → Pt} (h : IsSimple v) {s : ZMod n} {k : ℕ} (h2 : 2 ≤ k) (hk : k < n)
    (hS : Disjoint (openSegment ℝ (v s) (v (s + (k : ZMod n)))) (poly v)) : IsSimple (arc v s k) := by
  have hle : ∀ i : ZMod (k + 1), i.val ≤ k := fun i => Nat.lt_succ_iff.1 (ZMod.val_lt i)
  -- a side of the part and the closing segment
  have mixed : ∀ i j : ZMod (k + 1), ∀ x, i.val < k → j.val = k → x ∈ side (arc v s k) i →
      x ∈ side (arc v s k) j → (j = i + 1 ∧ x = arc v s k j) ∨ (i = j + 1 ∧ x = arc v s k i) := by
    intro i j x hi hj hxi hxj
    rw [arc_side v s hi] at hxi
    rw [arc_last v s hj] at hxj
    rcases closing h hk hS hi hxj hxi with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right
      refine ⟨?_, by rw [e2]; simp [arc, e1]⟩
      rw [succ_last hj]; exact (ZMod.val_eq_zero i).1 e1
    · left
      refine ⟨ZMod.val_injective _ ?_, by rw [e2]; simp [arc, hj]⟩
      rw [succ_val hi, hj, e1]
  refine ⟨by omega, ?_, ?_⟩
  · intro i j e
    apply ZMod.val_injective
    have := hle i; have := hle j
    exact cast_inj (n := n) (by omega) (by omega) (add_left_cancel (h.inj e))
  · intro i j x hij hxi hxj
    have hij' : i.val ≠ j.val := fun e => hij (ZMod.val_injective _ e)
    rcases lt_or_eq_of_le (hle i) with hi | hi <;> rcases lt_or_eq_of_le (hle j) with hj | hj
    · have a1 := hxi; have a2 := hxj
      rw [arc_side v s hi] at a1
      rw [arc_side v s hj] at a2
      rcases h.meet _ _ x (fun e => hij' (cast_inj (n := n) (by omega) (by omega) (add_left_cancel e))) a1 a2 with
        ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        refine ⟨ZMod.val_injective _ ?_, e2⟩
        rw [succ_val hi]
        exact cast_inj (n := n) (by omega) (by omega) (by push_cast; linear_combination e1)
      · right
        refine ⟨ZMod.val_injective _ ?_, e2⟩
        rw [succ_val hj]
        exact cast_inj (n := n) (by omega) (by omega) (by push_cast; linear_combination e1)
    · exact mixed i j x hi hj hxi hxj
    · exact (mixed j i x hj hi hxj hxi).symm
    · exact absurd (hi.trans hj.symm) hij'

/-- What the induction needs about the two parts. -/
theorem split {v : ZMod n → Pt} (h : IsSimple v) {s : ZMod n} {k : ℕ} (h2 : 2 ≤ k) (hk : k + 2 ≤ n)
    (hS : openSegment ℝ (v s) (v (s + (k : ZMod n))) ⊆ inside v) :
    IsSimple (arc v s k) ∧ IsSimple (arc v (s + (k : ZMod n)) (n - k)) ∧
      poly (arc v s k) ∪ poly (arc v (s + (k : ZMod n)) (n - k)) =
        segment ℝ (v s) (v (s + (k : ZMod n))) ∪ poly v ∧
      Disjoint (inside (arc v s k)) (inside (arc v (s + (k : ZMod n)) (n - k))) ∧
      inside v \ segment ℝ (v s) (v (s + (k : ZMod n))) =
        inside (arc v s k) ∪ inside (arc v (s + (k : ZMod n)) (n - k)) ∧
      Disjoint (inside (arc v s k)) (poly (arc v (s + (k : ZMod n)) (n - k))) ∧
      Disjoint (inside (arc v (s + (k : ZMod n)) (n - k))) (poly (arc v s k)) := by
  have := h.neZero
  have hS' : Disjoint (openSegment ℝ (v s) (v (s + (k : ZMod n)))) (poly v) :=
    disjoint_left.2 fun x hx => (hS hx).1
  have back : s + (k : ZMod n) + ((n - k : ℕ) : ZMod n) = s := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have a1 := arc_simple h h2 (by omega) hS'
  have a2 : IsSimple (arc v (s + (k : ZMod n)) (n - k)) := by
    refine arc_simple h (by omega) (by omega) ?_
    rw [back, openSegment_symm]; exact hS'
  have p1 := poly_arc v s k
  have p2 := poly_arc v (s + (k : ZMod n)) (n - k)
  rw [back, segment_symm] at p2
  have hP : poly v = part v s k ∪ part v (s + (k : ZMod n)) (n - k) := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have hlt := ZMod.val_lt (i - s)
      have e : s + (((i - s).val : ℕ) : ZMod n) = i := by rw [ZMod.natCast_zmod_val]; ring
      by_cases hc : (i - s).val < k
      · exact Or.inl ⟨_, hc, by rw [e]; exact hi⟩
      · refine Or.inr ⟨(i - s).val - k, by omega, ?_⟩
        rw [Nat.cast_sub (by omega), show s + (k : ZMod n) + (((i - s).val : ZMod n) - (k : ZMod n)) =
          s + ((i - s).val : ZMod n) by ring, e]
        exact hi
    · rintro x (⟨j, -, hx⟩ | ⟨j, -, hx⟩) <;> exact side_sub v _ hx
  have hQ : part v s k ∩ part v (s + (k : ZMod n)) (n - k) ⊆ segment ℝ (v s) (v (s + (k : ZMod n))) := by
    rintro x ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩
    have ne : s + (a : ZMod n) ≠ s + (k : ZMod n) + (b : ZMod n) := by
      intro e
      have := cast_inj (n := n) (a := a) (b := k + b) (by omega) (by omega)
        (by push_cast; linear_combination e)
      omega
    rcases h.meet _ _ x ne hxa hxb with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := cast_inj (n := n) (a := k + b) (b := a + 1) (by omega) (by omega)
        (by push_cast; linear_combination e1)
      obtain rfl : b = 0 := by omega
      rw [e2]; simpa using right_mem_segment ℝ (v s) (v (s + (k : ZMod n)))
    · by_cases hc : k + b + 1 < n
      · have := cast_inj (n := n) (a := a) (b := k + b + 1) (by omega) hc
          (by push_cast; linear_combination e1)
        omega
      · have hz : ((k + b + 1 : ℕ) : ZMod n) = 0 := by
          rw [show k + b + 1 = n by omega]; exact ZMod.natCast_self n
        push_cast at hz
        have : s + (a : ZMod n) = s := by linear_combination e1 + hz
        rw [e2, this]; exact left_mem_segment ℝ _ _
  have hSP : segment ℝ (v s) (v (s + (k : ZMod n))) ⊆ poly v ∪ inside v := by
    rw [← insert_endpoints_openSegment]
    rintro x (rfl | rfl | hx)
    · exact Or.inl (corner_mem v _)
    · exact Or.inl (corner_mem v _)
    · exact Or.inr (hS hx)
  have hm : (segment ℝ (v s) (v (s + (k : ZMod n))) ∩ inside v).Nonempty := by
    have : (1 / 2 : ℝ) • v s + (1 / 2 : ℝ) • v (s + (k : ZMod n)) ∈
        openSegment ℝ (v s) (v (s + (k : ZMod n))) := ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
    exact ⟨_, openSegment_subset_segment ℝ _ _ this, hS this⟩
  -- the corner after `v s` lies on the first part only
  have hb : (part v s k \ (segment ℝ (v s) (v (s + (k : ZMod n))) ∪
      part v (s + (k : ZMod n)) (n - k))).Nonempty := by
    have c1 : v (s + 1) ∈ part v s k := ⟨0, by omega, by simpa using right_mem v s⟩
    have c2 : v (s + 1) ∉ segment ℝ (v s) (v (s + (k : ZMod n))) := by
      intro e
      have hx' : v (s + 1) ∈ side v (s + ((0 : ℕ) : ZMod n)) := by simpa using right_mem v s
      rcases closing h (by omega) hS' (by omega) e hx' with ⟨-, e2⟩ | ⟨e2, -⟩
      · exact succ_ne h.three_le s (h.inj e2)
      · omega
    exact ⟨_, c1, fun e => e.elim c2 fun e => c2 (hQ ⟨c1, e⟩)⟩
  obtain ⟨d1, d2⟩ := divide h a1 a2 hP p1 p2 hSP hQ hm hb
  refine ⟨a1, a2, ?_, d1, d2, (half h a1 hP p1 p2 hSP hQ).2,
    (half h a2 (by rw [hP, union_comm]) p2 p1 hSP (by rwa [inter_comm])).2⟩
  rw [p1, p2, hP]
  ext x; simp only [mem_union]; tauto

/-! ### Step 5. The triangles -/

lemma tri_eq {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) : convexHull ℝ {b, a, c} = tri b a c := by
  apply subset_antisymm
  · refine convexHull_min ?_ ?_
    · rintro x (rfl | rfl | rfl)
      · simp [tri, hgt, cs_b hd, cr_b hd]
      · simp [tri, hgt, cs_a hd, cr_a hd]
      · simp [tri, hgt, cs_c hd, cr_c hd]
    · rintro p ⟨p1, p2, p3⟩ q ⟨q1, q2, q3⟩ x y hx hy hxy
      refine ⟨?_, ?_, ?_⟩
      · rw [cs_comb _ _ _ _ _ hxy]; exact convex_Ici (0 : ℝ) p1 q1 hx hy hxy
      · rw [cr_comb _ _ _ _ _ hxy]; exact convex_Ici (0 : ℝ) p2 q2 hx hy hxy
      · rw [hgt_comb _ _ _ _ _ hxy]; exact convex_Ici (0 : ℝ) p3 q3 hx hy hxy
  · rintro z ⟨h1, h2, h3⟩
    have key := (convex_convexHull ℝ ({b, a, c} : Set Pt)).sum_mem (t := Finset.univ)
      (w := ![hgt b a c z, cs b a c z, cr b a c z]) (z := ![b, a, c])
      (by intro i _; fin_cases i <;> simpa) (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hgt]; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
    convert key using 1
    conv_lhs => rw [coord hd z]
    simp only [hgt]; module

lemma tri_interior {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) :
    (interior (convexHull ℝ ({b, a, c} : Set Pt))).Nonempty := by
  have hop : IsOpen {z | 0 < cs b a c z ∧ 0 < cr b a c z ∧ 0 < hgt b a c z} :=
    (isOpen_lt continuous_const (cs_cont b a c)).and
      ((isOpen_lt continuous_const (cr_cont b a c)).and (isOpen_lt continuous_const (hgt_cont b a c)))
  refine ⟨b + (1 / 3 : ℝ) • (a - b) + (1 / 3 : ℝ) • (c - b), interior_maximal ?_ hop ?_⟩
  · rw [tri_eq hd]; exact fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  · simp only [mem_ofPred_eq, hgt, cs_eq hd, cr_eq hd]; norm_num

lemma not_collinear {b a c : Pt} (hd : det (a - b) (c - b) ≠ 0) :
    ¬ Collinear ℝ ({b, a, c} : Set Pt) := by
  intro hcol
  rw [collinear_iff_of_mem (p₀ := b) (by simp)] at hcol
  obtain ⟨w, hw⟩ := hcol
  obtain ⟨x, hx⟩ := hw a (by simp)
  obtain ⟨y, hy⟩ := hw c (by simp)
  apply hd
  rw [hx, hy]; simp [det]; ring

/-- The diagonals `D` and the triangles `T` (given by their sets of corners) divide `v`. -/
structure Cut (v : ZMod n → Pt) (D : Finset (Sym2 Pt)) (T : Finset (Finset Pt)) : Prop where
  cardD : D.card = n - 3
  cardT : T.card = n - 2
  diag : ∀ p q, s(p, q) ∈ D → IsDiagonal v p q
  cross : ∀ p q p' q', s(p, q) ∈ D → s(p', q') ∈ D → s(p, q) ≠ s(p', q') →
    ∀ x ∈ segment ℝ p q ∩ segment ℝ p' q', (x = p ∨ x = q) ∧ (x = p' ∨ x = q')
  triangle : ∀ t ∈ T, (t : Set Pt) ⊆ range v ∧
    ∃ b a c, (t : Set Pt) = {b, a, c} ∧ det (a - b) (c - b) ≠ 0
  sides : ∀ t ∈ T, ∀ p ∈ t, ∀ q ∈ t, p ≠ q → s(p, q) ∈ D ∨ ∃ i, s(p, q) = s(v i, v (i + 1))
  disj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
    Disjoint (interior (convexHull ℝ (t : Set Pt))) (interior (convexHull ℝ (t' : Set Pt)))
  union : ⋃ t ∈ T, convexHull ℝ (t : Set Pt) = poly v ∪ inside v

/-- The triangle itself: `n = 3`. -/
theorem cut_three {v : ZMod 3 → Pt} (h : IsSimple v) : ∃ D T, Cut v D T := by
  classical
  have c21 : (2 : ZMod 3) + 1 = 0 := by decide
  have hd : det (v 2 - v 1) (v 0 - v 1) ≠ 0 := by
    refine (corner_shape h 1).resolve_right fun hb => ?_
    have : v 1 ∈ side v 2 := by
      have e : side v 2 = segment ℝ (v 0) (v 2) := by rw [side, c21, segment_symm]
      rw [e]; exact openSegment_subset_segment ℝ _ _ hb
    rcases corner_side h this with e | e <;> exact absurd e (by decide)
  -- the three sides are the sides of the triangle
  have hac : ∀ z, z ∈ segment ℝ (v 2) (v 0) ↔ z ∈ tri (v 1) (v 2) (v 0) ∧ hgt (v 1) (v 2) (v 0) z = 0 := by
    intro z
    constructor
    · rintro ⟨x, y, hx, hy, hxy, rfl⟩
      simp only [tri, mem_ofPred_eq, hgt_comb _ _ _ _ _ hxy, cs_comb _ _ _ _ _ hxy, cr_comb _ _ _ _ _ hxy]
      simp only [hgt, cs_a hd, cr_a hd, cs_c hd, cr_c hd]
      refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      simp only [hgt] at h3
      refine ⟨_, _, h1, h2, by linarith, ?_⟩
      conv_rhs => rw [coord hd z]
      have : cs (v 1) (v 2) (v 0) z = 1 - cr (v 1) (v 2) (v 0) z := by linarith
      rw [this]; module
  have hpoly : ∀ z, z ∈ poly v ↔ z ∈ tri (v 1) (v 2) (v 0) ∧ (cs (v 1) (v 2) (v 0) z = 0 ∨
      cr (v 1) (v 2) (v 0) z = 0 ∨ hgt (v 1) (v 2) (v 0) z = 0) := by
    intro z
    have e0 : side v 0 = segment ℝ (v 1) (v 0) := by rw [side, segment_symm]; rfl
    have e1 : side v 1 = segment ℝ (v 1) (v 2) := rfl
    have e2 : side v 2 = segment ℝ (v 2) (v 0) := by rw [side, c21]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      have : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2) i
      rcases this with rfl | rfl | rfl
      · rw [e0, mem_bc hd] at hi
        exact ⟨⟨hi.1.ge, hi.2.1, by simp only [hgt]; linarith [hi.1, hi.2.2]⟩, Or.inl hi.1⟩
      · rw [e1, mem_ba hd] at hi
        exact ⟨⟨hi.2.1, hi.1.ge, by simp only [hgt]; linarith [hi.1, hi.2.2]⟩, Or.inr (Or.inl hi.1)⟩
      · rw [e2, hac] at hi; exact ⟨hi.1, Or.inr (Or.inr hi.2)⟩
    · rintro ⟨hz, e | e | e⟩
      · refine side_sub v 0 (e0 ▸ (mem_bc hd).2 ⟨e, hz.2.1, ?_⟩)
        have := hz.2.2; simp only [hgt] at this; linarith
      · refine side_sub v 1 (e1 ▸ (mem_ba hd).2 ⟨e, hz.1, ?_⟩)
        have := hz.2.2; simp only [hgt] at this; linarith
      · exact side_sub v 2 (e2 ▸ (hac z).2 ⟨hz, e⟩)
  -- the open triangle is connected and bounded, and its boundary lies on the polygon
  set O : Set Pt := {z | 0 < cs (v 1) (v 2) (v 0) z ∧ 0 < cr (v 1) (v 2) (v 0) z ∧
    0 < hgt (v 1) (v 2) (v 0) z} with hO
  have hsplit : ∀ z ∈ tri (v 1) (v 2) (v 0), z ∈ O ∨ z ∈ poly v := by
    rintro z ⟨h1, h2, h3⟩
    rcases eq_or_lt_of_le h1 with e1 | e1
    · exact Or.inr ((hpoly z).2 ⟨⟨h1, h2, h3⟩, Or.inl e1.symm⟩)
    rcases eq_or_lt_of_le h2 with e2 | e2
    · exact Or.inr ((hpoly z).2 ⟨⟨h1, h2, h3⟩, Or.inr (Or.inl e2.symm)⟩)
    rcases eq_or_lt_of_le h3 with e3 | e3
    · exact Or.inr ((hpoly z).2 ⟨⟨h1, h2, h3⟩, Or.inr (Or.inr e3.symm)⟩)
    · exact Or.inl ⟨e1, e2, e3⟩
  have hOt : O ⊆ tri (v 1) (v 2) (v 0) := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hOd : O ⊆ (poly v)ᶜ := by
    intro z hz hz'
    rcases ((hpoly z).1 hz').2 with e | e | e
    · exact hz.1.ne' e
    · exact hz.2.1.ne' e
    · exact hz.2.2.ne' e
  have hOo : IsOpen O := (isOpen_lt continuous_const (cs_cont _ _ _)).and
    ((isOpen_lt continuous_const (cr_cont _ _ _)).and (isOpen_lt continuous_const (hgt_cont _ _ _)))
  have htc : IsClosed (tri (v 1) (v 2) (v 0)) := (isClosed_le continuous_const (cs_cont _ _ _)).inter
    ((isClosed_le continuous_const (cr_cont _ _ _)).inter (isClosed_le continuous_const (hgt_cont _ _ _)))
  have clO : closure O ∩ (poly v)ᶜ ⊆ O := by
    rintro z ⟨h1, h2⟩
    exact (hsplit z (closure_minimal hOt htc h1)).resolve_right h2
  have hw : v 1 + (1 / 3 : ℝ) • (v 2 - v 1) + (1 / 3 : ℝ) • (v 0 - v 1) ∈ O := by
    simp only [hO, mem_ofPred_eq, hgt, cs_eq hd, cr_eq hd]; norm_num
  have hbt : IsBounded (tri (v 1) (v 2) (v 0)) := by
    rw [← tri_eq hd, isBounded_convexHull]; exact (toFinite _).isBounded
  have hin : inside v = O := by
    have hOI : O ⊆ inside v := by
      intro z hz
      refine ⟨hOd hz, hbt.subset (Subset.trans ?_ hOt)⟩
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hOo
        ⟨z, mem_connectedComponentIn (hOd hz), hz⟩ ?_
      exact fun y hy => clO ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩
    refine subset_antisymm ?_ hOI
    refine (comps_conn (inside_mem_comps h)).subset_of_closure_inter_subset hOo ⟨_, hOI hw, hw⟩ ?_
    exact fun y hy => clO ⟨hy.1, hy.2.1⟩
  refine ⟨∅, {{v 1, v 2, v 0}}, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain rfl := Finset.mem_singleton.1 ht
    refine ⟨?_, v 1, v 2, v 0, by simp, hd⟩
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_range_self _
  · intro t ht p hp q hq hpq
    obtain rfl := Finset.mem_singleton.1 ht
    right
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    have e12 : s(v 1, v 2) = s(v 1, v (1 + 1)) := rfl
    have e20 : s(v 2, v 0) = s(v 2, v (2 + 1)) := by rw [c21]
    have e01 : s(v 0, v 1) = s(v 0, v (0 + 1)) := rfl
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨1, e12⟩
    · exact ⟨0, Sym2.eq_swap.trans e01⟩
    · exact ⟨1, Sym2.eq_swap.trans e12⟩
    · exact absurd rfl hpq
    · exact ⟨2, e20⟩
    · exact ⟨0, e01⟩
    · exact ⟨2, Sym2.eq_swap.trans e20⟩
    · exact absurd rfl hpq
  · intro t ht t' ht' hne
    exact absurd ((Finset.mem_singleton.1 ht).trans (Finset.mem_singleton.1 ht').symm) hne
  · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, Finset.coe_insert, Finset.coe_singleton]
    rw [tri_eq hd, hin]
    ext z
    exact ⟨fun hz => (hsplit z hz).symm, fun hz => hz.elim (fun e => ((hpoly z).1 e).1) fun e => hOt e⟩

/-- The open triangles of a division lie inside. -/
lemma Cut.interior_sub {v : ZMod n → Pt} (h : IsSimple v) {D T} (hc : Cut v D T) {t} (ht : t ∈ T) :
    interior (convexHull ℝ (t : Set Pt)) ⊆ inside v := by
  have hsub : convexHull ℝ (t : Set Pt) ⊆ poly v ∪ inside v := by
    rw [← hc.union]; exact subset_biUnion_of_mem (u := fun t : Finset Pt => convexHull ℝ (t : Set Pt)) ht
  intro z hz
  refine (hsub (interior_subset hz)).resolve_left fun hzP => ?_
  have : z ∈ frontier (outside v) := by rw [(polygon h).2.2.2.2.2]; exact hzP
  obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 this.1 _ isOpen_interior hz
  exact (hsub (interior_subset y1)).elim y2.1 fun e => y2.2 e.2

/-- Two divided parts give a division of the whole. -/
theorem merge {n₁ n₂ : ℕ} {v : ZMod n → Pt} {u₁ : ZMod n₁ → Pt} {u₂ : ZMod n₂ → Pt} {p q : Pt}
    (h₁ : IsSimple u₁) (h₂ : IsSimple u₂) (hn : n₁ + n₂ = n + 2)
    (hd : IsDiagonal v p q) (hP : poly u₁ ∪ poly u₂ = segment ℝ p q ∪ poly v)
    (s₁ : segment ℝ p q ⊆ poly u₁) (s₂ : segment ℝ p q ⊆ poly u₂)
    (dis : Disjoint (inside u₁) (inside u₂)) (hI : inside v \ segment ℝ p q = inside u₁ ∪ inside u₂)
    (d₁ : Disjoint (inside u₁) (poly u₂)) (d₂ : Disjoint (inside u₂) (poly u₁))
    (r₁ : range u₁ ⊆ range v) (r₂ : range u₂ ⊆ range v)
    (e₁ : ∀ i, s(u₁ i, u₁ (i + 1)) = s(p, q) ∨ ∃ k, s(u₁ i, u₁ (i + 1)) = s(v k, v (k + 1)))
    (e₂ : ∀ i, s(u₂ i, u₂ (i + 1)) = s(p, q) ∨ ∃ k, s(u₂ i, u₂ (i + 1)) = s(v k, v (k + 1)))
    {D₁ T₁ D₂ T₂} (c₁ : Cut u₁ D₁ T₁) (c₂ : Cut u₂ D₂ T₂) : ∃ D T, Cut v D T := by
  classical
  have i₁ : inside u₁ ⊆ inside v := fun x hx => (hI ▸ Or.inl hx : x ∈ inside v \ segment ℝ p q).1
  have i₂ : inside u₂ ⊆ inside v := fun x hx => (hI ▸ Or.inr hx : x ∈ inside v \ segment ℝ p q).1
  have mid : ∀ a b : Pt, ∃ m, m ∈ openSegment ℝ a b := fun a b =>
    ⟨_, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have D12 : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro e
    induction e using Sym2.ind with | _ a b => ?_
    intro h1 h2
    obtain ⟨m, hm⟩ := mid a b
    exact disjoint_left.1 dis ((c₁.diag a b h1).2.2.2 hm) ((c₂.diag a b h2).2.2.2 hm)
  obtain ⟨m, hm⟩ := mid p q
  have hmS := openSegment_subset_segment ℝ _ _ hm
  have pq1 : s(p, q) ∉ D₁ := fun h => ((c₁.diag p q h).2.2.2 hm).1 (s₁ hmS)
  have pq2 : s(p, q) ∉ D₂ := fun h => ((c₂.diag p q h).2.2.2 hm).1 (s₂ hmS)
  have pq : s(p, q) ∉ D₁ ∪ D₂ := by simp [pq1, pq2]
  have T12 : ∀ t ∈ T₁, ∀ t' ∈ T₂, Disjoint (interior (convexHull ℝ (t : Set Pt)))
      (interior (convexHull ℝ (t' : Set Pt))) := fun t ht t' ht' =>
    dis.mono (c₁.interior_sub h₁ ht) (c₂.interior_sub h₂ ht')
  have dT : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨-, b, a, c, e, hdet⟩ := c₁.triangle t h1
    obtain ⟨z, hz⟩ := tri_interior hdet
    rw [← e] at hz
    exact disjoint_left.1 (T12 t h1 t h2) hz hz
  have n1 := h₁.three_le
  have n2 := h₂.three_le
  -- a point of a diagonal of a part is an end or lies inside that part
  have ends : ∀ a b x : Pt, x ∈ segment ℝ a b → (x = a ∨ x = b) ∨ x ∈ openSegment ℝ a b := by
    intro a b x hx
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with e | e | e
    exacts [Or.inl (Or.inl e), Or.inl (Or.inr e), Or.inr e]
  have cor : ∀ {k : ℕ} {u : ZMod k → Pt} {a b x : Pt}, IsDiagonal u a b → (x = a ∨ x = b) → x ∈ poly u := by
    rintro k u a b x ⟨-, ⟨i, rfl⟩, ⟨j, rfl⟩, -⟩ (rfl | rfl) <;> exact corner_mem u _
  have X12 : ∀ a b a' b', s(a, b) ∈ D₁ → s(a', b') ∈ D₂ → ∀ x, x ∈ segment ℝ a b → x ∈ segment ℝ a' b' →
      (x = a ∨ x = b) ∧ (x = a' ∨ x = b') := by
    intro a b a' b' h1 h2 x hx hx'
    have k1 := c₁.diag _ _ h1
    have k2 := c₂.diag _ _ h2
    rcases ends _ _ _ hx with e | e <;> rcases ends _ _ _ hx' with e' | e'
    · exact ⟨e, e'⟩
    · exact absurd (cor k1 e) (disjoint_left.1 d₂ (k2.2.2.2 e'))
    · exact absurd (cor k2 e') (disjoint_left.1 d₁ (k1.2.2.2 e))
    · exact absurd (k2.2.2.2 e') (disjoint_left.1 dis (k1.2.2.2 e))
  have XS : ∀ a b, s(a, b) ∈ D₁ ∪ D₂ → ∀ x, x ∈ segment ℝ a b → x ∈ segment ℝ p q →
      (x = a ∨ x = b) ∧ (x = p ∨ x = q) := by
    intro a b h1 x hx hx'
    have hab : x = a ∨ x = b := by
      refine (ends _ _ _ hx).resolve_right fun e => ?_
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact ((c₁.diag _ _ h1).2.2.2 e).1 (s₁ hx')
      · exact ((c₂.diag _ _ h1).2.2.2 e).1 (s₂ hx')
    refine ⟨hab, (ends _ _ _ hx').resolve_right fun e => ?_⟩
    have : x ∈ range v := by
      rcases Finset.mem_union.1 h1 with h1 | h1
      · obtain ⟨-, g1, g2, -⟩ := c₁.diag _ _ h1
        rcases hab with rfl | rfl
        exacts [r₁ g1, r₁ g2]
      · obtain ⟨-, g1, g2, -⟩ := c₂.diag _ _ h1
        rcases hab with rfl | rfl
        exacts [r₂ g1, r₂ g2]
    obtain ⟨i, rfl⟩ := this
    exact (hd.2.2.2 e).1 (corner_mem v i)
  refine ⟨insert s(p, q) (D₁ ∪ D₂), T₁ ∪ T₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem pq, Finset.card_union_of_disjoint D12, c₁.cardD, c₂.cardD]; omega
  · rw [Finset.card_union_of_disjoint dT, c₁.cardT, c₂.cardT]; omega
  · intro a b hab
    rcases Finset.mem_insert.1 hab with e | e
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd
      · exact ⟨hd.1.symm, hd.2.2.1, hd.2.1, by rw [openSegment_symm]; exact hd.2.2.2⟩
    · rcases Finset.mem_union.1 e with e | e
      · obtain ⟨g1, g2, g3, g4⟩ := c₁.diag _ _ e
        exact ⟨g1, r₁ g2, r₁ g3, g4.trans i₁⟩
      · obtain ⟨g1, g2, g3, g4⟩ := c₂.diag _ _ e
        exact ⟨g1, r₂ g2, r₂ g3, g4.trans i₂⟩
  · have XS' : ∀ a b a' b', s(a, b) = s(p, q) → s(a', b') ∈ D₁ ∪ D₂ → ∀ x, x ∈ segment ℝ a b →
        x ∈ segment ℝ a' b' → (x = a ∨ x = b) ∧ (x = a' ∨ x = b') := by
      intro a b a' b' e h1 x hx hx'
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (XS _ _ h1 x hx' hx).symm
      · rw [segment_symm] at hx
        have := XS _ _ h1 x hx' hx
        exact ⟨this.2.symm, this.1⟩
    rintro a b a' b' h1 h2 hne x ⟨hx, hx'⟩
    rcases Finset.mem_insert.1 h1 with k1 | k1 <;> rcases Finset.mem_insert.1 h2 with k2 | k2
    · exact absurd (k1.trans k2.symm) hne
    · exact XS' _ _ _ _ k1 k2 x hx hx'
    · exact (XS' _ _ _ _ k2 k1 x hx' hx).symm
    · rcases Finset.mem_union.1 k1 with k1 | k1 <;> rcases Finset.mem_union.1 k2 with k2 | k2
      · exact c₁.cross _ _ _ _ k1 k2 hne x ⟨hx, hx'⟩
      · exact X12 _ _ _ _ k1 k2 x hx hx'
      · exact (X12 _ _ _ _ k2 k1 x hx' hx).symm
      · exact c₂.cross _ _ _ _ k1 k2 hne x ⟨hx, hx'⟩
  · intro t ht
    rcases Finset.mem_union.1 ht with e | e
    · exact ⟨(c₁.triangle t e).1.trans r₁, (c₁.triangle t e).2⟩
    · exact ⟨(c₂.triangle t e).1.trans r₂, (c₂.triangle t e).2⟩
  · intro t ht a ha b hb hab
    rcases Finset.mem_union.1 ht with e | e
    · rcases c₁.sides t e a ha b hb hab with g | ⟨i, g⟩
      · left; simp [g]
      · rcases e₁ i with g' | ⟨k, g'⟩
        · left; rw [g, g']; simp
        · exact Or.inr ⟨k, g.trans g'⟩
    · rcases c₂.sides t e a ha b hb hab with g | ⟨i, g⟩
      · left; simp [g]
      · rcases e₂ i with g' | ⟨k, g'⟩
        · left; rw [g, g']; simp
        · exact Or.inr ⟨k, g.trans g'⟩
  · intro t ht t' ht' hne
    rcases Finset.mem_union.1 ht with e | e <;> rcases Finset.mem_union.1 ht' with e' | e'
    · exact c₁.disj t e t' e' hne
    · exact T12 t e t' e'
    · exact (T12 t' e' t e).symm
    · exact c₂.disj t e t' e' hne
  · rw [Finset.set_biUnion_union, c₁.union, c₂.union, union_union_union_comm, hP, ← hI]
    ext x
    simp only [mem_union, Set.mem_sdiff]
    constructor
    · rintro ((e | e) | e)
      · by_cases hx : x ∈ openSegment ℝ p q
        · exact Or.inr (hd.2.2.2 hx)
        · left
          obtain ⟨-, ⟨i, rfl⟩, ⟨j, rfl⟩, -⟩ := hd
          rcases (ends _ _ _ e).resolve_right hx with rfl | rfl <;> exact corner_mem v _
      · exact Or.inl e
      · exact Or.inr e.1
    · rintro (e | e)
      · exact Or.inl (Or.inr e)
      · by_cases hx : x ∈ segment ℝ p q
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨e, hx⟩

lemma arc_ends {v : ZMod n → Pt} {s : ZMod n} {k : ℕ} (i : ZMod (k + 1)) :
    s(arc v s k i, arc v s k (i + 1)) = s(v s, v (s + (k : ZMod n))) ∨
      ∃ m, s(arc v s k i, arc v s k (i + 1)) = s(v m, v (m + 1)) := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (ZMod.val_lt i)) with e | e
  · refine Or.inr ⟨s + (i.val : ZMod n), ?_⟩
    simp only [arc, succ_val e, Nat.cast_add, Nat.cast_one, add_assoc]
  · left
    simp only [arc, succ_last e, e, ZMod.val_zero, Nat.cast_zero, add_zero]
    exact Sym2.eq_swap

/-- Part (b), by induction on the number of corners. -/
theorem exists_cut : ∀ n : ℕ, ∀ v : ZMod n → Pt, IsSimple v → ∃ D T, Cut v D T := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro v h
  have := h.neZero
  rcases Nat.lt_or_ge n 4 with hn | hn
  · obtain rfl : n = 3 := by have := h.three_le; omega
    exact cut_three h
  obtain ⟨s, j, hd⟩ := exists_diagonal h hn
  -- the ends are not neighbours
  obtain ⟨k, hk, rfl⟩ : ∃ k < n, j = s + (k : ZMod n) :=
    ⟨(j - s).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
  obtain ⟨m, hm⟩ : ∃ m, m ∈ openSegment ℝ (v s) (v (s + (k : ZMod n))) :=
    ⟨_, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have k0 : k ≠ 0 := by rintro rfl; exact hd.1 (by simp)
  have k1 : k ≠ 1 := by
    rintro rfl
    refine (hd.2.2.2 hm).1 (side_sub v s ?_)
    have := openSegment_subset_segment ℝ _ _ hm
    simpa [side] using this
  have k2 : k + 1 ≠ n := by
    intro e
    have e' : s + (k : ZMod n) + 1 = s := by
      have : ((k + 1 : ℕ) : ZMod n) = 0 := by rw [e]; exact ZMod.natCast_self n
      push_cast at this; linear_combination this
    refine (hd.2.2.2 hm).1 (side_sub v (s + (k : ZMod n)) ?_)
    rw [side, e', segment_symm]; exact openSegment_subset_segment ℝ _ _ hm
  obtain ⟨a1, a2, hP, dis, hI, d1, d2⟩ := split h (s := s) (k := k) (by omega) (by omega) hd.2.2.2
  obtain ⟨D₁, T₁, c₁⟩ := ih (k + 1) (by omega) _ a1
  obtain ⟨D₂, T₂, c₂⟩ := ih (n - k + 1) (by omega) _ a2
  have back : s + (k : ZMod n) + ((n - k : ℕ) : ZMod n) = s := by
    rw [Nat.cast_sub hk.le, ZMod.natCast_self]; ring
  refine merge a1 a2 (by omega) hd hP ?_ ?_ dis hI d1 d2 ?_ ?_ (fun i => arc_ends i) ?_ c₁ c₂
  · rw [poly_arc]; exact subset_union_left
  · rw [poly_arc, back, segment_symm]; exact subset_union_left
  · rintro x ⟨i, rfl⟩; exact mem_range_self _
  · rintro x ⟨i, rfl⟩; exact mem_range_self _
  · intro i
    have := arc_ends (v := v) (s := s + (k : ZMod n)) (k := n - k) i
    rw [back] at this
    exact this.imp_left fun e => e.trans Sym2.eq_swap

/-- **top.second-proofs.triangulation.proof**: (a) a simple polygon with `n ≥ 4` corners has a
diagonal; (b) `n - 3` diagonals, any two of which meet at most in a common end, divide the polygon
with its inside into `n - 2` closed triangles. A triangle is given by its set `t` of three corners,
which are corners of the polygon and do not lie on a line; its sides are sides of the polygon or
among the diagonals; the interiors are disjoint, and the union is the polygon with its inside. -/
theorem triangulation {v : ZMod n → Pt} (h : IsSimple v) :
    (4 ≤ n → ∃ p q, IsDiagonal v p q) ∧
    ∃ (D : Finset (Sym2 Pt)) (T : Finset (Finset Pt)),
      D.card = n - 3 ∧ (∀ p q, s(p, q) ∈ D → IsDiagonal v p q) ∧
      (∀ p q p' q', s(p, q) ∈ D → s(p', q') ∈ D → s(p, q) ≠ s(p', q') →
        ∀ x ∈ segment ℝ p q ∩ segment ℝ p' q', (x = p ∨ x = q) ∧ (x = p' ∨ x = q')) ∧
      T.card = n - 2 ∧
      (∀ t ∈ T, t.card = 3 ∧ ¬ Collinear ℝ (t : Set Pt) ∧ (t : Set Pt) ⊆ range v ∧
        ∀ p ∈ t, ∀ q ∈ t, p ≠ q → s(p, q) ∈ D ∨ ∃ i, s(p, q) = s(v i, v (i + 1))) ∧
      (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
        Disjoint (interior (convexHull ℝ (t : Set Pt))) (interior (convexHull ℝ (t' : Set Pt)))) ∧
      ⋃ t ∈ T, convexHull ℝ (t : Set Pt) = poly v ∪ inside v := by
  classical
  refine ⟨fun hn => ?_, ?_⟩
  · obtain ⟨i, j, hd⟩ := exists_diagonal h hn; exact ⟨_, _, hd⟩
  obtain ⟨D, T, c⟩ := exists_cut n v h
  refine ⟨D, T, c.cardD, c.diag, c.cross, c.cardT, fun t ht => ?_, c.disj, c.union⟩
  obtain ⟨hr, b, a, e, ht', hdet⟩ := c.triangle t ht
  refine ⟨?_, ht' ▸ not_collinear hdet, hr, c.sides t ht⟩
  have : t = {b, a, e} := by
    apply Finset.coe_injective; rw [ht']; simp
  rw [this, Finset.card_eq_three]
  refine ⟨b, a, e, ?_, ?_, ?_, rfl⟩
  · rintro rfl; simp [det] at hdet
  · rintro rfl; simp [det] at hdet
  · rintro rfl; apply hdet; simp only [det]; ring

end Arche.Lessons.SecondProofs.Triangulation
