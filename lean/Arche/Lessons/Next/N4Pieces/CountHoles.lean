import Arche.Lessons.Next.N4Pieces.Building
import Arche.Lessons.Next.N4Pieces.Holes
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Category.TopCat.Basic

/-!
Six figures told apart by the points that one may remove without cutting them: three intervals, the
letters Y and X with arbitrary segments in the plane, and the circle. Two points cut the circle, but
not the plane.
-/

namespace Arche.Lessons.Next.N4Pieces.CountHoles
open Set
open Arche.Lessons.Next.N4Pieces.Intervals
open Arche.Lessons.Next.N4Pieces.Holes (Space)

/-- A point is harmless if the space without it is connected. -/
def Harmless {X : Type*} [TopologicalSpace X] (x : X) : Prop := OnePiece ({x}ᶜ : Set X)

section Removing
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem onePiece_congr (h : X ≃ₜ Y) (hX : OnePiece X) : OnePiece Y := by
  rw [onePiece_univ] at *
  simpa [image_univ, h.surjective.range_eq] using hX.image h h.continuous.continuousOn

/-- Step 1. A homeomorphism restricts to a homeomorphism of the spaces without the points of `R` and
without their images. -/
theorem restrict (h : X ≃ₜ Y) (R : Set X) :
    OnePiece (Rᶜ : Set X) ↔ OnePiece ((h '' R)ᶜ : Set Y) := by
  have e : (Rᶜ : Set X) ≃ₜ ((h '' R)ᶜ : Set Y) :=
    (h.image Rᶜ).trans (Homeomorph.setCongr (image_compl_eq h.bijective))
  exact ⟨onePiece_congr e, onePiece_congr e.symm⟩

/-- Step 1, part (a). -/
theorem harmless_iff (h : X ≃ₜ Y) (x : X) : Harmless x ↔ Harmless (h x) := by
  rw [Harmless, Harmless, restrict h, image_singleton]

/-- Step 2. Homeomorphic spaces have equally many harmless points. -/
theorem same_number (h : X ≃ₜ Y) : {x : X | Harmless x}.encard = {y : Y | Harmless y}.encard := by
  have : h '' {x : X | Harmless x} = {y | Harmless y} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (harmless_iff h x).mp hx
    · intro hy
      exact ⟨h.symm y, (harmless_iff h _).mpr (by simpa using hy), h.apply_symm_apply y⟩
  rw [← this, h.injective.encard_image]

/-- Points removed from a subspace `S` are points removed from the set `S`. -/
theorem remove (S : Set X) (R : Set S) :
    OnePiece (Rᶜ : Set S) ↔ OnePiece (S \ (Subtype.val '' R) : Set X) := by
  have : S \ (Subtype.val '' R) = Subtype.val '' (Rᶜ : Set S) := by
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
  rw [onePiece_iff, onePiece_iff, this, IsConnected, IsConnected, image_nonempty,
    Topology.IsInducing.subtypeVal.isPreconnected_image]

theorem harmless_sub {S : Set X} (x : S) : Harmless x ↔ OnePiece (S \ {x.1} : Set X) := by
  rw [Harmless, remove, image_singleton]

/-- Two closed sets cover `S` and meet, within `S`, only in points of `R`. If each contains a point
of `S` outside `R`, then `S` without `R` is the union of two disjoint nonempty open subsets, namely
the parts outside the one and outside the other. -/
theorem cut {S R F G : Set X} (hF : IsClosed F) (hG : IsClosed G) (hS : S ⊆ F ∪ G)
    (hFG : ∀ z ∈ S, z ∈ F → z ∈ G → z ∈ R) {a b : X} (ha : a ∈ S) (haR : a ∉ R) (haF : a ∈ F)
    (hb : b ∈ S) (hbR : b ∉ R) (hbG : b ∈ G) : ¬ OnePiece (S \ R : Set X) := fun h => h.2
  ⟨{z | (z : X) ∈ Gᶜ}, {z | (z : X) ∈ Fᶜ},
    { openU := hG.isOpen_compl.preimage continuous_subtypeVal
      openV := hF.isOpen_compl.preimage continuous_subtypeVal
      left := ⟨⟨a, ha, haR⟩, fun h => haR (hFG a ha haF h)⟩
      right := ⟨⟨b, hb, hbR⟩, fun h => hbR (hFG b hb h hbG)⟩
      apart := disjoint_left.mpr fun z h1 h2 => (hS z.2.1).elim h2 h1
      cover := eq_univ_of_forall fun z => by
        by_contra h
        simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_not] at h
        exact z.2.2 (hFG z z.2.1 h.2 h.1) }⟩

end Removing

/-! ### Intervals -/

section Line

/-- Step 2. An inner point of a set of numbers is not harmless. -/
theorem inner_point {S : Set ℝ} (x : S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hax : a < x)
    (hxb : (x : ℝ) < b) : ¬ Harmless x := fun h =>
  ((intervals.1 (S \ {x.1}) ⟨a, ha, hax.ne⟩).mp ((harmless_sub x).mp h) a b x ⟨ha, hax.ne⟩
    ⟨hb, hxb.ne'⟩ hax hxb).2 rfl

theorem open_interval : {x : Ioo (0 : ℝ) 1 | Harmless x}.encard = 0 := by
  rw [encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨x, h0, h1⟩
  exact inner_point (S := Ioo 0 1) _ (a := x / 2) (b := (x + 1) / 2) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by dsimp only; linarith) (by dsimp only; linarith)

theorem half_open_interval : {x : Ico (0 : ℝ) 1 | Harmless x}.encard = 1 := by
  have : {x : Ico (0 : ℝ) 1 | Harmless x} = {⟨0, by norm_num⟩} := by
    ext ⟨x, h0, h1⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro h
      by_contra hx
      have : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx)
      exact inner_point (S := Ico 0 1) _ (a := 0) (b := (x + 1) / 2) ⟨le_rfl, one_pos⟩
        ⟨by linarith, by linarith⟩ this (by dsimp only; linarith) h
    · rintro rfl
      rw [harmless_sub, Ico_sdiff_left]
      exact (intervals.2.2.1 0 1).1 (nonempty_Ioo.mpr one_pos)
  rw [this, encard_singleton]

theorem closed_interval : {x : Icc (0 : ℝ) 1 | Harmless x}.encard = 2 := by
  have : {x : Icc (0 : ℝ) 1 | Harmless x} = {⟨0, by norm_num⟩, ⟨1, by norm_num⟩} := by
    ext ⟨x, h0, h1⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro h
      by_contra! hx
      exact inner_point _ (a := 0) (b := 1) (by norm_num) (by norm_num)
        (lt_of_le_of_ne h0 hx.1.symm) (lt_of_le_of_ne h1 hx.2) h
    · rintro (rfl | rfl)
      · rw [harmless_sub, Icc_sdiff_left]
        exact (intervals.2.2.1 0 1).2.1 (nonempty_Ioc.mpr one_pos)
      · rw [harmless_sub, Icc_sdiff_right]
        exact (intervals.2.2.1 0 1).2.2.1 (nonempty_Ico.mpr one_pos)
  rw [this, encard_pair (by simp)]

end Line

/-! ### Segments with one common end -/

section Star
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {c : E} {e : ι → E}

/-- Proper segments from `c` to the points `e i` that have, two by two, only `c` in
common. For three
segments the union is a letter Y, for four a letter X. -/
structure Star (c : E) (e : ι → E) : Prop where
  proper : ∀ i, e i ≠ c
  meet : ∀ i j, i ≠ j → segment ℝ c (e i) ∩ segment ℝ c (e j) = {c}

/-- The union of the segments. -/
def figure (c : E) (e : ι → E) : Set E := ⋃ i, segment ℝ c (e i)

/-- The point that divides the segment from `c` to `d` in the ratio `θ`. -/
def pos (c d : E) (θ : ℝ) : E := c + θ • (d - c)

theorem pos_cont (c d : E) : Continuous (pos c d) := by
  unfold pos
  fun_prop

theorem pos_inj {d : E} (h : d ≠ c) : Function.Injective (pos c d) := fun _ _ hst =>
  smul_left_injective ℝ (sub_ne_zero.mpr h) (add_left_cancel hst)

@[simp] theorem pos_zero (c d : E) : pos c d 0 = c := by simp [pos]
@[simp] theorem pos_one (c d : E) : pos c d 1 = d := by simp [pos]

theorem arm (c d : E) : segment ℝ c d = pos c d '' Icc 0 1 := segment_eq_image' ℝ c d

theorem part_closed (c d : E) (s t : ℝ) : IsClosed (pos c d '' Icc s t) :=
  (isCompact_Icc.image (pos_cont c d)).isClosed

theorem tip_only (h : Star c e) {i j : ι} (hij : i ≠ j) : e i ∉ segment ℝ c (e j) := fun hj =>
  h.proper i (by simpa using (h.meet i j hij).subset ⟨right_mem_segment ℝ c (e i), hj⟩)

theorem others_closed [Finite ι] (i : ι) : IsClosed (⋃ j ∈ {j | j ≠ i}, segment ℝ c (e j)) :=
  (toFinite _).isClosed_biUnion fun j _ => by
    rw [arm]
    exact part_closed ..

/-- Step 2. The common end is not harmless. -/
theorem centre [Finite ι] [Nontrivial ι] (h : Star c e) :
    ¬ OnePiece (figure c e \ {c} : Set E) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine cut (F := segment ℝ c (e i)) (G := ⋃ j ∈ {j | j ≠ i}, segment ℝ c (e j))
    (by rw [arm]; exact part_closed ..) (others_closed i) ?_ ?_
    (mem_iUnion.mpr ⟨i, right_mem_segment ..⟩) (h.proper i) (right_mem_segment ..)
    (mem_iUnion.mpr ⟨j, right_mem_segment ..⟩) (h.proper j)
    (mem_biUnion (x := j) hij.symm (right_mem_segment ..))
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hki : k = i
    · exact .inl (hki ▸ hk)
    · exact .inr (mem_biUnion (x := k) hki hk)
  · intro z _ h1 h2
    obtain ⟨k, hk, hz⟩ := mem_iUnion₂.mp h2
    exact (h.meet i k (Ne.symm hk)).subset ⟨h1, hz⟩

/-- Step 2. An inner point of a segment is not harmless: it separates the part of the segment beyond
it from the rest of the figure. -/
theorem inner_of_arm [Finite ι] (h : Star c e) (i : ι) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ¬ OnePiece (figure c e \ {pos c (e i) s} : Set E) := by
  have inj := pos_inj (h.proper i)
  refine cut (F := pos c (e i) '' Icc s 1)
    (G := pos c (e i) '' Icc 0 s ∪ ⋃ j ∈ {j | j ≠ i}, segment ℝ c (e j))
    (a := e i) (b := c) (part_closed ..) ((part_closed ..).union (others_closed i)) ?_ ?_
    (mem_iUnion.mpr ⟨i, right_mem_segment ..⟩) ?_ ⟨1, ⟨h1.le, le_rfl⟩, pos_one ..⟩
    (mem_iUnion.mpr ⟨i, left_mem_segment ..⟩) ?_ (.inl ⟨0, ⟨le_rfl, h0.le⟩, pos_zero ..⟩)
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    by_cases hki : k = i
    · subst hki
      rw [arm] at hk
      obtain ⟨θ, ⟨h2, h3⟩, rfl⟩ := hk
      rcases le_total θ s with h | h
      · exact .inr (.inl ⟨θ, ⟨h2, h⟩, rfl⟩)
      · exact .inl ⟨θ, ⟨h, h3⟩, rfl⟩
    · exact .inr (.inr (mem_biUnion (x := k) hki hk))
  · rintro _ _ ⟨θ, ⟨h2, h3⟩, rfl⟩ (⟨θ', ⟨h4, h5⟩, h6⟩ | h4)
    · have := inj h6
      rw [mem_singleton_iff, show θ = s by linarith]
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.mp h4
      have hc : pos c (e i) θ = c := (h.meet i k (Ne.symm hk)).subset
        ⟨by rw [arm]; exact ⟨θ, ⟨by linarith, h3⟩, rfl⟩, hz⟩
      have := inj (hc.trans (pos_zero c (e i)).symm)
      linarith
  · intro hh
    have := inj ((pos_one c (e i)).trans hh)
    linarith
  · intro hh
    have := inj ((pos_zero c (e i)).trans hh)
    linarith

/-- Step 2. A free end is harmless: without it the figure is still a union of segments with a common
point, one of them without its free end. -/
theorem free_end (h : Star c e) (i : ι) : OnePiece (figure c e \ {e i} : Set E) := by
  have : Nonempty ι := ⟨i⟩
  rw [figure, iUnion_sdiff]
  refine Building.union (p := c) (fun j => ?_) fun j => ⟨left_mem_segment .., (h.proper i).symm⟩
  by_cases hj : j = i
  · subst hj
    have : segment ℝ c (e j) \ {e j} = pos c (e j) '' Ico 0 1 := by
      rw [← Icc_sdiff_right, image_sdiff (pos_inj (h.proper j)), image_singleton, pos_one, arm]
    rw [this]
    exact image ((intervals.2.2.1 0 1).2.2.1 (nonempty_Ico.mpr one_pos)) (pos_cont ..).continuousOn
  · rw [sdiff_singleton_eq_self (tip_only h (Ne.symm hj)), arm]
    exact image ((intervals.2.2.1 0 1).2.2.2 (nonempty_Icc.mpr zero_le_one))
      (pos_cont ..).continuousOn

/-- Step 2. The harmless points are the free ends. -/
theorem star_harmless [Finite ι] [Nontrivial ι] (h : Star c e) :
    {x : figure c e | Harmless x} =
      range fun i => (⟨e i, mem_iUnion.mpr ⟨i, right_mem_segment ..⟩⟩ : figure c e) := by
  ext ⟨x, hx⟩
  rw [mem_ofPred_eq, harmless_sub]
  constructor
  · intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [arm] at hi
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hi
    rcases h0.eq_or_lt with rfl | h0
    · have hc : figure c e \ {pos c (e i) 0} = figure c e \ {c} := by rw [pos_zero]
      exact absurd ((onePiece_iff _).mpr (hc ▸ (onePiece_iff _).mp hh)) (centre h)
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨i, Subtype.ext (pos_one ..).symm⟩
    · exact absurd hh (inner_of_arm h i h0 h1)
  · rintro ⟨i, hi⟩
    rw [← hi]
    exact free_end h i

/-- Step 2. There are as many harmless points as segments. -/
theorem star_number [Finite ι] [Nontrivial ι] (h : Star c e) :
    {x : figure c e | Harmless x}.encard = ENat.card ι := by
  rw [star_harmless h, ← image_univ, Function.Injective.encard_image, encard_univ]
  intro i j hij
  by_contra hne
  exact tip_only h hne (by rw [Subtype.mk.inj hij]; exact right_mem_segment ..)

end Star

/-! ### The circle -/

section Circle
variable {c : Space 2} {r : ℝ}

/-- The point of the circle in the direction `θ`. -/
noncomputable def pt (c : Space 2) (r θ : ℝ) : Space 2 :=
  !₂[c 0 + r * Real.cos θ, c 1 + r * Real.sin θ]

theorem pt_cont (c : Space 2) (r : ℝ) : Continuous (pt c r) := by
  unfold pt
  fun_prop

theorem mem_circle (hr : 0 < r) {x : Space 2} :
    x ∈ Metric.sphere c r ↔ (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 = r ^ 2 := by
  rw [Metric.mem_sphere, EuclideanSpace.dist_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hr.le,
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem pt_mem (hr : 0 < r) (θ : ℝ) : pt c r θ ∈ Metric.sphere c r := by
  rw [mem_circle hr]
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Two directions give the same point only if they differ by full turns. -/
theorem turns (hr : 0 < r) {s t : ℝ} (h : pt c r s = pt c r t) :
    ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = t - s := by
  have h0 := congrArg (fun x : Space 2 => x 0) h
  have h1 := congrArg (fun x : Space 2 => x 1) h
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h0 : Real.cos s = Real.cos t := mul_left_cancel₀ hr.ne' (add_left_cancel h0)
  have h1 : Real.sin s = Real.sin t := mul_left_cancel₀ hr.ne' (add_left_cancel h1)
  rw [← Real.cos_eq_one_iff, Real.cos_sub, h0, h1]
  linear_combination Real.cos_sq_add_sin_sq t

/-- Directions that differ by less than a full turn give different points. -/
theorem less_than_a_turn (hr : 0 < r) {s t : ℝ} (h1 : s < t) (h2 : t < s + 2 * Real.pi) :
    pt c r s ≠ pt c r t := by
  intro h
  obtain ⟨n, hn⟩ := turns hr h
  have hπ := Real.pi_pos
  have a : (0 : ℝ) < n := by
    by_contra hh
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hh)) hπ.le]
  have b : (n : ℝ) < 1 := by
    by_contra hh
    nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hh)) hπ.le]
  have a' : (0 : ℤ) < n := by exact_mod_cast a
  have b' : n < 1 := by exact_mod_cast b
  omega

/-- Every point of the circle has a direction in a given full turn. -/
theorem direction (hr : 0 < r) (α : ℝ) {x : Space 2} (hx : x ∈ Metric.sphere c r) :
    ∃ θ, α ≤ θ ∧ θ < α + 2 * Real.pi ∧ x = pt c r θ := by
  rw [mem_circle hr] at hx
  obtain ⟨φ, h0, h1⟩ : ∃ φ, r * Real.cos φ = x 0 - c 0 ∧ r * Real.sin φ = x 1 - c 1 := by
    let z : ℂ := ⟨x 0 - c 0, x 1 - c 1⟩
    have hz : ‖z‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg z) hr.le, Complex.sq_norm, Complex.normSq_apply, ← hx]
      simp only [z]
      ring
    exact ⟨z.arg, hz ▸ Complex.norm_mul_cos_arg z, hz ▸ Complex.norm_mul_sin_arg z⟩
  have hm := toIcoMod_mem_Ico Real.two_pi_pos α φ
  refine ⟨_, hm.1, hm.2, ?_⟩
  have hc : Real.cos (toIcoMod Real.two_pi_pos α φ) = Real.cos φ := by
    rw [toIcoMod, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
  have hs : Real.sin (toIcoMod Real.two_pi_pos α φ) = Real.sin φ := by
    rw [toIcoMod, zsmul_eq_mul, Real.sin_sub_int_mul_two_pi]
  ext i
  fin_cases i
  · simp [pt, hc, h0]
  · simp [pt, hs, h1]

/-- Step 2. The circle without the point in the direction `α` is the image of the
interval `(0,1)`. -/
theorem opened (hr : 0 < r) (α : ℝ) : Metric.sphere c r \ {pt c r α} =
    (fun t => pt c r (α + 2 * Real.pi * t)) '' Ioo 0 1 := by
  have hπ := Real.pi_pos
  ext x
  constructor
  · rintro ⟨hx, hne⟩
    obtain ⟨θ, h1, h2, rfl⟩ := direction hr α hx
    have h1 : α < θ := lt_of_le_of_ne h1 fun h => hne (by rw [h]; rfl)
    refine ⟨(θ - α) / (2 * Real.pi), ⟨by apply div_pos <;> linarith, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · change pt c r _ = _
      congr 1
      field_simp
      ring
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨pt_mem hr _, (less_than_a_turn hr (by nlinarith) (by nlinarith)).symm⟩

/-- Step 2. All points of the circle are harmless. -/
theorem circle_harmless (hr : 0 < r) (x : Metric.sphere c r) : Harmless x := by
  obtain ⟨θ, -, -, hx⟩ := direction hr 0 x.2
  rw [harmless_sub, hx, opened hr]
  exact image ((intervals.2.2.1 0 1).1 (nonempty_Ioo.mpr one_pos))
    ((pt_cont c r).comp (by fun_prop)).continuousOn

/-- Step 2. They are infinitely many. -/
theorem circle_number (hr : 0 < r) : {x : Metric.sphere c r | Harmless x}.encard = ⊤ := by
  rw [encard_eq_top_iff]
  have hπ := Real.two_le_pi
  refine infinite_of_injOn_mapsTo (s := Ioo (0 : ℝ) 1)
    (f := fun t => (⟨pt c r t, pt_mem hr t⟩ : Metric.sphere c r)) ?_
    (fun t _ => circle_harmless hr _) (Ioo_infinite one_pos)
  rintro s ⟨h1, h2⟩ t ⟨h3, h4⟩ hst
  have hst := Subtype.mk.inj hst
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hst (less_than_a_turn hr h (by linarith))
  · exact h
  · exact absurd hst.symm (less_than_a_turn hr h (by linarith))

/-- Step 3. The circle without two points consists of two open arcs and is not connected. -/
theorem two_cuts (hr : 0 < r) {x y : Metric.sphere c r} (hxy : x ≠ y) :
    ¬ OnePiece ({x, y}ᶜ : Set (Metric.sphere c r)) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have hxy : x ≠ y := fun h => hxy (Subtype.ext h)
  rw [remove, image_pair]
  obtain ⟨α, -, -, rfl⟩ := direction hr 0 hx
  obtain ⟨β, h1, h2, rfl⟩ := direction hr α hy
  have h1 : α < β := lt_of_le_of_ne h1 fun h => hxy (by rw [h])
  have full : pt c r (α + 2 * Real.pi) = pt c r α := by simp [pt]
  refine cut (F := pt c r '' Icc α β) (G := pt c r '' Icc β (α + 2 * Real.pi))
    (a := pt c r ((α + β) / 2)) (b := pt c r ((β + (α + 2 * Real.pi)) / 2))
    (isCompact_Icc.image (pt_cont c r)).isClosed (isCompact_Icc.image (pt_cont c r)).isClosed
    ?_ ?_ (pt_mem hr _) ?_ ⟨_, ⟨by linarith, by linarith⟩, rfl⟩ (pt_mem hr _) ?_
    ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  · intro z hz
    obtain ⟨θ, h3, h4, rfl⟩ := direction hr α hz
    rcases le_total θ β with h | h
    · exact .inl ⟨θ, ⟨h3, h⟩, rfl⟩
    · exact .inr ⟨θ, ⟨h, h4.le⟩, rfl⟩
  · rintro _ _ ⟨s, ⟨h3, h4⟩, rfl⟩ ⟨t, ⟨h5, h6⟩, h7⟩
    by_cases hs : s = α
    · exact .inl (by rw [hs])
    have h3 : α < s := lt_of_le_of_ne h3 (Ne.symm hs)
    rcases (h4.trans h5).eq_or_lt with h | h
    · exact .inr (by rw [show s = β by linarith]; rfl)
    · exact absurd h7.symm (less_than_a_turn hr h (by linarith))
  · rintro (h | h)
    · exact less_than_a_turn hr (by linarith) (by linarith) h.symm
    · exact less_than_a_turn hr (by linarith) (by linarith) h
  · rintro (h | h)
    · exact less_than_a_turn hr (by linarith) (by linarith) h.symm
    · exact less_than_a_turn hr (by linarith) (by linarith) h.symm

/-- Step 3. The plane without countably many points is connected. -/
theorem plane_holes {D : Set (Space 2)} (hD : D.Countable) : OnePiece (Dᶜ : Set (Space 2)) :=
  (onePiece_iff _).mpr (((Holes.countable_holes 2 le_rfl).1 D hD).2.isConnected)

/-- Step 3, part (c). -/
theorem circle_not_plane (hr : 0 < r) : IsEmpty (Metric.sphere c r ≃ₜ Space 2) := by
  constructor
  intro h
  have hne : (⟨pt c r 0, pt_mem hr 0⟩ : Metric.sphere c r) ≠ ⟨pt c r 1, pt_mem hr 1⟩ := fun e =>
    less_than_a_turn hr one_pos (by linarith [Real.two_le_pi]) (Subtype.mk.inj e)
  exact two_cuts hr hne ((restrict h _).mpr (plane_holes ((toFinite {_, _}).image h).countable))

end Circle

/-- The definition of the letters is not empty: a letter Y and a letter X. -/
theorem letters : Star (0 : Space 2) ![!₂[1, 1], !₂[-1, 1], !₂[0, -1]] ∧
    Star (0 : Space 2) ![!₂[1, 1], !₂[-1, 1], !₂[1, -1], !₂[-1, -1]] := by
  have key : ∀ {ι : Type} (e : ι → Space 2), (∀ i, e i ≠ 0) →
      (∀ i j, i ≠ j → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * e i 0 = b * e j 0 → a * e i 1 = b * e j 1 →
        a = 0) → Star 0 e := fun e h1 h2 => ⟨h1, fun i j hij => by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨left_mem_segment .., left_mem_segment ..⟩)
    rw [arm, arm]
    rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
    have h : b • e j = a • e i := by simpa [pos] using hab
    have := h2 i j hij a b ha.1 hb.1 (by simpa using (congrArg (fun x : Space 2 => x 0) h).symm)
      (by simpa using (congrArg (fun x : Space 2 => x 1) h).symm)
    simp [this]⟩
  constructor <;> refine key _ (fun i hi => ?_) fun i j hij a b ha hb h0 h1 => ?_
  · have h := congrArg (fun x : Space 2 => x 1) hi
    fin_cases i <;> simp at h
  · fin_cases i <;> fin_cases j <;> simp at hij h0 h1 <;> linarith
  · have h := congrArg (fun x : Space 2 => x 1) hi
    fin_cases i <;> simp at h
  · fin_cases i <;> fin_cases j <;> simp at hij h0 h1 <;> linarith

/-- `x.top.connected.count-holes.solution`: (a) homeomorphisms respect harmless points, (b) the
numbers of harmless points of the three intervals, of every Y, every X and every circle
in the plane,
and no two of the six figures are homeomorphic, (c) all points of the circle and of the plane are
harmless, and the two are not homeomorphic. -/
theorem count_holes :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (x : X),
      Harmless x ↔ Harmless (h x)) ∧
    (∀ (c d m : Space 2) (e : Fin 3 → Space 2) (g : Fin 4 → Space 2) (r : ℝ),
      Star c e → Star d g → 0 < r →
      {x : Ioo (0 : ℝ) 1 | Harmless x}.encard = 0 ∧
      {x : Ico (0 : ℝ) 1 | Harmless x}.encard = 1 ∧
      {x : Icc (0 : ℝ) 1 | Harmless x}.encard = 2 ∧
      {x : figure c e | Harmless x}.encard = 3 ∧
      {x : figure d g | Harmless x}.encard = 4 ∧
      (∀ x : Metric.sphere m r, Harmless x) ∧
      {x : Metric.sphere m r | Harmless x}.encard = ⊤ ∧
      List.Pairwise (fun A B : TopCat.{0} => IsEmpty (A ≃ₜ B))
        [.of (Ioo (0 : ℝ) 1), .of (Ico (0 : ℝ) 1), .of (Icc (0 : ℝ) 1), .of (figure c e),
          .of (figure d g), .of (Metric.sphere m r)]) ∧
    ∀ (m : Space 2) (r : ℝ), 0 < r → (∀ x : Metric.sphere m r, Harmless x) ∧
      (∀ x : Space 2, Harmless x) ∧ IsEmpty (Metric.sphere m r ≃ₜ Space 2) := by
  refine ⟨fun X Y _ _ => harmless_iff, ?_, fun m r hr => ⟨circle_harmless hr,
    fun x => plane_holes (countable_singleton x), circle_not_plane hr⟩⟩
  intro c d m e g r he hg hr
  have h3 : {x : figure c e | Harmless x}.encard = 3 := by simpa using star_number he
  have h4 : {x : figure d g | Harmless x}.encard = 4 := by simpa using star_number hg
  refine ⟨open_interval, half_open_interval, closed_interval, h3, h4, circle_harmless hr,
    circle_number hr, ?_⟩
  refine List.Pairwise.imp
    (R := fun A B : TopCat.{0} => {x : A | Harmless x}.encard ≠ {x : B | Harmless x}.encard)
    (fun h => ⟨fun k => h (same_number k)⟩) ?_
  simp [open_interval, half_open_interval, closed_interval, h3, h4, circle_number hr]

end Arche.Lessons.Next.N4Pieces.CountHoles
