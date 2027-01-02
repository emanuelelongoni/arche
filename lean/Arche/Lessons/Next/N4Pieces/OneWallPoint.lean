import Arche.Lessons.Next.N4Pieces.Building

/-!
The two branches of the curve `sin (1/x)` with a part `S` of the wall between them. One point of the
wall makes the space connected, and no part of the wall makes it path connected.
-/

namespace Arche.Lessons.Next.N4Pieces.OneWallPoint
open Set Real
open Arche.Lessons.Next.N4Pieces.Intervals
open Arche.SineCurve (nearWall)
open Arche.Lessons.Topology.MissingDistance (Separation)

/-- The point of the curve over `x`. -/
noncomputable def point (x : ℝ) : ℝ × ℝ := (x, sin x⁻¹)

/-- The curve `G`, all points `(x, sin (1/x))` with `x ≠ 0`. -/
def G : Set (ℝ × ℝ) := {p | ∃ x : ℝ, x ≠ 0 ∧ p = (x, sin x⁻¹)}

/-- The wall `W`, all points `(0,y)` with `-1 ≤ y ≤ 1`. -/
def W : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1}

/-- Step 1. Without the wall there are two open parts. -/
theorem empty_not : ¬ OnePiece (G ∪ ∅ : Set (ℝ × ℝ)) := fun h => by
  have hx : Continuous fun p : (G ∪ ∅ : Set (ℝ × ℝ)) => (p : ℝ × ℝ).1 :=
    continuous_fst.comp continuous_subtypeVal
  refine h.2 ⟨{p | (p : ℝ × ℝ).1 < 0}, {p | 0 < (p : ℝ × ℝ).1},
    { openU := isOpen_lt hx continuous_const
      openV := isOpen_lt continuous_const hx
      left := ⟨⟨_, .inl ⟨-1, by norm_num, rfl⟩⟩, by simp⟩
      right := ⟨⟨_, .inl ⟨1, by norm_num, rfl⟩⟩, by simp⟩
      apart := disjoint_left.mpr fun p (h : (p : ℝ × ℝ).1 < 0) (h' : 0 < (p : ℝ × ℝ).1) =>
        lt_asymm h h'
      cover := eq_univ_of_forall ?_ }⟩
  rintro ⟨_, ⟨x, hx, rfl⟩ | h⟩
  · exact lt_or_gt_of_ne hx
  · exact h.elim

/-- Step 2. The curve is continuous away from `0`, so a branch is connected. -/
theorem branch {I : Set ℝ} (hI : OnePiece I) (h0 : ∀ x ∈ I, x ≠ 0) : OnePiece (point '' I) :=
  image hI (continuousOn_id.prodMk
    (continuous_sin.comp_continuousOn (continuousOn_id.inv₀ h0)))

/-- Step 2. The right branch touches every point of the wall, at the same height. -/
theorem right_touches : W ⊆ closure (point '' Ioi 0) := by
  rintro ⟨a, y⟩ ⟨rfl : a = 0, hy⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨x, hx, hs⟩ := nearWall hy hε
  refine ⟨_, ⟨x, hx.1, rfl⟩, ?_⟩
  simpa [point, Prod.dist_eq, hs, abs_of_pos hx.1, hε] using hx.2

/-- Step 2. The left branch has the height `y` at `-x` if the right one has `-y` at `x`. -/
theorem left_touches : W ⊆ closure (point '' Iio 0) := by
  rintro ⟨a, y⟩ ⟨rfl : a = 0, hy⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨x, hx, hs⟩ := nearWall (y := -y) ⟨neg_le_neg hy.2, neg_le.mp hy.1⟩ hε
  have hs' : sin (-x)⁻¹ = y := by rw [inv_neg, sin_neg, hs, neg_neg]
  refine ⟨_, ⟨-x, neg_lt_zero.mpr hx.1, rfl⟩, ?_⟩
  rw [show point (-x) = (-x, y) from Prod.ext rfl hs']
  simpa [Prod.dist_eq, abs_of_pos hx.1, hε] using hx.2

/-- Step 2. With a point of the wall the space is connected. -/
theorem connected {S : Set (ℝ × ℝ)} (hS : S ⊆ W) (ne : S.Nonempty) : OnePiece (G ∪ S : Set _) := by
  obtain ⟨p, hp⟩ := ne
  have right : OnePiece (point '' Ioi 0 ∪ S : Set _) :=
    Building.between (branch (intervals.2.2.2 0).1 fun _ h => ne_of_gt h) subset_union_left
      (union_subset subset_closure (hS.trans right_touches))
  have left : OnePiece (point '' Iio 0 ∪ S : Set _) :=
    Building.between (branch (intervals.2.2.2 0).2.2.1 fun _ h => ne_of_lt h) subset_union_left
      (union_subset subset_closure (hS.trans left_touches))
  have both : OnePiece (⋃ i : Bool, (bif i then point '' Ioi 0 ∪ S else point '' Iio 0 ∪ S)) :=
    Building.union (p := p) (by rintro (_ | _); exacts [left, right])
      (by rintro (_ | _); exacts [.inr hp, .inr hp])
  suffices e : G ∪ S = ⋃ i : Bool, (bif i then point '' Ioi 0 ∪ S else point '' Iio 0 ∪ S) by
    rw [e]
    exact both
  ext q
  simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true]
  constructor
  · rintro (⟨x, hx, rfl⟩ | h)
    · rcases lt_or_gt_of_ne hx with h | h
      · exact .inl (.inl ⟨x, h, rfl⟩)
      · exact .inr (.inl ⟨x, h, rfl⟩)
    · exact .inl (.inr h)
  · rintro ((⟨x, hx, rfl⟩ | h) | (⟨x, hx, rfl⟩ | h))
    · exact .inl ⟨x, ne_of_lt hx, rfl⟩
    · exact .inr h
    · exact .inl ⟨x, ne_of_gt hx, rfl⟩
    · exact .inr h

/-- Off the wall the height is that of the curve. -/
theorem height {S : Set (ℝ × ℝ)} (hS : S ⊆ W) {p : ℝ × ℝ} (hp : p ∈ G ∪ S) (h0 : p.1 ≠ 0) :
    p.2 = sin p.1⁻¹ := by
  rcases hp with ⟨x, _, rfl⟩ | h
  · rfl
  · exact (h0 (hS h).1).elim

/-- Step 3. A walk from `x = -1` to `x = 1` is impossible: `s` is the least upper bound of the
times at the wall, and shortly after `s` both heights `1` and `-1` occur. -/
theorem no_walk {S : Set (ℝ × ℝ)} (hS : S ⊆ W) {x y : ℝ → ℝ} (hx : Continuous x)
    (hy : Continuous y) (h : ∀ t ∈ Icc (0 : ℝ) 1, (x t, y t) ∈ G ∪ S) (h0 : x 0 = -1)
    (h1 : x 1 = 1) : False := by
  let T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ x t = 0}
  have ne : T.Nonempty := by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hx.continuousOn
      (show (0 : ℝ) ∈ Icc (x 0) (x 1) by rw [h0, h1]; constructor <;> norm_num)
    exact ⟨t, ht, e⟩
  have bd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  let s := sSup T
  have hsT : s ∈ T :=
    (isClosed_Icc.inter (isClosed_eq hx continuous_const)).csSup_mem ne bd
  have hs1 : s < 1 := lt_of_le_of_ne hsT.1.2 fun e => by
    have := hsT.2
    rw [e, h1] at this
    exact one_ne_zero this
  have after : ∀ t, s < t → t ≤ 1 → 0 < x t := fun t hst ht => by
    by_contra hn
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc ht hx.continuousOn
      (show (0 : ℝ) ∈ Icc (x t) (x 1) from ⟨not_lt.mp hn, by rw [h1]; exact zero_le_one⟩)
    have : r ≤ s := le_csSup bd ⟨⟨(hsT.1.1.trans hst.le).trans hr.1, hr.2⟩, e⟩
    linarith [hr.1]
  obtain ⟨b, hsb, hb1, near⟩ : ∃ b, s < b ∧ b ≤ 1 ∧ ∀ t ∈ Icc s b, |y t - y s| < 1 := by
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hy.continuousAt 1 one_pos
    refine ⟨min 1 (s + δ / 2), lt_min hs1 (by linarith), min_le_left _ _, fun t ht => ?_⟩
    have h2 := ht.2.trans (min_le_right _ _)
    exact hd (show |t - s| < δ from abs_lt.mpr ⟨by linarith [ht.1], by linarith⟩)
  have hxb := after b hsb hb1
  -- every height of the curve near the wall is taken between `s` and `b`
  have reach : ∀ v ∈ Icc (-1 : ℝ) 1, |v - y s| < 1 := fun v hv => by
    obtain ⟨u, hu, e⟩ := nearWall hv hxb
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc hsb.le hx.continuousOn
      (show u ∈ Icc (x s) (x b) from ⟨hsT.2.trans_le hu.1.le, hu.2.le⟩)
    have hh : y t = sin (x t)⁻¹ :=
      height hS (h t ⟨hsT.1.1.trans ht.1, ht.2.trans hb1⟩) (by rw [et]; exact hu.1.ne')
    rw [← e, ← et, ← hh]
    exact near t ht
  have top := abs_lt.mp (reach 1 (by norm_num))
  have bottom := abs_lt.mp (reach (-1) (by norm_num))
  linarith [top.2, bottom.1]

/-- Step 3. No path in `X_S` leads from `(-1, -sin 1)` to `(1, sin 1)`. -/
theorem no_path {S : Set (ℝ × ℝ)} (hS : S ⊆ W) :
    ¬ JoinedIn (G ∪ S) (-1, -sin 1) (1, sin 1) := by
  rintro ⟨p, hp⟩
  exact no_walk hS (continuous_fst.comp p.continuous_extend)
    (continuous_snd.comp p.continuous_extend)
    (fun t _ => hp (projIcc 0 1 zero_le_one t)) (by simp) (by simp)

/-- The curve of part (c) with the point `(0,0)`. -/
def damped : Set (ℝ × ℝ) := {p | ∃ x : ℝ, x ≠ 0 ∧ p = (x, x * sin x⁻¹)} ∪ {(0, 0)}

/-- Step 4. The bound for the heights. -/
theorem bound (x : ℝ) : |x * sin x⁻¹| ≤ |x| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (abs_sin_le_one _)

/-- Step 4. The height is continuous, also at `0`, where its value is `0`. -/
theorem damped_continuous : Continuous fun x : ℝ => x * sin x⁻¹ := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun {z} hz => ?_⟩
    rw [Real.dist_eq, sub_zero] at hz
    rw [Real.dist_eq, zero_mul, sub_zero]
    exact (bound z).trans_lt hz
  · exact continuousAt_id.mul (continuous_sin.continuousAt.comp (continuousAt_inv₀ hx))

/-- Step 4. The space of part (c) is the image of the line. -/
theorem damped_path : IsPathConnected damped := by
  have e : damped = (fun x : ℝ => (x, x * sin x⁻¹)) '' univ := by
    ext p
    constructor
    · rintro (⟨x, _, rfl⟩ | rfl)
      · exact ⟨x, mem_univ _, rfl⟩
      · exact ⟨0, mem_univ _, by simp⟩
    · rintro ⟨x, _, rfl⟩
      rcases eq_or_ne x 0 with rfl | hx
      · exact .inr (by simp)
      · exact .inl ⟨x, hx, rfl⟩
  rw [e]
  exact isPathConnected_univ.image (continuous_id.prodMk damped_continuous)

/-- `x.top.connected.one-wall-point.solution`: for `S ⊆ W` the space `G ∪ S` is (a) connected
exactly if `S` is not empty and (b) never path connected, since no path leads from `(-1, -sin 1)`
to `(1, sin 1)`, two points of it. (c) The space with the heights `x sin (1/x)` is path connected;
there the heights are at most `|x|`, so `1` and `-1` do not occur for `|x| < 1`, while for
`sin (1/x)` they occur at arbitrarily small `x > 0`. -/
theorem one_wall_point :
    (∀ S ⊆ W, (OnePiece (G ∪ S : Set (ℝ × ℝ)) ↔ S.Nonempty)) ∧
    (∀ S ⊆ W, ((-1, -sin 1) ∈ G ∪ S ∧ (1, sin 1) ∈ G ∪ S ∧
      ¬ JoinedIn (G ∪ S) (-1, -sin 1) (1, sin 1)) ∧ ¬ IsPathConnected (G ∪ S)) ∧
    IsPathConnected damped ∧
    (∀ x : ℝ, |x * sin x⁻¹| ≤ |x| ∧ (|x| < 1 → x * sin x⁻¹ ≠ 1 ∧ x * sin x⁻¹ ≠ -1)) ∧
    ∀ a : ℝ, 0 < a → (∃ u ∈ Ioo 0 a, sin u⁻¹ = 1) ∧ ∃ v ∈ Ioo 0 a, sin v⁻¹ = -1 := by
  refine ⟨fun S hS => ⟨fun h => ?_, connected hS⟩, fun S hS => ?_, damped_path,
    fun x => ⟨bound x, fun hx => ⟨fun e => ?_, fun e => ?_⟩⟩,
    fun a ha => ⟨nearWall (by norm_num) ha, nearWall (by norm_num) ha⟩⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    subst hn
    exact empty_not h
  · have hl : ((-1, -sin 1) : ℝ × ℝ) ∈ G ∪ S := .inl ⟨-1, by norm_num, by simp [inv_neg]⟩
    have hr : ((1, sin 1) : ℝ × ℝ) ∈ G ∪ S := .inl ⟨1, one_ne_zero, by simp⟩
    exact ⟨⟨hl, hr, no_path hS⟩, fun h => no_path hS (h.joinedIn _ hl _ hr)⟩
  · have := bound x
    rw [e, abs_one] at this
    linarith
  · have := bound x
    rw [e, abs_neg, abs_one] at this
    linarith

end Arche.Lessons.Next.N4Pieces.OneWallPoint
