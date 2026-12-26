import Arche.Lessons.CircleInversion.Circles
import Mathlib.Geometry.Euclidean.Triangle

/-! geo.circles.invariant.proof: the number `(s² + s'² - δ²) / (2 s s')` of two circles, its
behaviour under inversion, and what it says about the position of the circles. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Invariant

open Complex
open Arche.Lessons.CircleInversion
open scoped RealInnerProductSpace ComplexConjugate EuclideanGeometry

/-- A circle in the plane, given by its centre and its positive radius. -/
@[ext] structure Circ where
  c : ℂ
  r : ℝ
  pos : 0 < r

/-- The points of a circle. -/
def Circ.points (K : Circ) : Set ℂ := {z | ‖z - K.c‖ = K.r}

/-- The point `o` lies inside the circle. -/
def Circ.Inside (K : Circ) (o : ℂ) : Prop := ‖o - K.c‖ < K.r

/-- The point `o` lies outside the circle. -/
def Circ.Outside (K : Circ) (o : ℂ) : Prop := K.r < ‖o - K.c‖

/-- The number `g(K, K')`. -/
def g (K K' : Circ) : ℝ := (K.r ^ 2 + K'.r ^ 2 - ‖K.c - K'.c‖ ^ 2) / (2 * K.r * K'.r)

/-- The inversion in the circle with centre `o` and radius `ϱ`, at the points `z ≠ o`. -/
def inversion (o : ℂ) (ϱ : ℝ) (z : ℂ) : ℂ := o + (ϱ : ℂ) ^ 2 / conj (z - o)

lemma coe_points (K : Circ) : Shared.circle K.c K.r = ((↑) : ℂ → Shared.Plane) '' K.points := by
  ext z
  simp only [Shared.circle, Circ.points, Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨x, h, e⟩ => ⟨x, e, h.symm⟩, fun ⟨x, e, h⟩ => ⟨x, h.symm, e⟩⟩

/-- A circle is determined by its set of points. -/
lemma points_injective : Function.Injective Circ.points := by
  intro K L h
  obtain ⟨h1, h2⟩ := Shared.circle_inj K.pos L.pos (by rw [coe_points, coe_points, h])
  exact Circ.ext h1 h2

/-! ### Step 1 -/

/-- The number `P = |c - o|² - s²`. -/
def P (K : Circ) (o : ℂ) : ℝ := ‖K.c - o‖ ^ 2 - K.r ^ 2

lemma P_ne {K : Circ} {o : ℂ} (h : o ∉ K.points) : P K o ≠ 0 := by
  intro e
  refine h ?_
  change ‖o - K.c‖ = K.r
  rw [norm_sub_rev, ← pow_left_inj₀ (norm_nonneg _) K.pos.le two_ne_zero]
  exact sub_eq_zero.mp e

lemma P_neg {K : Circ} {o : ℂ} : P K o < 0 ↔ K.Inside o := by
  rw [P, sub_neg, Circ.Inside, norm_sub_rev, pow_lt_pow_iff_left₀ (norm_nonneg _) K.pos.le two_ne_zero]

lemma P_pos {K : Circ} {o : ℂ} : 0 < P K o ↔ K.Outside o := by
  rw [P, sub_pos, Circ.Outside, norm_sub_rev, pow_lt_pow_iff_left₀ K.pos.le (norm_nonneg _) two_ne_zero]

/-- The image circle, with the centre and the radius of geo.inversion.circles. -/
def image (K : Circ) (o : ℂ) (ϱ : ℝ) (hϱ : 0 < ϱ) (h : o ∉ K.points) : Circ where
  c := o + (ϱ ^ 2 / P K o) • (K.c - o)
  r := ϱ ^ 2 * K.r / |P K o|
  pos := by have := K.pos; have := abs_pos.mpr (P_ne h); positivity

/-- It is the image of the set of points. -/
lemma image_points (K : Circ) {o : ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ) (h : o ∉ K.points) :
    (image K o ϱ hϱ h).points = inversion o ϱ '' K.points := by
  have ne : K.r ≠ ‖K.c - o‖ := fun e => h (by
    change ‖o - K.c‖ = K.r
    rw [e, norm_sub_rev])
  have key := Circles.circle_image o K.c hϱ K.pos ne
  apply Set.image_injective.mpr OnePoint.coe_injective
  rw [← coe_points]
  have e : Shared.inv o ϱ '' Shared.circle K.c K.r =
      ((↑) : ℂ → Shared.Plane) '' (inversion o ϱ '' K.points) := by
    rw [coe_points, Set.image_image, Set.image_image]
    exact Set.image_congr fun z hz => Shared.inv_coe ϱ fun q => h (q ▸ hz)
  rw [← e, key]
  congr 1
  change o + (ϱ ^ 2 / P K o) • (K.c - o) = _
  rw [real_smul, P]; push_cast; ring

/-- For every two circles: `s² + s'² - δ² = 2 u·u' - P - P'`. -/
lemma numerator (K K' : Circ) (o : ℂ) : K.r ^ 2 + K'.r ^ 2 - ‖K.c - K'.c‖ ^ 2 =
    2 * ⟪K.c - o, K'.c - o⟫ - P K o - P K' o := by
  rw [show K.c - K'.c = (K.c - o) - (K'.c - o) by ring, norm_sub_sq_real, P, P]; ring

/-- The same expression for the images. -/
lemma image_numerator (K K' : Circ) {o : ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ) (h : o ∉ K.points)
    (h' : o ∉ K'.points) :
    (image K o ϱ hϱ h).r ^ 2 + (image K' o ϱ hϱ h').r ^ 2 -
      ‖(image K o ϱ hϱ h).c - (image K' o ϱ hϱ h').c‖ ^ 2 =
    ϱ ^ 4 / (P K o * P K' o) * (2 * ⟪K.c - o, K'.c - o⟫ - P K' o - P K o) := by
  have p := P_ne h
  have p' := P_ne h'
  have a : K.r ^ 2 = ‖K.c - o‖ ^ 2 - P K o := by rw [P]; ring
  have a' : K'.r ^ 2 = ‖K'.c - o‖ ^ 2 - P K' o := by rw [P]; ring
  simp only [image, add_sub_add_left_eq_sub]
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [mul_pow, div_pow, sq_abs, Real.norm_eq_abs, a, a']
  field_simp
  ring

/-- `g` is multiplied by `|P| |P'| / (P P')`. -/
lemma g_image (K K' : Circ) {o : ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ) (h : o ∉ K.points)
    (h' : o ∉ K'.points) : g (image K o ϱ hϱ h) (image K' o ϱ hϱ h') =
      |P K o| * |P K' o| / (P K o * P K' o) * g K K' := by
  have p := P_ne h
  have p' := P_ne h'
  have q := abs_ne_zero.mpr p
  have q' := abs_ne_zero.mpr p'
  have s := K.pos.ne'
  have s' := K'.pos.ne'
  rw [g, image_numerator, g, numerator K K' o]
  simp only [image]
  field_simp
  ring

/-- Part (a) for the image circles. -/
lemma sign (K K' : Circ) {o : ℂ} {ϱ : ℝ} (hϱ : 0 < ϱ) (h : o ∉ K.points) (h' : o ∉ K'.points) :
    (K.Inside o ∧ K'.Outside o ∨ K.Outside o ∧ K'.Inside o →
      g (image K o ϱ hϱ h) (image K' o ϱ hϱ h') = -g K K') ∧
    (¬(K.Inside o ∧ K'.Outside o ∨ K.Outside o ∧ K'.Inside o) →
      g (image K o ϱ hϱ h) (image K' o ϱ hϱ h') = g K K') := by
  have p := P_ne h
  have p' := P_ne h'
  rw [g_image, ← P_neg, ← P_neg, ← P_pos, ← P_pos]
  rcases lt_or_gt_of_ne p with a | a <;> rcases lt_or_gt_of_ne p' with b | b <;>
    simp only [a, b, a.not_gt, b.not_gt, abs_of_neg, abs_of_pos, and_true, and_false,
      or_false, or_true, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and]
  all_goals field_simp

/-! ### Step 2 -/

lemma minus_one (K K' : Circ) : 2 * K.r * K'.r * (g K K' - 1) =
    (K.r - K'.r) ^ 2 - ‖K.c - K'.c‖ ^ 2 := by
  have s := K.pos.ne'
  have s' := K'.pos.ne'
  rw [g]; field_simp; ring

lemma plus_one (K K' : Circ) : 2 * K.r * K'.r * (g K K' + 1) =
    (K.r + K'.r) ^ 2 - ‖K.c - K'.c‖ ^ 2 := by
  have s := K.pos.ne'
  have s' := K'.pos.ne'
  rw [g]; field_simp; ring

lemma formula (K K' : Circ) : g K K' ^ 2 - 1 =
    (((K.r - K'.r) ^ 2 - ‖K.c - K'.c‖ ^ 2) * ((K.r + K'.r) ^ 2 - ‖K.c - K'.c‖ ^ 2)) /
      (4 * K.r ^ 2 * K'.r ^ 2) := by
  have s := K.pos
  have s' := K'.pos
  rw [← minus_one, ← plus_one, eq_div_iff (by positivity)]; ring

/-- Different circles with one centre: `g > 1`, and there is no common point. -/
lemma concentric {K K' : Circ} (hne : K ≠ K') (h : K.c = K'.c) :
    1 < g K K' ∧ K.points ∩ K'.points = ∅ := by
  have r : K.r ≠ K'.r := fun e => hne (Circ.ext h e)
  have s := K.pos
  have s' := K'.pos
  constructor
  · have e := minus_one K K'
    rw [h, sub_self, norm_zero] at e
    have : 0 < (K.r - K'.r) ^ 2 := by have := sub_ne_zero.mpr r; positivity
    have : 0 < 2 * K.r * K'.r * (g K K' - 1) := by rw [e]; linarith
    linarith [(pos_iff_pos_of_mul_pos this).mp (by positivity)]
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro a b
    exact r ((a : _ = _).symm.trans (h ▸ b))

/-- The point with the coordinates `(x, y)`, when `c` is `(0, 0)` and `c'` is `(δ, 0)`. -/
def place (K K' : Circ) (w : ℂ) : ℂ := K.c + w * ((K'.c - K.c) / (‖K.c - K'.c‖ : ℂ))

/-- The common points in these coordinates. -/
lemma common {K K' : Circ} (h : K.c ≠ K'.c) : Function.Injective (place K K') ∧
    K.points ∩ K'.points = place K K' ''
      {w | 2 * ‖K.c - K'.c‖ * w.re = ‖K.c - K'.c‖ ^ 2 + K.r ^ 2 - K'.r ^ 2 ∧
        4 * ‖K.c - K'.c‖ ^ 2 * w.im ^ 2 = 4 * K.r ^ 2 * K'.r ^ 2 * (1 - g K K' ^ 2)} := by
  have d : 0 < ‖K.c - K'.c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have F := formula K K'
  set δ := ‖K.c - K'.c‖ with hδ
  have dc : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr d.ne'
  obtain ⟨e, he⟩ : ∃ e, e = (K'.c - K.c) / (δ : ℂ) := ⟨_, rfl⟩
  have ne : ‖e‖ = 1 := by
    rw [he, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos d, norm_sub_rev, ← hδ, div_self d.ne']
  have e0 : e ≠ 0 := by intro q; rw [q, norm_zero] at ne; exact zero_ne_one ne
  have pl (w : ℂ) : place K K' w = K.c + w * e := by rw [he]; rfl
  have inj : Function.Injective (place K K') := by
    intro a b q
    rw [pl, pl] at q
    exact mul_right_cancel₀ e0 (add_left_cancel q)
  refine ⟨inj, ?_⟩
  have surj (z : ℂ) : ∃ w, place K K' w = z :=
    ⟨(z - K.c) / e, by rw [pl, div_mul_cancel₀ _ e0]; ring⟩
  have s := K.pos
  have s' := K'.pos
  ext z
  obtain ⟨w, rfl⟩ := surj z
  rw [inj.mem_set_image]
  have n1 : ‖place K K' w - K.c‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [pl, add_sub_cancel_left, norm_mul, ne, mul_one, ← normSq_eq_norm_sq, normSq_apply]; ring
  have n2 : ‖place K K' w - K'.c‖ ^ 2 = (w.re - δ) ^ 2 + w.im ^ 2 := by
    have : place K K' w - K'.c = (w - δ) * e := by
      rw [pl, sub_mul, show (δ : ℂ) * e = K'.c - K.c by rw [he]; field_simp]; ring
    rw [this, norm_mul, ne, mul_one, ← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have F' : 4 * K.r ^ 2 * K'.r ^ 2 * (1 - g K K' ^ 2) =
      4 * δ ^ 2 * K.r ^ 2 - (δ ^ 2 + K.r ^ 2 - K'.r ^ 2) ^ 2 := by
    rw [eq_div_iff (by positivity)] at F
    linarith
  change (‖_‖ = _ ∧ ‖_‖ = _) ↔ _
  rw [← pow_left_inj₀ (norm_nonneg _) s.le two_ne_zero,
    ← pow_left_inj₀ (norm_nonneg _) s'.le two_ne_zero, n1, n2, Set.mem_ofPred_eq, F']
  constructor
  · rintro ⟨a, b⟩
    have x : 2 * δ * w.re = δ ^ 2 + K.r ^ 2 - K'.r ^ 2 := by linarith
    refine ⟨x, ?_⟩
    rw [← x, ← a]; ring
  · rintro ⟨x, y⟩
    have a : w.re ^ 2 + w.im ^ 2 = K.r ^ 2 := by
      have : 4 * δ ^ 2 * (w.re ^ 2 + w.im ^ 2) = 4 * δ ^ 2 * K.r ^ 2 := by
        rw [← x] at y; linarith
      exact mul_left_cancel₀ (by positivity) this
    exact ⟨a, by linarith⟩

/-- Two values of `y`, one or none. -/
lemma count {K K' : Circ} (hne : K ≠ K') :
    (|g K K'| < 1 → (K.points ∩ K'.points).encard = 2) ∧
    (|g K K'| = 1 → (K.points ∩ K'.points).encard = 1) ∧
    (1 < |g K K'| → K.points ∩ K'.points = ∅) := by
  by_cases h : K.c = K'.c
  · obtain ⟨a, b⟩ := concentric hne h
    have := lt_of_lt_of_le a (le_abs_self _)
    exact ⟨fun q => absurd q this.not_gt, fun q => absurd q this.ne', fun _ => b⟩
  obtain ⟨inj, e⟩ := common h
  have d : 0 < ‖K.c - K'.c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have s := K.pos
  have s' := K'.pos
  rw [e, inj.encard_image, Set.image_eq_empty]
  set δ := ‖K.c - K'.c‖
  set G := g K K'
  -- the coordinate `x`
  obtain ⟨x, hx⟩ : ∃ x, x = (δ ^ 2 + K.r ^ 2 - K'.r ^ 2) / (2 * δ) := ⟨_, rfl⟩
  have re (t : ℝ) : 2 * δ * t = δ ^ 2 + K.r ^ 2 - K'.r ^ 2 ↔ t = x := by
    rw [hx, eq_div_iff (by positivity), mul_comm]
  simp only [re]
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have q2 : 0 < 1 - G ^ 2 := by rw [sub_pos, sq_lt_one_iff_abs_lt_one]; exact q
    obtain ⟨y, hy⟩ : ∃ y, y = K.r * K'.r * √(1 - G ^ 2) / δ := ⟨_, rfl⟩
    have y0 : 0 < y := by rw [hy]; have := Real.sqrt_pos.mpr q2; positivity
    have y2 : 4 * K.r ^ 2 * K'.r ^ 2 * (1 - G ^ 2) = 4 * δ ^ 2 * y ^ 2 := by
      rw [hy, div_pow, mul_pow, Real.sq_sqrt q2.le]; field_simp
    refine Set.encard_eq_two.mpr ⟨⟨x, y⟩, ⟨x, -y⟩, fun q => ?_, ?_⟩
    · have := congrArg Complex.im q
      dsimp only at this; linarith
    · ext w
      rw [Set.mem_ofPred_eq, y2, mul_right_inj' (by positivity), sq_eq_sq_iff_eq_or_eq_neg,
        Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ext_iff, Complex.ext_iff, and_or_left]
  · have q2 : 1 - G ^ 2 = 0 := by rw [← sq_abs, q]; norm_num
    refine Set.encard_eq_one.mpr ⟨⟨x, 0⟩, ?_⟩
    ext w
    rw [Set.mem_ofPred_eq, q2, mul_zero, mul_eq_zero_iff_left (by positivity),
      sq_eq_zero_iff, Set.mem_singleton_iff, Complex.ext_iff]
  · have q2 : 1 - G ^ 2 < 0 := by rw [sub_neg, one_lt_sq_iff_one_lt_abs]; exact q
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ b
    have : 4 * K.r ^ 2 * K'.r ^ 2 * (1 - G ^ 2) < 0 := mul_neg_of_pos_of_neg (by positivity) q2
    nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg w.im)]

/-- `K'` lies inside `K`: every point of the closed disc of `K'` is inside `K`. -/
def LiesInside (K' K : Circ) : Prop := ∀ z, ‖z - K'.c‖ ≤ K'.r → K.Inside z

lemma nested {K K' : Circ} (h : 1 < g K K') : LiesInside K' K ∨ LiesInside K K' := by
  have s := K.pos
  have s' := K'.pos
  have e := minus_one K K'
  have p : 0 < 2 * K.r * K'.r * (g K K' - 1) := mul_pos (by positivity) (by linarith)
  have d : ‖K.c - K'.c‖ < |K.r - K'.r| := by
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero, sq_abs]; linarith
  rcases le_total K'.r K.r with a | a
  · left
    intro z hz
    rw [abs_of_nonneg (by linarith), norm_sub_rev] at d
    have := norm_sub_le_norm_sub_add_norm_sub z K'.c K.c
    change ‖z - K.c‖ < K.r
    linarith
  · right
    intro z hz
    rw [abs_of_nonpos (by linarith)] at d
    have := norm_sub_le_norm_sub_add_norm_sub z K.c K'.c
    change ‖z - K'.c‖ < K'.r
    linarith

lemma apart {K K' : Circ} (h : g K K' < -1) :
    Disjoint {z | ‖z - K.c‖ ≤ K.r} {z | ‖z - K'.c‖ ≤ K'.r} := by
  have s := K.pos
  have s' := K'.pos
  have e := plus_one K K'
  have p : 2 * K.r * K'.r * (g K K' + 1) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have d : K.r + K'.r < ‖K.c - K'.c‖ := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero]; linarith
  rw [Set.disjoint_left]
  intro z (a : ‖z - K.c‖ ≤ K.r) (b : ‖z - K'.c‖ ≤ K'.r)
  have := norm_sub_le_norm_sub_add_norm_sub K.c z K'.c
  rw [norm_sub_rev K.c z] at this
  linarith

/-! ### Step 3 -/

lemma cosine {K K' : Circ} {p : ℂ} (h : p ∈ K.points) (h' : p ∈ K'.points) :
    g K K' = Real.cos (∠ K.c p K'.c) := by
  have s := K.pos.ne'
  have s' := K'.pos.ne'
  have l := EuclideanGeometry.law_cos K.c p K'.c
  rw [dist_comm K.c p, dist_comm K'.c p, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    (h : _ = _), (h' : _ = _)] at l
  rw [g, div_eq_iff (by positivity)]
  linarith

/-- geo.circles.invariant.proof. A circle is a centre and a positive radius. In (a) the circles `L`
and `L'` are given by their sets of points: these are the images of the sets of points of `K` and
`K'`. -/
theorem invariant {K K' : Circ} (hne : K ≠ K') :
    -- (a)
    (∀ (o : ℂ) (ϱ : ℝ), 0 < ϱ → o ∉ K.points → o ∉ K'.points →
      ∃ L L' : Circ, L.points = inversion o ϱ '' K.points ∧ L'.points = inversion o ϱ '' K'.points ∧
        (∀ M M' : Circ, M.points = inversion o ϱ '' K.points →
          M'.points = inversion o ϱ '' K'.points → M = L ∧ M' = L') ∧
        (K.Inside o ∧ K'.Outside o ∨ K.Outside o ∧ K'.Inside o → g L L' = -g K K') ∧
        (¬(K.Inside o ∧ K'.Outside o ∨ K.Outside o ∧ K'.Inside o) → g L L' = g K K')) ∧
    -- (b)
    (g K K' ^ 2 - 1 =
      (((K.r - K'.r) ^ 2 - ‖K.c - K'.c‖ ^ 2) * ((K.r + K'.r) ^ 2 - ‖K.c - K'.c‖ ^ 2)) /
        (4 * K.r ^ 2 * K'.r ^ 2) ∧
      (|g K K'| < 1 → (K.points ∩ K'.points).encard = 2) ∧
      (|g K K'| = 1 → (K.points ∩ K'.points).encard = 1) ∧
      (1 < |g K K'| → K.points ∩ K'.points = ∅) ∧
      (1 < g K K' → LiesInside K' K ∨ LiesInside K K') ∧
      (g K K' < -1 → Disjoint {z | ‖z - K.c‖ ≤ K.r} {z | ‖z - K'.c‖ ≤ K'.r})) ∧
    -- (c)
    ∀ p, p ∈ K.points → p ∈ K'.points → g K K' = Real.cos (∠ K.c p K'.c) := by
  refine ⟨fun o ϱ hϱ h h' => ?_, ⟨formula K K', (count hne).1, (count hne).2.1, (count hne).2.2,
    nested, apart⟩, fun p => cosine⟩
  have e := image_points K hϱ h
  have e' := image_points K' hϱ h'
  exact ⟨_, _, e, e', fun M M' m m' => ⟨points_injective (m.trans e.symm),
    points_injective (m'.trans e'.symm)⟩, sign K K' hϱ h h'⟩

end Arche.Lessons.Next.N10Circles.Invariant
end
