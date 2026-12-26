import Arche.Lessons.Next.N10Shapes.Obtuse
import Arche.Lessons.Triangles.TriangleArea
import Arche.Lessons.Triangles.CentresExist
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Another random triangle

The solution of `x.geo.shapes.longest-side`. The plane is `ℂ`, areas are the Lebesgue measure, and
the uniform law on a region is the quotient of areas.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.LongestSide
open MeasureTheory ProbabilityTheory EuclideanGeometry Set
open Arche.Lessons.Next.N10Shapes.Obtuse (ObtuseAt inner_eq cross_zero_of_collinear)
open Arche.Lessons.Triangles.Centres (dist_sq)
open Arche.Lessons.Triangles
open scoped Real ENNReal

/-- The points `c` for which `a b` is a longest side of the triangle `a b c`. -/
def allowed (a b : ℂ) : Set ℂ := {c | dist a c ≤ dist a b ∧ dist b c ≤ dist a b}

/-- The points are the corners of a triangle with an obtuse angle. -/
def IsObtuse (a b c : ℂ) : Prop := ObtuseAt a b c ∨ ObtuseAt b c a ∨ ObtuseAt c a b

variable {a b c : ℂ}

/-! ### Step 1 -/

lemma obtuse_iff (a b c : ℂ) : π / 2 < ∠ b a c ↔
    (a.re - b.re) * (a.re - c.re) + (a.im - b.im) * (a.im - c.im) < 0 := by
  rw [← inner_eq, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle]

/-- The side opposite to an obtuse angle is longer than the other sides. -/
lemma longer (h : π / 2 < ∠ b a c) : dist a b < dist b c ∧ dist a c < dist b c := by
  rw [obtuse_iff] at h
  constructor <;> refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_ <;> rw [dist_sq, dist_sq] <;>
    nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im), sq_nonneg (a.re - c.re),
      sq_nonneg (a.im - c.im)]

/-- The angle at `c` is obtuse exactly if `c` is inside the circle over `a b`. -/
lemma thales : π / 2 < ∠ a c b ↔ c ∈ Metric.ball ((a + b) / 2) (dist a b / 2) := by
  rw [obtuse_iff, Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by positivity), dist_sq, div_pow, dist_sq]
  simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
  constructor <;> intro h <;> nlinarith

/-- Step 1: for a point of the region that is not on the line `a b` the triangle is obtuse exactly if
the point is in the disc over `a b`. -/
lemma obtuse_iff_disc (hc : c ∈ allowed a b) (hl : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    IsObtuse a b c ↔ c ∈ Metric.ball ((a + b) / 2) (dist a b / 2) := by
  have p : ({c, a, b} : Set ℂ) = {a, b, c} := by
    ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rw [← thales]
  constructor
  · rintro (h | h | h)
    · exact absurd hc.2 (not_le.2 (longer h.2).1)
    · have := (longer h.2).2
      rw [dist_comm b a, dist_comm c a] at this
      exact absurd hc.1 (not_le.2 this)
    · exact h.2
  · exact fun h => .inr (.inr ⟨by rwa [p], h⟩)

/-- Step 1: the whole disc is in the region. -/
lemma disc_subset : Metric.ball ((a + b) / 2) (dist a b / 2) ⊆ allowed a b := by
  intro c hc
  rw [Metric.mem_ball, dist_comm] at hc
  have e1 : dist a ((a + b) / 2) = dist a b / 2 := by
    rw [dist_eq_norm, dist_eq_norm, show a - (a + b) / 2 = (a - b) / 2 by ring, norm_div]; norm_num
  have e2 : dist b ((a + b) / 2) = dist a b / 2 := by
    rw [dist_comm a b, dist_eq_norm, dist_eq_norm, show b - (a + b) / 2 = (b - a) / 2 by ring,
      norm_div]; norm_num
  exact ⟨by linarith [dist_triangle a ((a + b) / 2) c], by linarith [dist_triangle b ((a + b) / 2) c]⟩

/-- A line has the area `0`. -/
lemma line_null (hab : a ≠ b) : volume {c | Collinear ℝ ({a, b, c} : Set ℂ)} = 0 := by
  refine measure_mono_null (t := (affineSpan ℝ {a, b} : Set ℂ)) (fun c hc => ?_) ?_
  · exact Collinear.mem_affineSpan_of_mem_of_ne hc (by simp) (by simp) (by simp) hab
  · refine Measure.addHaar_affineSubspace volume _ fun h => hab ?_
    have hp : a + Complex.I * (b - a) ∈ affineSpan ℝ ({a, b} : Set ℂ) := by rw [h]; trivial
    have k := cross_zero_of_collinear (collinear_insert_of_mem_affineSpan_pair hp)
    simp at k
    have : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 = 0 := by linear_combination k
    exact Complex.ext (by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)])
      (by nlinarith [sq_nonneg (b.re - a.re), sq_nonneg (b.im - a.im)])

/-! ### Step 2: the areas -/

/-- The sector of the unit disc with the corner `0` and the angle `120°` around the positive axis. -/
def sector : Set ℂ := {z | ‖z‖ ≤ 1 ∧ |z.im| ≤ √3 * z.re}

/-- The sector of the other disc, with the corner `1`. -/
def sector' : Set ℂ := (fun z => 1 - z) ⁻¹' sector

lemma sq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma pos3 : 0 < √3 := by positivity

lemma measurable_sector : MeasurableSet sector :=
  ((isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (Complex.continuous_im.abs) (continuous_const.mul Complex.continuous_re))).measurableSet

/-- The sector in polar coordinates. -/
lemma sector_polar {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ < π) :
    Complex.polarCoord.symm (r, θ) ∈ sector ↔ r ≤ 1 ∧ |θ| ≤ π / 3 := by
  have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have re : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
    simp [Complex.polarCoord_symm_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have im : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
    simp [Complex.polarCoord_symm_apply, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  have hπ := Real.pi_pos
  have sc := Real.sin_sq_add_cos_sq θ
  have key : |Real.sin θ| ≤ √3 * Real.cos θ ↔ |θ| ≤ π / 3 := by
    constructor
    · intro h
      by_contra hc
      have c1 : Real.cos |θ| < 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (abs_le.2 ⟨h1.le, h2.le⟩)
          (not_le.1 hc)
      rw [Real.cos_abs] at c1
      have c0 : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) pos3
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, sq3] at this
      nlinarith
    · intro h
      have c1 : 1 / 2 ≤ Real.cos |θ| := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
      rw [Real.cos_abs] at c1
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq3]; nlinarith
  rw [sector, mem_ofPred_eq, hn, re, im, abs_mul, abs_of_pos hr, ← key,
    show √3 * (r * Real.cos θ) = r * (√3 * Real.cos θ) by ring, mul_le_mul_iff_right₀ hr]

/-- A sector of `120°` has the area `π/3`. -/
lemma volume_sector : volume sector = ENNReal.ofReal (π / 3) := by
  have hπ := Real.pi_pos
  have e : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • sector.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) =
      (Ioc (0 : ℝ) 1 ×ˢ Icc (-(π / 3)) (π / 3)).indicator (fun p => ENNReal.ofReal p.1) p := by
    rintro ⟨r, θ⟩ hp
    rw [polarCoord_target] at hp
    obtain ⟨hr, h1, h2⟩ := hp
    have k := sector_polar hr h1 h2
    have k' : (r, θ) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-(π / 3)) (π / 3) ↔ r ≤ 1 ∧ |θ| ≤ π / 3 :=
      ⟨fun g => ⟨g.1.2, abs_le.2 g.2⟩, fun h => ⟨⟨hr, h.1⟩, abs_le.1 h.2⟩⟩
    by_cases h : r ≤ 1 ∧ |θ| ≤ π / 3
    · rw [indicator_of_mem (k.2 h), indicator_of_mem (k'.2 h)]; simp
    · rw [indicator_of_notMem (mt k.1 h), indicator_of_notMem (mt k'.1 h)]; simp
  have mB : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Icc (-(π / 3)) (π / 3)) :=
    measurableSet_Ioc.prod measurableSet_Icc
  have sub : Ioc (0 : ℝ) 1 ×ˢ Icc (-(π / 3)) (π / 3) ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨h1, h2⟩
    rw [polarCoord_target]
    exact ⟨h1.1, by linarith [h2.1], by linarith [h2.2]⟩
  have radial : ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun r : ℝ => r)
      ((continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => hr.1.le)),
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  rw [← lintegral_indicator_one measurable_sector, ← Complex.lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun polarCoord.open_target.measurableSet e,
    setLIntegral_indicator mB, inter_eq_left.2 sub, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := lintegral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (ν := volume.restrict (Icc (-(π / 3)) (π / 3))) (f := fun r => ENNReal.ofReal r)
    (g := fun _ => 1) (by fun_prop) (by fun_prop)
  simp only [mul_one] at this
  rw [this, radial, setLIntegral_one, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- The two points in which the two circles meet. -/
def top : ℂ := ⟨1 / 2, √3 / 2⟩
def bot : ℂ := ⟨1 / 2, -(√3 / 2)⟩

/-- They form equilateral triangles with `0` and `1`. -/
lemma equilateral : dist 0 top = 1 ∧ dist 1 top = 1 ∧ dist 0 bot = 1 ∧ dist 1 bot = 1 ∧
    dist (0 : ℂ) 1 = 1 := by
  have h := sq3
  have k : ∀ z w : ℂ, (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = 1 → dist z w = 1 := fun z w e => by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq, e, one_pow]
  refine ⟨k _ _ ?_, k _ _ ?_, k _ _ ?_, k _ _ ?_, by simp⟩ <;> simp [top, bot] <;>
    linear_combination h / 4

lemma mem_tri (w z : ℂ) : z ∈ convexHull ℝ {0, 1, w} ↔
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 ∧ z = p + q * w := by
  rw [TriangleArea.hull]
  constructor
  · rintro ⟨_, ⟨u, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    exact ⟨u.re, u.im, h1, h2, h3, by simp [TriangleArea.lin]⟩
  · rintro ⟨p, q, h1, h2, h3, rfl⟩
    exact ⟨_, ⟨⟨p, q⟩, ⟨h1, h2, h3⟩, rfl⟩, by simp [TriangleArea.lin]⟩

/-- The region for `0` and `1` is made of the two sectors. -/
lemma union : allowed 0 1 = sector ∪ sector' := by
  have n : ∀ z : ℂ, ‖z‖ ≤ 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1 := fun z => by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, one_pow]
    constructor <;> intro h <;> linarith
  have half : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 / 2 ≤ z.re → z ∈ sector := fun z h1 h2 => by
    refine ⟨h1, abs_le_of_sq_le_sq ?_ (by positivity)⟩
    rw [n] at h1
    rw [mul_pow, sq3]; nlinarith
  have cone : ∀ z ∈ sector, ‖1 - z‖ ≤ 1 := by
    rintro z ⟨h1, h2⟩
    have h0 : 0 ≤ z.re := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h2) pos3
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, sq3] at h3
    rw [n] at h1 ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    by_contra hc
    -- `x² + y² > 2x` and `y² ≤ 3x²` give `x > 1/2`, and `x² + y² ≤ 1` gives `x < 1/2`
    nlinarith
  ext z
  simp only [allowed, mem_ofPred_eq, mem_union, dist_zero_left, norm_one]
  rw [dist_eq_norm]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total (1 / 2) z.re with h | h
    · exact .inl (half z h1 h)
    · exact .inr (half (1 - z) h2 (by simp; linarith))
  · rintro (h | h)
    · exact ⟨h.1, cone z h⟩
    · exact ⟨by simpa using cone _ h, h.1⟩

/-- What the sectors have in common are the two equilateral triangles. -/
lemma inter : sector ∩ sector' = convexHull ℝ {0, 1, top} ∪ convexHull ℝ {0, 1, bot} := by
  have h3 := sq3
  have p3 := pos3
  have a3 : |√3 / 2| = √3 / 2 := abs_of_pos (by positivity)
  have norm_of : ∀ z : ℂ, |z.im| ≤ √3 * z.re → |z.im| ≤ √3 * (1 - z.re) → ‖z‖ ≤ 1 := by
    intro z h1 h2
    have k1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have k2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, sq3] at k1 k2
    have x0 : 0 ≤ z.re := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h1) p3
    have x1 : 0 ≤ 1 - z.re := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h2) p3
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    rcases le_total (1 / 2) z.re with h | h <;> nlinarith
  have cones : ∀ z : ℂ, z ∈ sector ∩ sector' ↔
      |z.im| ≤ √3 * z.re ∧ |z.im| ≤ √3 * (1 - z.re) := by
    intro z
    simp only [sector, sector', mem_inter_iff, mem_preimage, mem_ofPred_eq, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub, abs_neg]
    refine ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨norm_of z h.1 h.2, h.1⟩, norm_of _ ?_ ?_, h.2⟩⟩
    · simpa using h.2
    · simpa using h.1
  ext z
  rw [cones, mem_union, mem_tri, mem_tri]
  have weights : ∀ {y : ℝ}, 0 ≤ y → y ≤ √3 * z.re → y ≤ √3 * (1 - z.re) →
      0 ≤ z.re - y / √3 ∧ 0 ≤ 2 * y / √3 ∧ z.re - y / √3 + 2 * y / √3 ≤ 1 := by
    intro y h0 h1 h2
    have e1 : y / √3 ≤ z.re := by rw [div_le_iff₀ p3]; linarith
    have e2 : y / √3 ≤ 1 - z.re := by rw [div_le_iff₀ p3]; linarith
    refine ⟨by linarith, by positivity, ?_⟩
    rw [mul_div_assoc]; linarith
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h] at h1 h2
      obtain ⟨w1, w2, w3⟩ := weights h h1 h2
      refine .inl ⟨_, _, w1, w2, w3, Complex.ext ?_ ?_⟩
      · simp [top]; field_simp; ring
      · simp [top]; field_simp
    · rw [abs_of_nonpos h] at h1 h2
      obtain ⟨w1, w2, w3⟩ := weights (neg_nonneg.2 h) h1 h2
      refine .inr ⟨_, _, w1, w2, w3, Complex.ext ?_ ?_⟩
      · simp [bot]; field_simp; ring
      · simp [bot]; field_simp
  · rintro (⟨p, q, hp, hq, hs, rfl⟩ | ⟨p, q, hp, hq, hs, rfl⟩) <;>
      simp [top, bot, abs_mul, abs_of_nonneg hq, a3] <;> constructor <;>
      nlinarith [mul_nonneg p3.le hp, mul_nonneg p3.le (sub_nonneg.2 hs)]

lemma compact_tri (w : ℂ) : IsCompact (convexHull ℝ ({0, 1, w} : Set ℂ)) :=
  (Set.toFinite _).isCompact_convexHull ℝ

/-- The two triangles have together the area `√3/2`. -/
lemma volume_inter : volume (sector ∩ sector') = ENNReal.ofReal (√3 / 2) := by
  have one : ∀ w : ℂ, |w.im| = √3 / 2 →
      volume (convexHull ℝ {0, 1, w}) = ENNReal.ofReal (√3 / 4) := by
    intro w hw
    rw [← ENNReal.ofReal_toReal (compact_tri w).measure_lt_top.ne]
    congr 1
    refine (TriangleArea.area_eq 0 1 w).trans ?_
    rw [Centres.det]; simp [hw]; ring
  have null : volume (convexHull ℝ {0, 1, top} ∩ convexHull ℝ {0, 1, bot}) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (line_null (zero_ne_one (α := ℂ)))
    obtain ⟨h1, h2⟩ := hz
    rw [mem_tri] at h1 h2
    obtain ⟨p, q, -, hq, -, e⟩ := h1
    obtain ⟨p', q', -, hq', -, e'⟩ := h2
    have i1 : 0 ≤ z.im := by rw [e]; simp [top]; positivity
    have i2 : z.im ≤ 0 := by rw [e']; simp [bot]; positivity
    have hz : z = AffineMap.lineMap (0 : ℂ) 1 z.re := by
      apply Complex.ext <;> simp [AffineMap.lineMap_apply]; linarith
    rw [mem_ofPred_eq, show ({0, 1, z} : Set ℂ) = {z, 0, 1} by
      ext w; simp only [mem_insert_iff, mem_singleton_iff]; tauto]
    exact collinear_insert_of_mem_affineSpan_pair (hz ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  have := measure_union_add_inter (μ := volume) (convexHull ℝ ({0, 1, top} : Set ℂ))
    (compact_tri bot).measurableSet
  rw [null, add_zero, one top (by simp [top, abs_of_pos]), one bot (by simp [bot, abs_of_pos]),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at this
  rw [inter, this]; congr 1; ring

/-- The area of the region for `0` and `1`. -/
lemma volume_lens : volume (allowed 0 1) = ENNReal.ofReal (2 * π / 3 - √3 / 2) := by
  have mp : MeasurePreserving (fun z : ℂ => 1 - z) := Measure.measurePreserving_sub_left volume 1
  have v' : volume sector' = ENNReal.ofReal (π / 3) := by
    rw [sector', mp.measure_preimage measurable_sector.nullMeasurableSet, volume_sector]
  have h := measure_union_add_inter (μ := volume) sector (mp.measurable measurable_sector)
  change volume (sector ∪ sector') + volume (sector ∩ sector') = volume sector + volume sector' at h
  rw [← union, volume_inter, volume_sector, v', ← ENNReal.ofReal_add (by positivity) (by positivity)]
    at h
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h]
  congr 2; ring

lemma measurable_allowed : MeasurableSet (allowed a b) :=
  ((isClosed_le (continuous_const.dist continuous_id) continuous_const).inter
    (isClosed_le (continuous_const.dist continuous_id) continuous_const)).measurableSet

/-- The area of the region for any two points at the distance `1`: a motion carries it to the region
for `0` and `1`. -/
lemma volume_allowed (hab : dist a b = 1) :
    volume (allowed a b) = ENNReal.ofReal (2 * π / 3 - √3 / 2) := by
  have hn : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm, hab]
  let u : Circle := ⟨b - a, mem_sphere_zero_iff_norm.2 hn⟩
  have mp : MeasurePreserving (fun z : ℂ => a + (b - a) * z) :=
    (measurePreserving_add_left volume a).comp (rotation u).measurePreserving
  rw [← mp.measure_preimage measurable_allowed.nullMeasurableSet, ← volume_lens]
  congr 1
  ext z
  have e1 : dist a (a + (b - a) * z) = dist 0 z := by
    rw [dist_eq_norm, dist_zero_left, sub_add_cancel_left, norm_neg, norm_mul, hn, one_mul]
  have e2 : dist b (a + (b - a) * z) = dist 1 z := by
    rw [dist_eq_norm, dist_eq_norm, show b - (a + (b - a) * z) = (b - a) * (1 - z) by ring, norm_mul,
      hn, one_mul]
  simp only [allowed, mem_preimage, mem_ofPred_eq, e1, e2, hab]
  simp

lemma volume_disc (hab : dist a b = 1) :
    volume (Metric.ball ((a + b) / 2) (dist a b / 2)) = ENNReal.ofReal (π / 4) := by
  rw [Complex.volume_ball, hab, ← ENNReal.ofReal_pow (by norm_num),
    show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π from (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `x.geo.shapes.longest-side.solution`. For `|a b| = 1` and a uniform random point `X` of the region
in which `a b` is a longest side: the region has the area `2π/3 - √3/2`, its part with an obtuse
triangle has the area `π/4`, and the probability of an obtuse angle is their quotient. -/
theorem longest_side (hab : dist a b = 1) {X : Ω → ℂ} (hX : pdf.IsUniform X (allowed a b) P) :
    allowed a b = {c | dist a c ≤ 1 ∧ dist b c ≤ 1} ∧
    volume (allowed a b) = ENNReal.ofReal (2 * π / 3 - √3 / 2) ∧
    volume {c ∈ allowed a b | IsObtuse a b c} = ENNReal.ofReal (π / 4) ∧
    P {ω | IsObtuse a b (X ω)} = ENNReal.ofReal (π / 4 / (2 * π / 3 - √3 / 2)) ∧
    π / 4 / (2 * π / 3 - √3 / 2) = 3 * π / (8 * π - 6 * √3) ∧
    |3 * π / (8 * π - 6 * √3) - 0.64| < 0.001 := by
  have ne : a ≠ b := by rintro rfl; simp at hab
  have vL := volume_allowed hab
  have vD := volume_disc hab
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have q2 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have pos : 0 < 2 * π / 3 - √3 / 2 := by linarith
  have pos' : 0 < 8 * π - 6 * √3 := by linarith
  have nullL : ∀ᵐ c, ¬ Collinear ℝ ({a, b, c} : Set ℂ) := by
    rw [ae_iff]; simpa using line_null ne
  refine ⟨by simp only [allowed, hab], vL, ?_, ?_, ?_, ?_⟩
  · -- up to the line the obtuse part is the disc
    rw [← vD]
    refine measure_congr ?_
    filter_upwards [nullL] with c hc
    exact ⟨fun h => (obtuse_iff_disc h.1 hc).1 h.2,
      fun h => ⟨disc_subset h, (obtuse_iff_disc (disc_subset h) hc).2 h⟩⟩
  · -- the random point is in the region and not on the line
    have h1 : ∀ᵐ ω ∂P, X ω ∈ allowed a b := by
      rw [ae_iff]
      have := hX.measure_preimage (measurable_allowed (a := a) (b := b)).compl
      rwa [inter_compl_self, measure_empty, ENNReal.zero_div] at this
    have h2 : ∀ᵐ ω ∂P, ¬ Collinear ℝ ({a, b, X ω} : Set ℂ) := by
      exact ae_of_ae_map (p := fun c => ¬ Collinear ℝ ({a, b, c} : Set ℂ)) hX.aemeasurable
        (hX.absolutelyContinuous.ae_le nullL)
    have h3 : P {ω | IsObtuse a b (X ω)} =
        P (X ⁻¹' Metric.ball ((a + b) / 2) (dist a b / 2)) := by
      refine measure_congr ?_
      filter_upwards [h1, h2] with ω k1 k2
      exact obtuse_iff_disc k1 k2
    rw [h3, hX.measure_preimage Metric.isOpen_ball.measurableSet, inter_eq_right.2 disc_subset, vD, vL,
      ENNReal.ofReal_div_of_pos pos]
  · rw [div_eq_div_iff pos.ne' pos'.ne']; ring
  · rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ pos']; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ pos']; linarith

end Arche.Lessons.Next.N10Shapes.LongestSide
