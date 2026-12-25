import Arche.Drills.Items.SevenTrees
import Arche.Lessons.First.G1Motions.RightAngle
import Arche.Lessons.PlaneGeometry.LatticeTriangle
import Arche.Lessons.PlaneGeometry.Ptolemy
import Arche.Lessons.Triangles.TriangleArea
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SquaredPaper

/-!
Certificates for the drills of `library/drills/dev.geo.motions.right-angle.squared-paper.yaml`.

`Plane` is the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, and `pt x y` is its point with the
coordinates `x` and `y`. The inner product is `⟪v, w⟫`. `X` is a Euclidean space of any dimension with
the shifts `V`, so that a theorem about `X` holds in the plane and in space. `OnLine A B F` says that
`F` is a point of the line `AB`. An area is the Lebesgue measure of a set of points of the plane.
-/

open scoped RealInnerProductSpace EuclideanGeometry Pointwise
open Arche.Lessons.First.G1Motions.Quadrilaterals (Plane pt dist_sq dist_of_sq)
open Arche.Lessons.First.G1Motions.RightAngle (OnLine)
open Arche.Drills.Items.SevenTrees (eq_pt pt_inj pt_sub pt_add smul_pt inner_pt norm_pt_sq
  dist_eq_iff_sq)
open MeasureTheory

/-! ### Tools -/

/-- The inner product in coordinates. -/
theorem inner_coord (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := ThreePoints.inner_E u v

/-- The square of a length in coordinates. -/
theorem norm_sq_coord (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring

/-- The equation that ties the two squares, the inner product and the determinant. -/
theorem gram (u v : Plane) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  rw [norm_sq_coord, norm_sq_coord, inner_coord]; ring

/-- `2 u · v = |u|² + |v|² - |u - v|²`. -/
theorem two_inner_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) :
    2 * ⟪u, v⟫ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
  rw [norm_sub_sq_real]; ring

/-- The area of the triangle with the corners `P`, `Q`, `R`. -/
noncomputable def area (P Q R : Plane) : ℝ := (volume (convexHull ℝ {P, Q, R})).toReal

/-- The area of a triangle is half of the absolute value of a determinant. -/
theorem area_eq (P Q R : Plane) :
    area P Q R = |(Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)| / 2 := by
  let e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  have he : ∀ S : Plane, e ⟨S 0, S 1⟩ = S := fun S => by
    ext i; fin_cases i <;> simp [e]
  have h : convexHull ℝ {P, Q, R} =
      e '' convexHull ℝ {(⟨P 0, P 1⟩ : ℂ), ⟨Q 0, Q 1⟩, ⟨R 0, R 1⟩} := by
    have := (e.toLinearEquiv.toLinearMap).image_convexHull
      {(⟨P 0, P 1⟩ : ℂ), ⟨Q 0, Q 1⟩, ⟨R 0, R 1⟩}
    refine Eq.trans ?_ this.symm
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    change _ = {e _, e _, e _}
    rw [he, he, he]
  have hv : volume (convexHull ℝ {P, Q, R}) =
      volume (convexHull ℝ {(⟨P 0, P 1⟩ : ℂ), ⟨Q 0, Q 1⟩, ⟨R 0, R 1⟩}) := by
    rw [h, ← e.measurePreserving.measure_preimage_equiv (f := e.toMeasurableEquiv)]
    congr 1
    exact Set.preimage_image_eq _ e.injective
  rw [area, hv]
  exact Lessons.Triangles.TriangleArea.area_eq _ _ _

/-- The square of twice the area of the triangle with the corners `0`, `u`, `v`. -/
theorem area_sq (u v : Plane) : (2 * area 0 u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [gram, area_eq, mul_div_cancel₀ _ two_ne_zero, sq_abs]
  simp

/-! ### What adds up at a right angle -/

/-- `foot-of-the-height`: a triangle has a right angle at `C`, with `|BC| = 15` and `|CA| = 20`, and
`H` is the foot of the height from `C`. Then `|BH| = 9` and `|HA| = 16`, and `|AB| = 25`. For all
lengths of the sides, `HBC` is a copy of the whole triangle with the factor `|BC| / |AB|` and `HCA` is
one with the factor `|CA| / |AB|`. There is such a triangle. -/
theorem foot_of_the_height :
    (∀ (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
      [NormedAddTorsor V X] (A B C H : X), ∠ A C B = Real.pi / 2 →
      OnLine (V := V) A B H → ⟪(C -ᵥ H : V), B -ᵥ A⟫ = 0 →
      (dist B C = 15 → dist C A = 20 → dist B H = 9 ∧ dist H A = 16 ∧ dist A B = 25) ∧
      (A ≠ B →
        (dist H B = dist B C / dist A B * dist C B ∧ dist B C = dist B C / dist A B * dist B A ∧
          dist H C = dist B C / dist A B * dist C A) ∧
        (dist H C = dist C A / dist A B * dist C B ∧ dist C A = dist C A / dist A B * dist B A ∧
          dist H A = dist C A / dist A B * dist C A))) ∧
    (let A := pt 0 20
     let B := pt 15 0
     let C := pt 0 0
     let H := pt (48 / 5) (36 / 5)
     ∠ A C B = Real.pi / 2 ∧ OnLine (V := Plane) A B H ∧ ⟪C -ᵥ H, B -ᵥ A⟫ = 0 ∧
      dist B C = 15 ∧ dist C A = 20) := by
  refine ⟨fun V X _ _ _ _ A B C H hC hH hp => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hH
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hC
    obtain ⟨u, hu⟩ : ∃ u : V, u = A -ᵥ C := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : V, v = B -ᵥ C := ⟨_, rfl⟩
    have hBA : (B -ᵥ A : V) = v - u := by rw [hu, hv, vsub_sub_vsub_cancel_right]
    have hCA : (C -ᵥ A : V) = -u := by rw [hu, neg_vsub_eq_vsub_rev]
    rw [← hu, ← hv] at hC
    have hC' : ⟪v, u⟫ = 0 := by rw [real_inner_comm, hC]
    rw [vsub_vadd_eq_vsub_sub, hBA, hCA] at hp
    have dCA : dist C A = ‖u‖ := by rw [dist_comm, dist_eq_norm_vsub V, hu]
    have dBC : dist B C = ‖v‖ := by rw [dist_eq_norm_vsub V, hv]
    have dAB : dist A B = ‖v - u‖ := by rw [dist_comm, dist_eq_norm_vsub V, hBA]
    have py : ‖v - u‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, hC']; ring
    have ht : t * ‖v - u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_neg_left,
        inner_sub_right, hC, real_inner_self_eq_norm_sq] at hp
      linarith
    have dHA : dist ((t • (B -ᵥ A : V)) +ᵥ A) A = |t| * ‖v - u‖ := by
      rw [dist_eq_norm_vsub V, vadd_vsub, hBA, norm_smul, Real.norm_eq_abs]
    have dHB : dist ((t • (B -ᵥ A : V)) +ᵥ A) B = |1 - t| * ‖v - u‖ := by
      rw [dist_comm, dist_eq_norm_vsub V, vsub_vadd_eq_vsub_sub, hBA,
        show v - u - t • (v - u) = (1 - t) • (v - u) by module, norm_smul, Real.norm_eq_abs]
    have dHC : dist ((t • (B -ᵥ A : V)) +ᵥ A) C ^ 2 = ‖u‖ ^ 2 - t ^ 2 * ‖v - u‖ ^ 2 := by
      rw [dist_eq_norm_vsub V, vadd_vsub_assoc, ← hu, hBA, norm_add_sq_real, real_inner_smul_left,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_sub_left, hC',
        real_inner_self_eq_norm_sq]
      linear_combination (2 * t) * ht
    refine ⟨fun h1 h2 => ?_, fun hAB => ?_⟩
    · rw [dBC] at h1
      rw [dCA] at h2
      have h3 : ‖v - u‖ = 25 := by
        rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero, py, h1, h2]; norm_num
      rw [h3, h2] at ht
      obtain rfl : t = 16 / 25 := by linarith
      rw [dist_comm B, dHB, dHA, dAB, h3]
      norm_num [abs_of_pos]
    · have c0 : 0 < ‖v - u‖ := by rw [← dAB]; exact dist_pos.2 hAB
      have e1 : t = ‖u‖ ^ 2 / ‖v - u‖ ^ 2 := by rw [eq_div_iff (by positivity), ht]
      have e2 : 1 - t = ‖v‖ ^ 2 / ‖v - u‖ ^ 2 := by
        rw [eq_div_iff (by positivity)]; linear_combination py - ht
      have e3 : dist ((t • (B -ᵥ A : V)) +ᵥ A) C = ‖u‖ * ‖v‖ / ‖v - u‖ := by
        rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, dHC, e1]
        field_simp
        linear_combination ‖u‖ ^ 2 * py
      rw [dHB, dHA, e3, e2, e1, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        dist_comm C B, dist_comm B A, dAB, dBC, dCA]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> field_simp
  · intro A B C H
    refine ⟨?_, ⟨16 / 25, ?_⟩, ?_, (dist_eq_iff_sq (by norm_num)).2 (by norm_num),
      (dist_eq_iff_sq (by norm_num)).2 (by norm_num)⟩
    · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
        vsub_eq_sub, vsub_eq_sub, pt_sub, pt_sub, inner_pt]
      norm_num
    · rw [vsub_eq_sub, vadd_eq_add, pt_sub, smul_pt, pt_add]
      norm_num [H]
    · rw [vsub_eq_sub, vsub_eq_sub, pt_sub, pt_sub, inner_pt]
      norm_num

/-- `ABC` is a triangle with a right angle at `C` and three sides of different lengths. (The side `AB`
is then longer than the two others.) -/
def RightTriangle (A B C : Plane) : Prop :=
  A ≠ C ∧ B ≠ C ∧ ∠ A C B = Real.pi / 2 ∧ dist B C ≠ dist C A

/-- A kind of figure `fig` gives for each length `s` a set of points that stands on the segment from
`(0, 0)` to `(s, 0)`. The set `S` is this figure on the segment `PQ`: it is the image of `fig |PQ|`
under a motion that brings the segment to `PQ`. -/
def StandsOn (fig : ℝ → Set Plane) (P Q : Plane) (S : Set Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, g (pt 0 0) = P ∧ g (pt (dist P Q) 0) = Q ∧ S = g '' fig (dist P Q)

/-- In all such triangles the areas of the figures on the shorter sides add up to the area of the
figure on the longest side. -/
def AddsUp (fig : ℝ → Set Plane) : Prop :=
  ∀ A B C : Plane, RightTriangle A B C → ∀ S T U : Set Plane, StandsOn fig B C S →
    StandsOn fig C A T → StandsOn fig A B U → volume S + volume T = volume U

/-- The half disc with the diameter from `(0, 0)` to `(s, 0)`. -/
def halfDisc (s : ℝ) : Set Plane := {P | (P 0 - s / 2) ^ 2 + P 1 ^ 2 ≤ (s / 2) ^ 2 ∧ 0 ≤ P 1}

/-- The rectangle of the height `h` over the segment from `(0, 0)` to `(s, 0)`. -/
def rectangle (h s : ℝ) : Set Plane := {P | (0 ≤ P 0 ∧ P 0 ≤ s) ∧ 0 ≤ P 1 ∧ P 1 ≤ h}

/-- The top of the triangle with three equal sides over the segment from `(0, 0)` to `(s, 0)`. -/
noncomputable def top (s : ℝ) : Plane := pt (s / 2) (√3 / 2 * s)

/-- The triangle with three equal sides over the segment from `(0, 0)` to `(s, 0)`. -/
noncomputable def equalSides (s : ℝ) : Set Plane := convexHull ℝ {pt 0 0, pt s 0, top s}

/-- The area of a rectangle. -/
theorem volume_rectangle (h s : ℝ) :
    volume (rectangle h s) = ENNReal.ofReal s * ENNReal.ofReal h := by
  have e : rectangle h s = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' Set.Icc ![0, 0] ![s, h] := by
    ext P
    simp only [rectangle, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- A motion does not change areas. -/
theorem volume_stands {fig : ℝ → Set Plane} {P Q : Plane} {S : Set Plane}
    (h : StandsOn fig P Q S) : volume S = volume (fig (dist P Q)) := by
  obtain ⟨g, -, -, rfl⟩ := h
  have := (g.measurePreserving_euclideanHausdorffMeasure 2).measure_preimage_equiv
    (f := g.toHomeomorph.toMeasurableEquiv) (g '' fig (dist P Q))
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at this
  rw [← this]
  congr 1
  exact Set.preimage_image_eq _ g.injective

/-- On every segment there stands a figure of every kind. -/
theorem exists_stands (fig : ℝ → Set Plane) (P Q : Plane) : ∃ S, StandsOn fig P Q S := by
  have hn : ‖pt (dist P Q) 0‖ = ‖Q - P‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_pt_sq, dist_comm,
      dist_eq_norm]
    ring
  let g : Plane ≃ᵢ Plane :=
    (Submodule.reflection (ℝ ∙ (pt (dist P Q) 0 - (Q - P)))ᗮ).toIsometryEquiv.trans
      (IsometryEquiv.addRight P)
  have h0 : pt 0 0 = 0 := by ext i; fin_cases i <;> simp [pt]
  refine ⟨_, g, ?_, ?_, rfl⟩
  · change Submodule.reflection _ (pt 0 0) + P = P
    rw [h0, map_zero, zero_add]
  · change Submodule.reflection _ (pt (dist P Q) 0) + P = Q
    rw [Submodule.reflection_sub hn, sub_add_cancel]

/-- The theorem of Pythagoras. -/
theorem pythagoras {A B C : Plane} (h : ∠ A C B = Real.pi / 2) :
    dist B C ^ 2 + dist C A ^ 2 = dist A B ^ 2 := by
  have := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2 h
  rw [dist_comm C A]
  linarith

/-- If the figure over `s` is the figure over `1`, enlarged `s` times, then its area is `s²` times the
area over `1`. -/
theorem volume_scaled {fig : ℝ → Set Plane} (h : ∀ s, 0 < s → fig s = s • fig 1) {s : ℝ}
    (hs : 0 < s) : volume (fig s) = ENNReal.ofReal (s ^ 2) * volume (fig 1) := by
  rw [h s hs, Measure.addHaar_smul_of_nonneg _ hs.le, finrank_euclideanSpace_fin]

/-- Figures that are enlarged copies of each other add up. -/
theorem addsUp_of_scaled {fig : ℝ → Set Plane} (h : ∀ s, 0 < s → fig s = s • fig 1) :
    AddsUp fig := by
  rintro A B C ⟨h1, h2, h3, -⟩ S T U hS hT hU
  have hAB : A ≠ B := by
    rintro rfl
    have := pythagoras h3
    rw [dist_self] at this
    nlinarith [dist_pos.2 h1, dist_pos.2 h2, sq_nonneg (dist C A)]
  rw [volume_stands hS, volume_stands hT, volume_stands hU, volume_scaled h (dist_pos.2 h2),
    volume_scaled h (dist_pos.2 h1.symm), volume_scaled h (dist_pos.2 hAB), ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity), pythagoras h3]

theorem mem_smul_figure {S : Set Plane} {s : ℝ} (hs : 0 < s) (P : Plane) :
    P ∈ s • S ↔ s⁻¹ • P ∈ S := Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne' _ _

theorem halfDisc_scaled (s : ℝ) (hs : 0 < s) : halfDisc s = s • halfDisc 1 := by
  ext P
  rw [mem_smul_figure hs]
  simp only [halfDisc, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  refine and_congr ?_ ⟨fun h => by positivity, fun h => ?_⟩
  · rw [show (s⁻¹ * P 0 - 1 / 2) ^ 2 + (s⁻¹ * P 1) ^ 2 =
      ((P 0 - s / 2) ^ 2 + P 1 ^ 2) / s ^ 2 by field_simp, div_le_iff₀ (by positivity)]
    ring_nf
  · exact nonneg_of_mul_nonneg_right h (inv_pos.2 hs)

theorem tall_scaled (s : ℝ) (hs : 0 < s) :
    rectangle (2 * s) s = s • rectangle (2 * 1) 1 := by
  ext P
  rw [mem_smul_figure hs]
  simp only [rectangle, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  have p := inv_pos.2 hs
  refine and_congr (and_congr ?_ ?_) (and_congr ?_ ?_)
  · exact (mul_nonneg_iff_of_pos_left p).symm
  · rw [inv_mul_le_iff₀ hs, mul_one]
  · exact (mul_nonneg_iff_of_pos_left p).symm
  · rw [inv_mul_le_iff₀ hs]
    ring_nf

theorem equalSides_scaled (s : ℝ) (_ : 0 < s) : equalSides s = s • equalSides 1 := by
  rw [equalSides, equalSides, ← convexHull_smul]
  congr 1
  simp only [Set.smul_set_insert, Set.smul_set_singleton, top, smul_pt]
  ring_nf

/-- The three sides of the triangle over `s` have the length `s`. -/
theorem equalSides_sides (s : ℝ) (hs : 0 ≤ s) :
    dist (pt 0 0) (pt s 0) = s ∧ dist (pt s 0) (top s) = s ∧ dist (top s) (pt 0 0) = s := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨(dist_eq_iff_sq hs).2 (by ring), (dist_eq_iff_sq hs).2 ?_, (dist_eq_iff_sq hs).2 ?_⟩ <;>
    linear_combination (s ^ 2 / 4) * h3

/-- `which-figures-add-up`: the areas add up for the half discs, for the triangles with three equal
sides and for the rectangles that are twice as high as the side is long. For the rectangles of height
`1` they do not, and there the two smaller ones together have more than the largest in every such
triangle. If the figure over each length `s` is the one over the length `1`, enlarged `s` times, then its
area is `s²` times a fixed number, and the areas add up. This holds for the three kinds, and the
fixed number is neither `0` nor infinite for them. The rectangle of height `1` has the area `s`. -/
theorem which_figures_add_up :
    (AddsUp halfDisc ∧ ¬ AddsUp (rectangle 1) ∧ AddsUp equalSides ∧
      AddsUp fun s => rectangle (2 * s) s) ∧
    (∀ s, 0 ≤ s → dist (pt 0 0) (pt s 0) = s ∧ dist (pt s 0) (top s) = s ∧
      dist (top s) (pt 0 0) = s) ∧
    (∀ fig : ℝ → Set Plane, (∀ s, 0 < s → fig s = s • fig 1) → AddsUp fig ∧
      ∀ s, 0 < s → volume (fig s) = ENNReal.ofReal (s ^ 2) * volume (fig 1)) ∧
    ((∀ s, 0 < s → halfDisc s = s • halfDisc 1) ∧ (∀ s, 0 < s → equalSides s = s • equalSides 1) ∧
      ∀ s, 0 < s → rectangle (2 * s) s = s • rectangle (2 * 1) 1) ∧
    (∀ S ∈ [halfDisc 1, equalSides 1, rectangle (2 * 1) 1], volume S ≠ 0 ∧ volume S ≠ ⊤) ∧
    (∀ s, volume (rectangle 1 s) = ENNReal.ofReal s) ∧
    (∀ A B C : Plane, RightTriangle A B C → dist B C < dist A B ∧ dist C A < dist A B ∧
      dist A B < dist B C + dist C A ∧ ∀ S T U : Set Plane, StandsOn (rectangle 1) B C S →
        StandsOn (rectangle 1) C A T → StandsOn (rectangle 1) A B U →
        volume U < volume S + volume T) ∧
    (∃ A B C, RightTriangle A B C) ∧ ∀ fig P Q, ∃ S, StandsOn fig P Q S := by
  have strip : ∀ s, volume (rectangle 1 s) = ENNReal.ofReal s := fun s => by
    rw [volume_rectangle, ENNReal.ofReal_one, mul_one]
  have more : ∀ A B C : Plane, RightTriangle A B C → dist B C < dist A B ∧ dist C A < dist A B ∧
      dist A B < dist B C + dist C A ∧ ∀ S T U : Set Plane, StandsOn (rectangle 1) B C S →
        StandsOn (rectangle 1) C A T → StandsOn (rectangle 1) A B U →
        volume U < volume S + volume T := by
    rintro A B C ⟨h1, h2, h3, -⟩
    have p := pythagoras h3
    have a := dist_pos.2 h2
    have b := dist_pos.2 h1.symm
    have c : dist A B < dist B C + dist C A := by nlinarith [dist_nonneg (x := A) (y := B)]
    refine ⟨by nlinarith [dist_nonneg (x := A) (y := B)],
      by nlinarith [dist_nonneg (x := A) (y := B)], c, fun S T U hS hT hU => ?_⟩
    rw [volume_stands hS, volume_stands hT, volume_stands hU, strip, strip, strip,
      ← ENNReal.ofReal_add a.le b.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 c
  have ex : RightTriangle (pt 0 4) (pt 3 0) (pt 0 0) := by
    refine ⟨by simp [pt_inj], by simp [pt_inj], ?_, ?_⟩
    · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
        vsub_eq_sub, vsub_eq_sub, pt_sub, pt_sub, inner_pt]
      norm_num
    · rw [(dist_eq_iff_sq (d := 3) (by norm_num)).2 (by norm_num),
        (dist_eq_iff_sq (d := 4) (by norm_num)).2 (by norm_num)]
      norm_num
  refine ⟨⟨addsUp_of_scaled halfDisc_scaled, fun h => ?_, addsUp_of_scaled equalSides_scaled,
    addsUp_of_scaled tall_scaled⟩, equalSides_sides, fun fig h => ⟨addsUp_of_scaled h, fun s hs =>
    volume_scaled h hs⟩, ⟨halfDisc_scaled, equalSides_scaled, tall_scaled⟩, ?_, strip, more,
    ⟨_, _, _, ex⟩, exists_stands⟩
  · obtain ⟨S, hS⟩ := exists_stands (rectangle 1) (pt 3 0) (pt 0 0)
    obtain ⟨T, hT⟩ := exists_stands (rectangle 1) (pt 0 0) (pt 0 4)
    obtain ⟨U, hU⟩ := exists_stands (rectangle 1) (pt 0 4) (pt 3 0)
    exact ((more _ _ _ ex).2.2.2 S T U hS hT hU).ne' (h _ _ _ ex S T U hS hT hU)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
    · have hb : Metric.ball (pt (1 / 2) (1 / 4)) (1 / 4) ⊆ halfDisc 1 := by
        intro P hP
        rw [Metric.mem_ball, eq_pt P] at hP
        have := (sq_lt_sq₀ dist_nonneg (by norm_num)).2 hP
        rw [dist_sq] at this
        have h1 : P 1 < 1 / 2 := by nlinarith [sq_nonneg (P 0 - 1 / 2)]
        exact ⟨by nlinarith, by nlinarith [sq_nonneg (P 0 - 1 / 2)]⟩
      exact (Metric.measure_ball_pos volume _ (by norm_num)).ne' (measure_mono_null hb h)
    · have hb : halfDisc 1 ⊆ rectangle 1 1 := by
        rintro P ⟨h1, h2⟩
        exact ⟨⟨by nlinarith [sq_nonneg (P 1)], by nlinarith [sq_nonneg (P 1)]⟩, h2,
          by nlinarith [sq_nonneg (P 0 - 1 / 2)]⟩
      exact absurd (top_le_iff.1 (h ▸ measure_mono hb)) (by rw [strip]; exact ENNReal.ofReal_ne_top)
    · have h : (volume (equalSides 1)).toReal ≠ 0 := by
        change area _ _ _ ≠ 0
        rw [area_eq]
        simp [pt, top]
      rw [ENNReal.toReal_ne_zero] at h
      exact h
    · rw [volume_rectangle]
      simp

section Globe

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On a sphere around `0`, the direction in which the shortest way from `P` to `Q` starts: the part of
`Q` that is orthogonal to `P`. -/
noncomputable def start (P Q : V) : V := Q - (⟪P, Q⟫ / ⟪P, P⟫) • P

/-- The angle at `P` between the shortest ways from `P` to `Q` and from `P` to `R` on the sphere. -/
noncomputable def corner (P Q R : V) : ℝ := InnerProductGeometry.angle (start P Q) (start P R)

/-- The length of the shortest way from `P` to `Q` on the sphere around `0` with the radius `r`. -/
noncomputable def way (r : ℝ) (P Q : V) : ℝ := r * InnerProductGeometry.angle P Q

theorem start_of_orthogonal {P Q : V} (h : ⟪P, Q⟫ = 0) : start P Q = Q := by simp [start, h]

theorem corner_of_orthogonal {P Q R : V} (h1 : ⟪P, Q⟫ = 0) (h2 : ⟪P, R⟫ = 0) (h3 : ⟪Q, R⟫ = 0) :
    corner P Q R = Real.pi / 2 := by
  rw [corner, start_of_orthogonal h1, start_of_orthogonal h2]
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 h3

end Globe

/-- An angle in coordinates is a right angle. -/
theorem right_pt {a b c d x y : ℝ} (h : (a - c) * (x - c) + (b - d) * (y - d) = 0) :
    ∠ (pt a b) (pt c d) (pt x y) = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, pt_sub, pt_sub, inner_pt, h]

/-- The two other angles of a triangle in the plane with a right angle make one right angle. -/
theorem other_angles {A B C : Plane} (hA : A ≠ C) (h : ∠ A C B = Real.pi / 2) :
    ∠ C B A + ∠ B A C = Real.pi / 2 := by
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi B hA.symm
  linarith

/-- `triangle-on-a-globe`: let `N` be the pole of a sphere of the radius `r`, and let `P` and `Q` be
points of the equator that are a quarter of it apart. Then the triangle has three right angles and
three sides of the same length `s`, not `0`, and `s² + s² ≠ s²`. So the first and the last option are
wrong. Its angles make three right angles, and not two.
In the plane the angles of every triangle make two right angles, and if one is right, the two others
make one right angle. Put four triangles with the legs `a` and `b`, any positive numbers, into the
corners of the square with the side `a + b`. The figure left over has the corners `(a, 0)`,
`(a + b, a)`, `(b, a + b)`, `(0, b)`, with equal sides and right angles, and the areas give the theorem.
At its corner `(a, 0)` its angle and two angles of the triangles make two right angles, and those two are
the two smaller angles of one triangle. So the angle left over is right exactly if they make one
right angle, and with the angles of the globe nothing is left over. Pythagoras holds for all lengths,
whole or not. -/
theorem triangle_on_a_globe :
    (∀ (r : ℝ) (N P Q : EuclideanSpace ℝ (Fin 3)), 0 < r → ‖N‖ = r → ‖P‖ = r → ‖Q‖ = r →
      ⟪N, P⟫ = 0 → ⟪N, Q⟫ = 0 → InnerProductGeometry.angle P Q = Real.pi / 2 →
      (corner N P Q = Real.pi / 2 ∧ corner P Q N = Real.pi / 2 ∧ corner Q N P = Real.pi / 2) ∧
      (∃ s, 0 < s ∧ way r N P = s ∧ way r P Q = s ∧ way r Q N = s ∧ s ^ 2 + s ^ 2 ≠ s ^ 2 ∧
        s = 2 * Real.pi * r / 4) ∧
      corner N P Q + corner P Q N + corner Q N P = 3 * (Real.pi / 2) ∧
      corner N P Q + corner P Q N + corner Q N P ≠ Real.pi ∧
      Real.pi - (corner P Q N + corner Q N P) = 0) ∧
    (∃ N P Q : EuclideanSpace ℝ (Fin 3), ‖N‖ = 1 ∧ ‖P‖ = 1 ∧ ‖Q‖ = 1 ∧ ⟪N, P⟫ = 0 ∧ ⟪N, Q⟫ = 0 ∧
      InnerProductGeometry.angle P Q = Real.pi / 2) ∧
    (∀ A B C : Plane, A ≠ C → ∠ A C B + ∠ C B A + ∠ B A C = Real.pi) ∧
    (∀ A B C : Plane, A ≠ C → ∠ A C B = Real.pi / 2 → ∠ C B A + ∠ B A C = Real.pi / 2) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      let O := pt 0 0
      let X := pt (a + b) 0
      let P := pt a 0
      let Q := pt (a + b) a
      let R := pt b (a + b)
      let S := pt 0 b
      (dist P Q ^ 2 = a ^ 2 + b ^ 2 ∧ dist Q R = dist P Q ∧ dist R S = dist P Q ∧
        dist S P = dist P Q) ∧
      (∠ S P Q = Real.pi / 2 ∧ ∠ P Q R = Real.pi / 2 ∧ ∠ Q R S = Real.pi / 2 ∧
        ∠ R S P = Real.pi / 2) ∧
      (a + b) ^ 2 = 4 * (a * b / 2) + dist P Q ^ 2 ∧
      ∠ O P S + ∠ S P Q + ∠ Q P X = Real.pi ∧ ∠ Q P X = ∠ P S O) ∧
    (∀ x y : ℝ, Real.pi - (x + y) = Real.pi / 2 ↔ x + y = Real.pi / 2) ∧
    (∀ A B C : Plane, ∠ A C B = Real.pi / 2 → dist B C ^ 2 + dist C A ^ 2 = dist A B ^ 2) := by
  have hpi := Real.pi_pos
  refine ⟨fun r N P Q hr _ _ _ hP hQ hPQ => ?_, ?_, fun A B C h =>
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi B h.symm, fun A B C => other_angles,
    fun a b ha hb => ?_, fun x y => ⟨fun h => by linarith, fun h => by linarith⟩,
    fun A B C => pythagoras⟩
  · have hPQ' := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hPQ
    have hP' : ⟪P, N⟫ = 0 := by rw [real_inner_comm, hP]
    have hQ' : ⟪Q, N⟫ = 0 := by rw [real_inner_comm, hQ]
    have hQP : ⟪Q, P⟫ = 0 := by rw [real_inner_comm, hPQ']
    have c1 := corner_of_orthogonal hP hQ hPQ'
    have c2 := corner_of_orthogonal hPQ' hP' hQ'
    have c3 := corner_of_orthogonal hQ' hQP hP
    have w : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, ⟪x, y⟫ = 0 → way r x y = r * (Real.pi / 2) :=
      fun h => by rw [way, (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 h]
    refine ⟨⟨c1, c2, c3⟩, ⟨r * (Real.pi / 2), by positivity, w hP, w hPQ', w hQ', ?_, by ring⟩, ?_,
      ?_, ?_⟩
    · have : 0 < (r * (Real.pi / 2)) ^ 2 := by positivity
      linarith
    · rw [c1, c2, c3]; ring
    · rw [c1, c2, c3]; intro h; linarith
    · rw [c2, c3]; ring
  · refine ⟨!₂[0, 0, 1], !₂[1, 0, 0], !₂[0, 1, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_right
    · rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      simp [PiLp.inner_apply, Fin.sum_univ_three]
    all_goals simp [EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_three]
  · intro O X P Q R S
    have d1 : dist P Q ^ 2 = a ^ 2 + b ^ 2 := by rw [dist_sq]; ring
    have e : ∠ Q P X = ∠ P S O := by
      have n1 : ‖pt b a‖ = ‖pt a (-b)‖ := by
        rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_pt_sq, norm_pt_sq]
        ring
      have n2 : ‖pt b 0‖ = ‖pt 0 (-b)‖ := by
        rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_pt_sq, norm_pt_sq]
        ring
      simp only [EuclideanGeometry.angle, vsub_eq_sub, P, Q, X, S, O, pt_sub, sub_self, sub_zero,
        zero_sub, add_sub_cancel_left, InnerProductGeometry.angle, inner_pt, n1, n2]
      ring_nf
    have r1 : ∠ S P Q = Real.pi / 2 := right_pt (by ring)
    refine ⟨⟨d1, dist_of_sq dist_nonneg ?_, dist_of_sq dist_nonneg ?_, dist_of_sq dist_nonneg ?_⟩,
      ⟨r1, right_pt (by ring), right_pt (by ring), right_pt (by ring)⟩, by rw [d1]; ring, ?_, e⟩
    · rw [d1, dist_sq]; ring
    · rw [d1, dist_sq]; ring
    · rw [d1, dist_sq]; ring
    · have h1 : ∠ P O S = Real.pi / 2 := right_pt (by ring)
      have h2 : P ≠ O := by simp [P, O, pt_inj, ha.ne']
      have h3 := other_angles h2 h1
      rw [e, r1, EuclideanGeometry.angle_comm O P S, EuclideanGeometry.angle_comm P S O]
      linarith

/-! ### One number in two ways -/

/-- `area-from-the-sides`: if `|u|² = 17`, `|v|² = 13` and `|u - v|² = 8`, then `u · v = 11` and the
area of the triangle with the corners `0`, `u`, `v` is `5`. The vectors `(4, 1)` and `(2, 3)` are an
example. For all vectors of the plane `|u - v|² = |u|² - 2 u · v + |v|²`, and the square of twice the area
is `|u|² |v|² - (u · v)²`. -/
theorem area_from_the_sides :
    (∀ u v : Plane, ‖u‖ ^ 2 = 17 → ‖v‖ ^ 2 = 13 → ‖u - v‖ ^ 2 = 8 →
      ⟪u, v⟫ = 11 ∧ area 0 u v = 5) ∧
    (‖pt 4 1‖ ^ 2 = 17 ∧ ‖pt 2 3‖ ^ 2 = 13 ∧ ‖pt 4 1 - pt 2 3‖ ^ 2 = 8) ∧
    ∀ u v : Plane, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 ∧
      (2 * area 0 u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  refine ⟨fun u v h1 h2 h3 => ?_, ⟨by rw [norm_pt_sq]; norm_num, by rw [norm_pt_sq]; norm_num,
    by rw [pt_sub, norm_pt_sq]; norm_num⟩, fun u v => ⟨norm_sub_sq_real u v, area_sq u v⟩⟩
  have h : ⟪u, v⟫ = 11 := by linarith [two_inner_eq u v]
  refine ⟨h, ?_⟩
  have h4 := area_sq u v
  rw [h1, h2, h] at h4
  have h5 : 0 ≤ area 0 u v := ENNReal.toReal_nonneg
  nlinarith

/-- `P` is a crossing of the lines of the squared paper, or in space a point with whole coordinates. -/
def Whole {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) : Prop := ∀ i, ∃ k : ℤ, P i = k

theorem Whole.sub {n : ℕ} {P Q : EuclideanSpace ℝ (Fin n)} (hP : Whole P) (hQ : Whole Q) :
    Whole (P - Q) := fun i => by
  obtain ⟨a, ha⟩ := hP i
  obtain ⟨b, hb⟩ := hQ i
  exact ⟨a - b, by simp [ha, hb]⟩

theorem whole_pt (a b : ℤ) : Whole (pt a b) := fun i => by
  fin_cases i
  exacts [⟨a, rfl⟩, ⟨b, rfl⟩]

/-- `ABCD` is a square: a parallelogram with a right angle at `A` and equal sides at `A`, not a point.
Its area is `|AB|²`. -/
def IsSquare (A B C D : Plane) : Prop :=
  A ≠ B ∧ B - A = C - D ∧ ⟪B - A, D - A⟫ = 0 ∧ dist A B = dist A D

/-- `√3` is not rational. -/
theorem irrational_three : Irrational √3 := by
  simpa using (show Nat.Prime 3 by decide).irrational_sqrt

/-- `which-fit-the-crossings`: there is a square of area `5` and a triangle with a right angle and two
equal sides whose corners are crossings, namely those of the explanation. There is no such square of
area `3`, since `a² + b² = 3` has no solution in whole numbers, and there is no such triangle with the
angles `30°`, `60°`, `90°`. In such a triangle, for all corners in the plane, `|v| = √3 |u|` for the
sides at the right angle, and twice the area is `√3 |u|²`; for crossings `|u|²` and twice the area
are whole numbers. The sheet has no edge. -/
theorem which_fit_the_crossings :
    (∃ A B C D : Plane, (Whole A ∧ Whole B ∧ Whole C ∧ Whole D) ∧ IsSquare A B C D ∧
      dist A B ^ 2 = 5) ∧
    (¬ ∃ A B C D : Plane, (Whole A ∧ Whole B ∧ Whole C ∧ Whole D) ∧ IsSquare A B C D ∧
      dist A B ^ 2 = 3) ∧
    (∃ A B C : Plane, (Whole A ∧ Whole B ∧ Whole C) ∧ A ≠ B ∧ A ≠ C ∧ ∠ B A C = Real.pi / 2 ∧
      dist A B = dist A C) ∧
    (¬ ∃ A B C : Plane, (Whole A ∧ Whole B ∧ Whole C) ∧ ∠ B A C = Real.pi / 2 ∧
      ∠ A B C = Real.pi / 3 ∧ ∠ A C B = Real.pi / 6) ∧
    (IsSquare (pt 0 0) (pt 2 1) (pt 1 3) (pt (-1) 2) ∧ dist (pt 0 0) (pt 2 1) ^ 2 = 5 ∧
      ∠ (pt 1 0) (pt 0 0) (pt 0 1) = Real.pi / 2 ∧
      dist (pt 0 0) (pt 1 0) = dist (pt 0 0) (pt 0 1)) ∧
    (¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 3) ∧
    (∀ A B C : Plane, ∠ B A C = Real.pi / 2 → ∠ A B C = Real.pi / 3 →
      A ≠ B ∧ ‖C - A‖ = √3 * ‖B - A‖ ∧ 2 * area A B C = √3 * ‖B - A‖ ^ 2) ∧
    (∀ A B C : Plane, Whole A → Whole B → Whole C →
      (∃ m : ℤ, ‖B - A‖ ^ 2 = m) ∧ ∃ m : ℤ, 2 * area A B C = m) ∧
    Irrational √3 := by
  have no3 : ¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 3 := by
    rintro ⟨a, b, h⟩
    have h1 : -2 < a ∧ a < 2 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
    have h2 : -2 < b ∧ b < 2 := ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
    obtain ⟨h1, h1'⟩ := h1
    obtain ⟨h2, h2'⟩ := h2
    interval_cases a <;> interval_cases b <;> omega
  have side : ∀ {A B : Plane}, Whole A → Whole B → ∃ a b : ℤ, ‖B - A‖ ^ 2 = (a ^ 2 + b ^ 2 : ℤ) := by
    intro A B hA hB
    obtain ⟨a, ha⟩ := hB.sub hA 0
    obtain ⟨b, hb⟩ := hB.sub hA 1
    exact ⟨a, b, by rw [norm_sq_coord, ha, hb]; push_cast; rfl⟩
  have tri : ∀ A B C : Plane, ∠ B A C = Real.pi / 2 → ∠ A B C = Real.pi / 3 →
      A ≠ B ∧ ‖C - A‖ = √3 * ‖B - A‖ ∧ 2 * area A B C = √3 * ‖B - A‖ ^ 2 := by
    intro A B C h1 h2
    have hAB : A ≠ B := by
      rintro rfl
      rw [EuclideanGeometry.angle_self_left] at h2
      linarith [Real.pi_pos]
    have hc := EuclideanGeometry.cos_angle_of_angle_eq_pi_div_two
      ((EuclideanGeometry.angle_comm C A B).trans h1)
    have py := pythagoras h1
    have p0 := dist_pos.2 hAB
    rw [h2, Real.cos_pi_div_three, dist_comm B A] at hc
    have hCB : dist C B ≠ 0 := by
      intro h
      rw [h, div_zero] at hc
      norm_num at hc
    rw [eq_div_iff hCB, dist_comm C B] at hc
    have h3 : dist C A = √3 * dist A B := by
      rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
        Real.sq_sqrt (by norm_num)]
      have h4 : dist B C = 2 * dist A B := by linarith
      rw [h4] at py
      linarith
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm B A]
    refine ⟨hAB, h3, ?_⟩
    have hp : ⟪B - A, C - A⟫ = 0 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 h1
    have g := gram (B - A) (C - A)
    rw [hp, ← dist_eq_norm, ← dist_eq_norm, h3, dist_comm B A] at g
    rw [area_eq, mul_div_cancel₀ _ two_ne_zero, ← pow_left_inj₀ (abs_nonneg _) (by positivity)
      two_ne_zero, sq_abs]
    simp only [PiLp.sub_apply] at g
    linear_combination -g
  have int : ∀ A B C : Plane, Whole A → Whole B → Whole C →
      (∃ m : ℤ, ‖B - A‖ ^ 2 = m) ∧ ∃ m : ℤ, 2 * area A B C = m := by
    intro A B C hA hB hC
    obtain ⟨a, b, h⟩ := side hA hB
    refine ⟨⟨_, h⟩, ?_⟩
    obtain ⟨a, ha⟩ := hB.sub hA 0
    obtain ⟨b, hb⟩ := hB.sub hA 1
    obtain ⟨c, hc⟩ := hC.sub hA 0
    obtain ⟨d, hd⟩ := hC.sub hA 1
    simp only [PiLp.sub_apply] at ha hb hc hd
    exact ⟨|a * d - b * c|, by
      rw [area_eq, mul_div_cancel₀ _ two_ne_zero, ha, hb, hc, hd]; push_cast; rfl⟩
  have sq5 : IsSquare (pt 0 0) (pt 2 1) (pt 1 3) (pt (-1) 2) := by
    refine ⟨by simp [pt_inj], by rw [pt_sub, pt_sub]; norm_num, by
      rw [pt_sub, pt_sub, inner_pt]; norm_num, dist_of_sq dist_nonneg ?_⟩
    rw [dist_sq, dist_sq]; norm_num
  have d5 : dist (pt 0 0) (pt 2 1) ^ 2 = 5 := by rw [dist_sq]; norm_num
  have r1 : ∠ (pt 1 0) (pt 0 0) (pt 0 1) = Real.pi / 2 := right_pt (by norm_num)
  have e1 : dist (pt 0 0) (pt 1 0) = dist (pt 0 0) (pt 0 1) :=
    dist_of_sq dist_nonneg (by rw [dist_sq, dist_sq]; norm_num)
  have w := whole_pt
  refine ⟨⟨_, _, _, _, ⟨by simpa using w 0 0, by simpa using w 2 1, by simpa using w 1 3,
    by simpa using w (-1) 2⟩, sq5, d5⟩, ?_, ⟨_, _, _, ⟨by simpa using w 0 0, by simpa using w 1 0,
    by simpa using w 0 1⟩, by simp [pt_inj], by simp [pt_inj], r1, e1⟩, ?_, ⟨sq5, d5, r1, e1⟩, no3,
    tri, int, irrational_three⟩
  · rintro ⟨A, B, C, D, ⟨hA, hB, -, -⟩, -, h⟩
    obtain ⟨a, b, h'⟩ := side hA hB
    rw [dist_comm, dist_eq_norm, h'] at h
    exact no3 ⟨a, b, by exact_mod_cast h⟩
  · rintro ⟨A, B, C, ⟨hA, hB, hC⟩, h1, h2, -⟩
    obtain ⟨h3, -, h4⟩ := tri A B C h1 h2
    obtain ⟨⟨m, hm⟩, n, hn⟩ := int A B C hA hB hC
    have hm0 : (m : ℝ) ≠ 0 := by
      rw [← hm]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h3.symm))
    refine irrational_three ⟨n / m, ?_⟩
    push_cast
    rw [div_eq_iff hm0, ← hn, h4, hm]

/-- `crossings-in-space`: write `g` for `|u|² |v|² - (u · v)²`. If `u` and `v` have whole coordinates in
the plane, `g` is the square of a whole number, and no triangle with three equal sides has its corners
at points with whole coordinates. In space `g` is a sum of three squares of whole numbers, so it is
whole, but for the triangle of the drill, with three equal sides, it is `3`, and this is not the
square of a whole number. The other options are wrong: `g` is always whole, `√3` is irrational, and in
every space with an inner product `u · v` is half of `|u|²` if the three sides are equal. -/
theorem crossings_in_space :
    (∀ u v : Plane, Whole u → Whole v → ∃ m : ℤ, ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = m ^ 2) ∧
    (¬ ∃ A B C : Plane, (Whole A ∧ Whole B ∧ Whole C) ∧ A ≠ B ∧ dist A B = dist B C ∧
      dist B C = dist C A) ∧
    (let A : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
     let B : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
     let C : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
     (Whole A ∧ Whole B ∧ Whole C) ∧ A ≠ B ∧ dist A B = dist B C ∧ dist B C = dist C A ∧
      B - A = !₂[-1, 1, 0] ∧ C - A = !₂[-1, 0, 1] ∧
      ‖B - A‖ ^ 2 = 2 ∧ ‖C - A‖ ^ 2 = 2 ∧ ⟪B - A, C - A⟫ = 1 ∧
      ‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - ⟪B - A, C - A⟫ ^ 2 = 3) ∧
    (¬ ∃ m : ℤ, (3 : ℝ) = m ^ 2) ∧
    (∀ u v : EuclideanSpace ℝ (Fin 3), Whole u → Whole v → ∃ a b c : ℤ,
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 : ℤ)) ∧
    Irrational √3 ∧
    ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V), ‖u‖ = ‖v‖ →
      ‖u - v‖ = ‖u‖ → ⟪u, v⟫ = ‖u‖ ^ 2 / 2 := by
  have n3 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := fun u => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have i3 : ∀ u v : EuclideanSpace ℝ (Fin 3), ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 :=
    fun u v => by simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  refine ⟨fun u v hu hv => ?_, ?_, ?_, ?_, fun u v hu hv => ?_, irrational_three,
    fun V _ _ u v h1 h2 => ?_⟩
  · obtain ⟨a, ha⟩ := hu 0
    obtain ⟨b, hb⟩ := hu 1
    obtain ⟨c, hc⟩ := hv 0
    obtain ⟨d, hd⟩ := hv 1
    exact ⟨a * d - b * c, by rw [gram, ha, hb, hc, hd]; push_cast; ring⟩
  · rintro ⟨A, B, C, ⟨hA, hB, hC⟩, hAB, h1, h2⟩
    choose a ha using hA
    choose b hb using hB
    choose c hc using hC
    have d : ∀ {P Q : Plane} {p q : Fin 2 → ℤ}, (∀ i, P i = p i) → (∀ i, Q i = q i) →
        dist P Q ^ 2 = (Lessons.PlaneGeometry.LatticeTriangle.sq (p 0, p 1) (q 0, q 1) : ℤ) := by
      intro P Q p q hp hq
      rw [dist_eq_norm, norm_sq_coord, PiLp.sub_apply, PiLp.sub_apply, hp, hp, hq, hq]
      simp [Lessons.PlaneGeometry.LatticeTriangle.sq]
    refine Lessons.PlaneGeometry.LatticeTriangle.impossible (a 0, a 1) (b 0, b 1) (c 0, c 1) ?_ ?_ ?_
    · have := pow_pos (dist_pos.2 hAB.symm) 2
      rw [d hb ha] at this
      exact_mod_cast this
    · have := d hc ha
      rw [← h2, ← h1, dist_comm, d hb ha] at this
      exact_mod_cast this.symm
    · have := d hb hc
      rw [← h1, dist_comm, d hb ha] at this
      exact_mod_cast this.symm
  · intro A B C
    have hBA : B - A = !₂[-1, 1, 0] := by ext i; fin_cases i <;> simp [A, B]
    have hCA : C - A = !₂[-1, 0, 1] := by ext i; fin_cases i <;> simp [A, C]
    have hBC : B - C = !₂[0, 1, -1] := by ext i; fin_cases i <;> simp [B, C]
    have a1 : ‖B - A‖ ^ 2 = 2 := by rw [hBA, n3]; simp; norm_num
    have a2 : ‖C - A‖ ^ 2 = 2 := by rw [hCA, n3]; simp; norm_num
    have a3 : ‖B - C‖ ^ 2 = 2 := by rw [hBC, n3]; simp; norm_num
    have a4 : ⟪B - A, C - A⟫ = 1 := by rw [hBA, hCA, i3]; simp
    refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, ?_, ?_, ?_, hBA, hCA, a1, a2, a4, by
      rw [a1, a2, a4]; norm_num⟩
    · fin_cases i
      exacts [⟨1, by simp [A]⟩, ⟨0, by simp [A]⟩, ⟨0, by simp [A]⟩]
    · fin_cases i
      exacts [⟨0, by simp [B]⟩, ⟨1, by simp [B]⟩, ⟨0, by simp [B]⟩]
    · fin_cases i
      exacts [⟨0, by simp [C]⟩, ⟨0, by simp [C]⟩, ⟨1, by simp [C]⟩]
    · intro h
      rw [h, sub_self] at a1
      norm_num at a1
    · rw [dist_comm A B, dist_eq_norm, dist_eq_norm,
        ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, a1, a3]
    · rw [dist_eq_norm, dist_eq_norm,
        ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, a2, a3]
  · rintro ⟨m, hm⟩
    have h : (3 : ℤ) = m ^ 2 := by exact_mod_cast hm
    have h1 : -2 < m := by nlinarith
    have h2 : m < 2 := by nlinarith
    interval_cases m <;> omega
  · choose a ha using hu
    choose b hb using hv
    exact ⟨a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 1 * b 2 - a 2 * b 1, by
      rw [n3, n3, i3]; simp only [ha, hb]; push_cast; ring⟩
  · have := two_inner_eq u v
    rw [h2, ← h1] at this
    linarith

/-! ### Seen at a right angle -/

/-- `which-see-a-right-angle`: from `(2, 4)`, `(9, 3)` and `(5, -5)` the segment is seen at a right
angle, and from `(5, 4)` and `(3, 5)` it is not. The midpoint is `(5, 0)`, the points sought are exactly
those at the distance `5` from it, and the squares of the five distances are those of the
explanation. -/
theorem which_see_a_right_angle :
    let A := pt 0 0
    let B := pt 10 0
    let M := pt 5 0
    (⟪A - pt 2 4, B - pt 2 4⟫ = 0 ∧ ⟪A - pt 5 4, B - pt 5 4⟫ ≠ 0 ∧ ⟪A - pt 9 3, B - pt 9 3⟫ = 0 ∧
      ⟪A - pt 3 5, B - pt 3 5⟫ ≠ 0 ∧ ⟪A - pt 5 (-5), B - pt 5 (-5)⟫ = 0) ∧
    midpoint ℝ A B = M ∧
    (∀ P : Plane, ⟪A - P, B - P⟫ = 0 ↔ dist P M = 5) ∧
    (dist (pt 2 4) M ^ 2 = 25 ∧ dist (pt 5 4) M ^ 2 = 16 ∧ dist (pt 9 3) M ^ 2 = 25 ∧
      dist (pt 3 5) M ^ 2 = 29 ∧ dist (pt 5 (-5)) M ^ 2 = 25) := by
  intro A B M
  have hM : midpoint ℝ A B = M := by
    rw [midpoint_eq_smul_add, pt_add, smul_pt]
    norm_num [M]
  refine ⟨?_, hM, fun P => ?_, ?_⟩
  · simp only [A, B, pt_sub, inner_pt]
    norm_num
  · have h := Lessons.First.G1Motions.RightAngle.part_a (V := Plane) A B P
    rwa [hM, (dist_eq_iff_sq (d := 5) (by norm_num) : dist A M = 5 ↔ _).2 (by norm_num)] at h
  · simp only [M, dist_sq]
    norm_num

/-- `inside-and-outside`: if `|AB| = 10` and `P` and `Q` have the distances `3` and `7` from the
midpoint of `A` and `B`, then the inner products are `-16` and `24`, whatever the directions of `P` and
`Q` are. With `m = M - P` and `r = A - M` one has `A - P = m + r` and `B - P = m - r`, and the product is
`|m|² - |r|²`. For all `A` and `B` it is negative exactly inside the circle over `AB`, and exactly there
the angle at `P` is larger than a right angle; it is positive exactly outside. Such points exist in the
plane. -/
theorem inside_and_outside :
    (∀ (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
      [NormedAddTorsor V X] (A B : X),
      (∀ P Q : X, dist A B = 10 → dist P (midpoint ℝ A B) = 3 → dist Q (midpoint ℝ A B) = 7 →
        ⟪(A -ᵥ P : V), B -ᵥ P⟫ = -16 ∧ ⟪(A -ᵥ Q : V), B -ᵥ Q⟫ = 24) ∧
      ∀ P : X,
        (let m : V := midpoint ℝ A B -ᵥ P
         let r : V := A -ᵥ midpoint ℝ A B
         A -ᵥ P = m + r ∧ B -ᵥ P = m - r ∧ ⟪(A -ᵥ P : V), B -ᵥ P⟫ = ‖m‖ ^ 2 - ‖r‖ ^ 2 ∧
          ‖r‖ = dist A B / 2) ∧
        (⟪(A -ᵥ P : V), B -ᵥ P⟫ < 0 ↔ dist P (midpoint ℝ A B) < dist A B / 2) ∧
        (⟪(A -ᵥ P : V), B -ᵥ P⟫ < 0 ↔ Real.pi / 2 < ∠ A P B) ∧
        (0 < ⟪(A -ᵥ P : V), B -ᵥ P⟫ ↔ dist A B / 2 < dist P (midpoint ℝ A B))) ∧
    (dist (pt 0 0) (pt 10 0) = 10 ∧ dist (pt 5 3) (midpoint ℝ (pt 0 0) (pt 10 0)) = 3 ∧
      dist (pt 5 7) (midpoint ℝ (pt 0 0) (pt 10 0)) = 7) := by
  refine ⟨fun V X _ _ _ _ A B => ?_, ?_⟩
  · have hr : dist A (midpoint ℝ A B) = dist A B / 2 := by
      rw [dist_left_midpoint, Real.norm_of_nonneg (by norm_num)]; ring
    have pr : ∀ P : X, ⟪(A -ᵥ P : V), B -ᵥ P⟫ =
        dist P (midpoint ℝ A B) ^ 2 - (dist A B / 2) ^ 2 := fun P => by
      rw [Lessons.First.G1Motions.RightAngle.product, hr]
    refine ⟨fun P Q h1 h2 h3 => ⟨by rw [pr, h1, h2]; norm_num, by rw [pr, h1, h3]; norm_num⟩,
      fun P => ⟨⟨?_, ?_, ?_, ?_⟩, ?_, InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle, ?_⟩⟩
    · rw [add_comm, vsub_add_vsub_cancel]
    · have : (A -ᵥ midpoint ℝ A B : V) = -(B -ᵥ midpoint ℝ A B) := by
        rw [left_vsub_midpoint, right_vsub_midpoint, ← smul_neg, neg_vsub_eq_vsub_rev]
      rw [this, sub_neg_eq_add, add_comm, vsub_add_vsub_cancel]
    · rw [pr, ← hr, dist_comm P, dist_eq_norm_vsub V, dist_eq_norm_vsub V A]
    · rw [← dist_eq_norm_vsub V, hr]
    · rw [pr, sub_neg, sq_lt_sq₀ dist_nonneg (by positivity)]
    · rw [pr, sub_pos, sq_lt_sq₀ (by positivity) dist_nonneg]
  · have hM : midpoint ℝ (pt 0 0) (pt 10 0) = pt 5 0 := by
      rw [midpoint_eq_smul_add, pt_add, smul_pt]
      norm_num
    rw [hM]
    refine ⟨?_, ?_, ?_⟩ <;> exact (dist_eq_iff_sq (by norm_num)).2 (by norm_num)

/-- `height-in-the-half-circle`: `P` lies on the circle with the diameter `AB`, `F` is the foot of the
perpendicular from `P` to the line `AB`, and `|AF| = 2`, `|FB| = 8`. Then `|PF| = 4` and `|PA|² = 20`.
For all lengths the angle at `P` is right (if `P` is neither `A` nor `B`), `|PF|² = |AF| |FB|`,
`|PA|² = |AF|² + |PF|²`, and `|PA|² = |AF| |AB|`. There is such a figure in the plane. -/
theorem height_in_the_half_circle :
    (∀ (V X : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
      [NormedAddTorsor V X] (A B P F : X), A ≠ B → dist P (midpoint ℝ A B) = dist A B / 2 →
      OnLine (V := V) A B F → ⟪(P -ᵥ F : V), B -ᵥ A⟫ = 0 →
      (dist A F = 2 → dist F B = 8 → dist P F = 4 ∧ dist P A ^ 2 = 20) ∧
      ∠ A P B = Real.pi / 2 ∧ dist P F ^ 2 = dist A F * dist F B ∧
      dist P A ^ 2 = dist A F ^ 2 + dist P F ^ 2 ∧ dist P A ^ 2 = dist A F * dist A B) ∧
    (dist (pt 2 4) (midpoint ℝ (pt 0 0) (pt 10 0)) = dist (pt 0 0) (pt 10 0) / 2 ∧
      OnLine (V := Plane) (pt 0 0) (pt 10 0) (pt 2 0) ∧
      ⟪pt 2 4 - pt 2 0, pt 10 0 - pt 0 0⟫ = 0 ∧ dist (pt 0 0) (pt 2 0) = 2 ∧
      dist (pt 2 0) (pt 10 0) = 8) := by
  refine ⟨fun V X _ _ _ _ A B P F hAB hP hF hp => ?_, ?_⟩
  · have hr : dist A (midpoint ℝ A B) = dist A B / 2 := by
      rw [dist_left_midpoint, Real.norm_of_nonneg (by norm_num)]; ring
    have h0 : ⟪(A -ᵥ P : V), B -ᵥ P⟫ = 0 :=
      (Lessons.First.G1Motions.RightAngle.part_a A B P).2 (hP.trans hr.symm)
    obtain ⟨-, ⟨t, t0, t1, ht⟩, h1⟩ := Lessons.First.G1Motions.RightAngle.part_b hAB h0 hF hp
    have hFA : (F -ᵥ A : V) = t • (B -ᵥ A : V) := by rw [ht, vadd_vsub]
    have hq : ⟪(P -ᵥ F : V), F -ᵥ A⟫ = 0 := by rw [hFA, real_inner_smul_right, hp, mul_zero]
    have h2 : dist P A ^ 2 = dist A F ^ 2 + dist P F ^ 2 := by
      rw [dist_eq_norm_vsub V P A, ← vsub_add_vsub_cancel P F A, norm_add_sq_real, hq,
        dist_comm A F, dist_eq_norm_vsub V F A, dist_eq_norm_vsub V P F]
      ring
    have h3 : dist A F + dist F B = dist A B := by
      have a : dist A F = t * dist A B := by
        rw [dist_comm, dist_eq_norm_vsub V, hFA, norm_smul, Real.norm_of_nonneg t0,
          dist_comm A B, dist_eq_norm_vsub V B A]
      have b : dist F B = (1 - t) * dist A B := by
        rw [dist_comm, dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right B F A, hFA,
          show (B -ᵥ A : V) - t • (B -ᵥ A) = (1 - t) • (B -ᵥ A) by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 t1), dist_comm A B, dist_eq_norm_vsub V B A]
      rw [a, b]; ring
    refine ⟨fun h4 h5 => ?_, (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 h0,
      h1, h2, by rw [h2, h1, ← h3]; ring⟩
    rw [h4, h5] at h1
    rw [h1, h4] at h2
    refine ⟨?_, by rw [h2]; norm_num⟩
    rw [← pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero, h1]
    norm_num
  · have hM : midpoint ℝ (pt 0 0) (pt 10 0) = pt 5 0 := by
      rw [midpoint_eq_smul_add, pt_add, smul_pt]
      norm_num
    have h10 : dist (pt 0 0) (pt 10 0) = 10 := (dist_eq_iff_sq (by norm_num)).2 (by norm_num)
    rw [hM, h10]
    refine ⟨(dist_eq_iff_sq (by norm_num)).2 (by norm_num), ⟨1 / 5, ?_⟩, ?_,
      (dist_eq_iff_sq (by norm_num)).2 (by norm_num),
      (dist_eq_iff_sq (by norm_num)).2 (by norm_num)⟩
    · rw [vsub_eq_sub, vadd_eq_add, pt_sub, smul_pt, pt_add]
      norm_num
    · rw [pt_sub, pt_sub, inner_pt]
      norm_num

/-! ### Four points

Here the plane is `ℂ`, and the distance of `a` and `b` is `‖a - b‖`. -/

section Circle

open Arche.Lessons.PlaneGeometry.Ptolemy (ordered unit chord)
open scoped ComplexConjugate

/-- The points `a, b, c, d` lie on a circle in this order, in one of the two directions: they are
`m + u e^(iα), …, m + u e^(iδ)` with `u ≠ 0` and `α < β < γ < δ < α + 2π`, or their mirror images are. -/
def InOrder (a b c d : ℂ) : Prop :=
  ordered a b c d ∨ ordered (conj a) (conj b) (conj c) (conj d)

/-- The length of a chord. -/
theorem norm_chord (x y : ℝ) : ‖unit x - unit y‖ = 2 * |Real.sin ((y - x) / 2)| := by
  have h : ∀ t, ‖unit t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I t
  rw [chord, norm_mul, norm_mul, norm_mul, h, Complex.norm_real, Real.norm_eq_abs]
  simp

/-- Points in order on a circle are different. -/
theorem ne_of_ordered {a b c d : ℂ} (h : ordered a b c d) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨m, u, α, β, γ, δ, hu, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩ := h
  have key : ∀ x y : ℝ, x < y → y < x + 2 * Real.pi → m + u * unit x ≠ m + u * unit y := by
    intro x y hx hy h
    have h5 : unit x - unit y = 0 := sub_eq_zero.2 (mul_left_cancel₀ hu (add_left_cancel h))
    have h6 := norm_chord x y
    have h7 : 0 < Real.sin ((y - x) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [h5, norm_zero, abs_of_pos h7] at h6
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply key <;> linarith

/-- The theorem of Ptolemy for points in order on a circle. -/
theorem ptolemy {a b c d : ℂ} (h : InOrder a b c d) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    ‖a - c‖ * ‖b - d‖ = ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖d - a‖ := by
  have hn : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    rcases h with h | h
    · exact ne_of_ordered h
    · simpa only [ne_eq, (starRingEnd ℂ).injective.eq_iff] using ne_of_ordered h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, ?_⟩
  rw [norm_sub_rev d a]
  exact (Lessons.PlaneGeometry.Ptolemy.identity a b c d h1 h2 h3 h4 h5 h6).2 h

/-- The distance of two points of the circle around `0` with the radius `R`. -/
theorem norm_on_circle {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    ‖((0 : ℂ) + R * unit x) - (0 + R * unit y)‖ = 2 * R * |Real.sin ((y - x) / 2)| := by
  rw [zero_add, zero_add, ← mul_sub, norm_mul, norm_chord, Complex.norm_real,
    Real.norm_of_nonneg hR.le]
  ring

/-- `equal-diagonals`: if `A, B, C, D` lie on a circle in this order, with the sides `9, 5, 16, 5` and
equal diagonals, then both diagonals have the length `13`. There are such points. For all points in
order on a circle `|AC| |BD| = |AB| |CD| + |BC| |DA|`. -/
theorem equal_diagonals :
    (∀ a b c d : ℂ, InOrder a b c d → ‖a - b‖ = 9 → ‖b - c‖ = 5 → ‖c - d‖ = 16 → ‖d - a‖ = 5 →
      ‖a - c‖ = ‖b - d‖ → ‖a - c‖ = 13 ∧ ‖b - d‖ = 13) ∧
    (∃ a b c d : ℂ, InOrder a b c d ∧ ‖a - b‖ = 9 ∧ ‖b - c‖ = 5 ∧ ‖c - d‖ = 16 ∧ ‖d - a‖ = 5 ∧
      ‖a - c‖ = ‖b - d‖) ∧
    ∀ a b c d : ℂ, InOrder a b c d →
      ‖a - c‖ * ‖b - d‖ = ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖d - a‖ := by
  refine ⟨fun a b c d h h1 h2 h3 h4 h5 => ?_, ?_, fun a b c d h => (ptolemy h).2⟩
  · have := (ptolemy h).2
    rw [h1, h2, h3, h4, h5] at this
    have h6 : ‖b - d‖ = 13 := by nlinarith [norm_nonneg (b - d)]
    exact ⟨h5.trans h6, h6⟩
  · -- half the arcs over the sides `5` and `9` are `p` and `q`, and the radius is `65 / √51`
    have k0 : 0 < √51 := Real.sqrt_pos.2 (by norm_num)
    have k2 : √51 ^ 2 = 51 := Real.sq_sqrt (by norm_num)
    obtain ⟨p, hp⟩ : ∃ p, p = Real.arccos (25 / 26) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = Real.arccos (113 / 130) := ⟨_, rfl⟩
    have cp : Real.cos p = 25 / 26 := by rw [hp, Real.cos_arccos (by norm_num) (by norm_num)]
    have cq : Real.cos q = 113 / 130 := by rw [hq, Real.cos_arccos (by norm_num) (by norm_num)]
    have sp : Real.sin p = √51 / 26 := by
      rw [hp, Real.sin_arccos, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      linear_combination (-1 / 676) * k2
    have sq : Real.sin q = 9 * √51 / 130 := by
      rw [hq, Real.sin_arccos, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      linear_combination (-81 / 16900) * k2
    have third : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have p0 : 0 < p := hp ▸ Real.arccos_pos.2 (by norm_num)
    have q0 : 0 < q := hq ▸ Real.arccos_pos.2 (by norm_num)
    have p1 : p < Real.pi / 3 := by
      rw [hp, ← third]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have q1 : q < Real.pi / 3 := by
      rw [hq, ← third]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have R0 : (0 : ℝ) < 65 / √51 := by positivity
    have s2 : Real.sin (2 * p + q) = 16 * √51 / 130 := by
      rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, cp, cq, sp, sq]
      ring
    have s1 : Real.sin (p + q) = √51 / 10 := by
      rw [Real.sin_add, cp, cq, sp, sq]
      ring
    let z : ℝ → ℂ := fun x => 0 + ((65 / √51 : ℝ) : ℂ) * unit x
    have hz : ∀ x y, ‖z x - z y‖ = 2 * (65 / √51) * |Real.sin ((y - x) / 2)| :=
      fun x y => norm_on_circle R0 x y
    refine ⟨z 0, z (2 * q), z (2 * q + 2 * p), z (2 * Real.pi - 2 * p),
      Or.inl ⟨0, _, _, _, _, _, Complex.ofReal_ne_zero.2 R0.ne', by linarith, by linarith,
        by linarith, by linarith, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hz, show (2 * q - 0) / 2 = q by ring, sq, abs_of_pos (by positivity)]
      field_simp; norm_num
    · rw [hz, show (2 * q + 2 * p - 2 * q) / 2 = p by ring, sp, abs_of_pos (by positivity)]
      field_simp; norm_num
    · rw [hz, show (2 * Real.pi - 2 * p - (2 * q + 2 * p)) / 2 = Real.pi - (2 * p + q) by ring,
        Real.sin_pi_sub, s2, abs_of_pos (by positivity)]
      field_simp; norm_num
    · rw [norm_sub_rev, hz, show (2 * Real.pi - 2 * p - 0) / 2 = Real.pi - p by ring,
        Real.sin_pi_sub, sp, abs_of_pos (by positivity)]
      field_simp; norm_num
    · rw [hz, hz, show (2 * q + 2 * p - 0) / 2 = p + q by ring,
        show (2 * Real.pi - 2 * p - 2 * q) / 2 = Real.pi - (p + q) by ring, Real.sin_pi_sub]

/-- `point-on-the-arc`: `ABC` has three equal sides, and `P` lies on the circle through `A, B, C`
between `B` and `C`, so that `A, B, P, C` lie on it in this order. If `|PB| = 3` and `|PC| = 5`, then
`|PA| = 8`. For all lengths `|PA| = |PB| + |PC|`, and `|PA| s = s |PC| + |PB| s` for the side `s`. There
is such a figure. -/
theorem point_on_the_arc :
    (∀ a b c p : ℂ, ‖a - b‖ = ‖b - c‖ → ‖b - c‖ = ‖c - a‖ → InOrder a b p c →
      (‖p - b‖ = 3 → ‖p - c‖ = 5 → ‖p - a‖ = 8) ∧ ‖p - a‖ = ‖p - b‖ + ‖p - c‖ ∧
      ‖p - a‖ * ‖b - c‖ = ‖a - b‖ * ‖p - c‖ + ‖p - b‖ * ‖c - a‖ ∧ ‖b - c‖ ≠ 0) ∧
    ∃ a b c p : ℂ, ‖a - b‖ = ‖b - c‖ ∧ ‖b - c‖ = ‖c - a‖ ∧ InOrder a b p c ∧ ‖p - b‖ = 3 ∧
      ‖p - c‖ = 5 := by
  refine ⟨fun a b c p h1 h2 h => ?_, ?_⟩
  · obtain ⟨⟨-, -, -, -, hbc, -⟩, h3⟩ := ptolemy h
    rw [norm_sub_rev a p, norm_sub_rev b p] at h3
    have h0 : ‖b - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hbc)
    have h4 : ‖p - a‖ = ‖p - b‖ + ‖p - c‖ := by
      apply mul_right_cancel₀ h0
      rw [h3, h1, ← h2]
      ring
    exact ⟨fun h5 h6 => by rw [h4, h5, h6]; norm_num, h4, h3, h0⟩
  · -- the side is `7`, the radius is `7 / √3`, and half the arc from `B` to `P` is `x`
    have k0 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have k2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpi := Real.pi_pos
    obtain ⟨x, hx⟩ : ∃ x, x = Real.arccos (13 / 14) := ⟨_, rfl⟩
    have cx : Real.cos x = 13 / 14 := by rw [hx, Real.cos_arccos (by norm_num) (by norm_num)]
    have sx : Real.sin x = 3 * √3 / 14 := by
      rw [hx, Real.sin_arccos, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
      linear_combination (-9 / 196) * k2
    have x0 : 0 < x := hx ▸ Real.arccos_pos.2 (by norm_num)
    have x1 : x < Real.pi / 3 := by
      have third : Real.arccos (1 / 2) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
      rw [hx, ← third]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    have R0 : (0 : ℝ) < 7 / √3 := by positivity
    have sy : Real.sin (Real.pi / 3 - x) = 5 * √3 / 14 := by
      rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three, cx, sx]
      ring
    let z : ℝ → ℂ := fun t => 0 + ((7 / √3 : ℝ) : ℂ) * unit t
    have hz : ∀ s t, ‖z s - z t‖ = 2 * (7 / √3) * |Real.sin ((t - s) / 2)| :=
      fun s t => norm_on_circle R0 s t
    refine ⟨z 0, z (2 * Real.pi / 3), z (4 * Real.pi / 3), z (2 * Real.pi / 3 + 2 * x), ?_, ?_,
      Or.inl ⟨0, _, _, _, _, _, Complex.ofReal_ne_zero.2 R0.ne', by linarith, by linarith,
        by linarith, by linarith, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · rw [hz, hz]
      ring_nf
    · rw [norm_sub_rev (z (4 * Real.pi / 3)), hz, hz,
        show (4 * Real.pi / 3 - 0) / 2 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
      ring_nf
    · rw [norm_sub_rev, hz, show (2 * Real.pi / 3 + 2 * x - 2 * Real.pi / 3) / 2 = x by ring, sx,
        abs_of_pos (by positivity)]
      field_simp; norm_num
    · rw [hz, show (4 * Real.pi / 3 - (2 * Real.pi / 3 + 2 * x)) / 2 = Real.pi / 3 - x by ring, sy,
        abs_of_pos (by positivity)]
      field_simp; norm_num

end Circle

/-- The map `(x, y) ↦ (x + y, y)`. -/
noncomputable def shear : Plane ≃ᵃ[ℝ] Plane :=
  LinearEquiv.toAffineEquiv
    { toFun := fun v => pt (v 0 + v 1) (v 1)
      map_add' := fun v w => by ext i; fin_cases i <;> simp [pt]; ring
      map_smul' := fun a v => by ext i; fin_cases i <;> simp [pt]; ring
      invFun := fun v => pt (v 0 - v 1) (v 1)
      left_inv := fun v => by ext i; fin_cases i <;> simp [pt]
      right_inv := fun v => by ext i; fin_cases i <;> simp [pt] }

theorem shear_pt (x y : ℝ) : shear (pt x y) = pt (x + y) y := rfl

/-- `ABCD` is a rectangle: a parallelogram with a right angle at `A`. -/
def IsRectangle (A B C D : Plane) : Prop :=
  A ≠ B ∧ A ≠ D ∧ B - A = C - D ∧ ∠ B A D = Real.pi / 2

/-- `S` lies on the three lines from the corners `A, B, C` to the points `D, E, F`. -/
def OnThree (A B C D E F S : Plane) : Prop :=
  S ∈ line[ℝ, A, D] ∧ S ∈ line[ℝ, B, E] ∧ S ∈ line[ℝ, C, F]

/-- The three lines from the corners of a triangle to the midpoints of the opposite sides have exactly
one common point, `(A + B + C) / 3`. -/
theorem medians {A B C : Plane} (h : ThreePoints.Tri A B C) (S : Plane) :
    OnThree A B C (midpoint ℝ B C) (midpoint ℝ C A) (midpoint ℝ A B) S ↔
      S = (3⁻¹ : ℝ) • (A + B + C) := by
  have hD := sub_ne_zero.2 (ThreePoints.tri_iff_det.1 h)
  constructor
  · rintro ⟨h1, h2, -⟩
    obtain ⟨s, rfl⟩ := ThreePoints.mem_line.1 h1
    obtain ⟨t, ht⟩ := ThreePoints.mem_line.1 h2
    have e : ∀ i : Fin 2, B i + t * ((C i + A i) / 2 - B i) = A i + s * ((B i + C i) / 2 - A i) := by
      intro i
      have := congrArg (fun P : Plane => P i) ht
      simp only [AffineMap.lineMap_apply, midpoint_eq_smul_add, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, invOf_eq_inv] at this
      linarith
    have e0 := e 0
    have e1 := e 1
    have hs : s = 2 / 3 := by
      have k1 : ((B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)) * (1 - t - s / 2) = 0 := by
        linear_combination (C 1 - A 1) * e0 - (C 0 - A 0) * e1
      have k2 : ((B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)) * (t / 2 - s / 2) = 0 := by
        linear_combination (B 0 - A 0) * e1 - (B 1 - A 1) * e0
      have k3 := (mul_eq_zero.1 k1).resolve_left hD
      have k4 := (mul_eq_zero.1 k2).resolve_left hD
      linarith
    rw [hs, AffineMap.lineMap_apply, midpoint_eq_smul_add, vsub_eq_sub, vadd_eq_add, invOf_eq_inv]
    module
  · rintro rfl
    refine ⟨ThreePoints.mem_line.2 ⟨2 / 3, ?_⟩, ThreePoints.mem_line.2 ⟨2 / 3, ?_⟩,
      ThreePoints.mem_line.2 ⟨2 / 3, ?_⟩⟩ <;>
    · rw [AffineMap.lineMap_apply, midpoint_eq_smul_add, vsub_eq_sub, vadd_eq_add, invOf_eq_inv]
      module

/-- `without-any-length`: take a figure as in the theorem and apply a map to all of its points. After
every affine map of the plane with an inverse, the midpoints of the sides of a quadrilateral are still
the corners of a parallelogram, and the three lines of a triangle still meet in exactly one point. The
map `(x, y) ↦ (x + y, y)` is such a map, but after it the diagonals of a rectangle need not be equally
long, and a diameter of a circle need not be seen at a right angle, though both hold before.
Here a flat parallelogram is allowed: `I, J, K, L` are its corners if `J - I = K - L`. The equations of the
explanation hold in every real vector space, the common point is `(A + B + C) / 3`, and the square of the
explanation has diagonals of the lengths `√5` and `1` after the map. The map changes lengths and
angles. -/
theorem without_any_length :
    (∀ (f : Plane ≃ᵃ[ℝ] Plane) (A B C D I J K L : Plane), I = midpoint ℝ A B → J = midpoint ℝ B C →
      K = midpoint ℝ C D → L = midpoint ℝ D A → J - I = K - L ∧ f J - f I = f K - f L) ∧
    ((∀ A B C D : Plane, IsRectangle A B C D → dist A C = dist B D) ∧
      ¬ ∀ A B C D : Plane, IsRectangle A B C D →
        dist (shear A) (shear C) = dist (shear B) (shear D)) ∧
    (∀ (f : Plane ≃ᵃ[ℝ] Plane) (A B C D E F : Plane), ThreePoints.Tri A B C → D = midpoint ℝ B C →
      E = midpoint ℝ C A → F = midpoint ℝ A B → (∃! S, OnThree A B C D E F S) ∧
      (∃! S, OnThree (f A) (f B) (f C) (f D) (f E) (f F) S) ∧
      OnThree A B C D E F ((3⁻¹ : ℝ) • (A + B + C))) ∧
    ((∀ A B P : Plane, A ≠ B → dist P (midpoint ℝ A B) = dist A (midpoint ℝ A B) →
        P ∉ line[ℝ, A, B] → ∠ A P B = Real.pi / 2) ∧
      ¬ ∀ A B P : Plane, A ≠ B → dist P (midpoint ℝ A B) = dist A (midpoint ℝ A B) →
        P ∉ line[ℝ, A, B] → ∠ (shear A) (shear P) (shear B) = Real.pi / 2) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (a b c d : V),
      (1 / 2 : ℝ) • (b + c) - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (c - a) ∧
      (1 / 2 : ℝ) • (c - a) = (1 / 2 : ℝ) • (c + d) - (1 / 2 : ℝ) • (d + a)) ∧
    ((∀ x y : ℝ, shear (pt x y) = pt (x + y) y) ∧
      IsRectangle (pt 0 0) (pt 1 0) (pt 1 1) (pt 0 1) ∧
      dist (shear (pt 0 0)) (shear (pt 1 1)) = √5 ∧ dist (shear (pt 1 0)) (shear (pt 0 1)) = 1 ∧
      ¬ IsRectangle (shear (pt 0 0)) (shear (pt 1 0)) (shear (pt 1 1)) (shear (pt 0 1))) := by
  have r0 : IsRectangle (pt 0 0) (pt 1 0) (pt 1 1) (pt 0 1) :=
    ⟨by simp [pt_inj], by simp [pt_inj], by rw [pt_sub, pt_sub]; norm_num, right_pt (by norm_num)⟩
  have d1 : dist (shear (pt 0 0)) (shear (pt 1 1)) = √5 := by
    rw [shear_pt, shear_pt, dist_eq_iff_sq (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  have d2 : dist (shear (pt 1 0)) (shear (pt 0 1)) = 1 := by
    rw [shear_pt, shear_pt, dist_eq_iff_sq zero_le_one]
    norm_num
  have d12 : (√5 : ℝ) ≠ 1 := by
    intro h
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    rw [h] at this
    norm_num at this
  have diag : ∀ A B C D : Plane, IsRectangle A B C D → dist A C = dist B D := by
    rintro A B C D ⟨-, -, h1, h2⟩
    have h3 : ⟪B - A, D - A⟫ = 0 :=
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 h2
    have h4 : C - A = (B - A) + (D - A) := by rw [h1]; abel
    have h5 : B - D = (B - A) - (D - A) := by abel
    rw [dist_comm, dist_eq_norm, dist_eq_norm, h4, h5,
      ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_add_sq_real,
      norm_sub_sq_real (B - A) (D - A), h3]
    ring
  have par : ∀ A B C D : Plane,
      midpoint ℝ B C - midpoint ℝ A B = midpoint ℝ C D - midpoint ℝ D A := by
    intro A B C D
    simp only [midpoint_eq_smul_add]
    module
  have mid : ∀ (f : Plane ≃ᵃ[ℝ] Plane) (A B : Plane), f (midpoint ℝ A B) = midpoint ℝ (f A) (f B) :=
    fun f A B => f.toAffineMap.map_midpoint A B
  refine ⟨?_, ⟨diag, fun h => d12 (d1.symm.trans ((h _ _ _ _ r0).trans d2))⟩, ?_, ⟨?_, ?_⟩, ?_,
    shear_pt, r0, d1, d2, fun h => d12 (d1.symm.trans ((diag _ _ _ _ h).trans d2))⟩
  · rintro f A B C D I J K L rfl rfl rfl rfl
    exact ⟨par A B C D, by simp only [mid]; exact par _ _ _ _⟩
  · rintro f A B C D E F h rfl rfl rfl
    have h' : ThreePoints.Tri (f A) (f B) (f C) := by
      intro hc
      obtain ⟨P, v, hP⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).1 hc
      refine h ((collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).2 ⟨f.symm P, f.symm.linear v, ?_⟩)
      intro Q hQ
      obtain ⟨r, hr⟩ := hP (f Q) (by
        rcases hQ with rfl | rfl | rfl <;> simp)
      refine ⟨r, ?_⟩
      rw [← map_smul, ← AffineEquiv.map_vadd, ← hr, AffineEquiv.symm_apply_apply]
    simp only [mid]
    exact ⟨⟨_, (medians h _).2 rfl, fun S hS => (medians h S).1 hS⟩,
      ⟨_, (medians h' _).2 rfl, fun S hS => (medians h' S).1 hS⟩, (medians h _).2 rfl⟩
  · intro A B P _ hP _
    exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1
      ((Lessons.First.G1Motions.RightAngle.part_a (V := Plane) A B P).2 hP)
  · intro h
    have hM : midpoint ℝ (pt (-1) 0) (pt 1 0) = pt 0 0 := by
      rw [midpoint_eq_smul_add, pt_add, smul_pt]
      norm_num
    have h1 := h (pt (-1) 0) (pt 1 0) (pt 0 1) (by rw [ne_eq, pt_inj]; norm_num)
      (by rw [hM]; exact dist_of_sq dist_nonneg (by rw [dist_sq, dist_sq]; norm_num)) (by
        intro hl
        obtain ⟨t, ht⟩ := ThreePoints.mem_line.1 hl
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, pt_sub, smul_pt, pt_add, pt_inj] at ht
        have := ht.2
        norm_num at this)
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub, shear_pt, shear_pt, shear_pt, pt_sub, pt_sub, inner_pt] at h1
    norm_num at h1
  · intro V _ _ a b c d
    constructor <;> module

end Arche.Drills.Items.SquaredPaper
