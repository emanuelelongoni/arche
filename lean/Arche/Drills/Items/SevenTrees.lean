import Arche.Drills.Items.ThreePoints
import Arche.Lessons.First.G1Motions.Congruence
import Arche.Lessons.First.G1Motions.Isometry
import Arche.Lessons.First.G1Motions.Quadrilaterals

set_option autoImplicit false

namespace Arche.Drills.Items.SevenTrees

/-!
Certificates for the drills of `library/drills/dev.geo.motions.isometry.seven-trees.yaml`.

The Euclidean plane is `Plane`, that is, `EuclideanSpace ℝ (Fin 2)`, and `pt x y` is its point with
the coordinates `x` and `y`. `KeepsDistances f` says that `f` keeps the distance of any two points, and
Mathlib's `Isometry f` says the same (`isometry_iff`). `reflect n M` is the reflection
`P ↦ P - 2 (n · (P - M)) / (n · n) n`, and `IsReflectionIn s H` says that `s` is the reflection in the
hyperplane `H`; in the plane this is a line. `line[ℝ, A, B]` is the line through `A` and `B`.
-/

open Arche.Lessons.First.G1Motions.Bisector Arche.Lessons.First.G1Motions.Congruence
open Arche.Lessons.First.G1Motions.Isometry (KeepsDistances exists_linearPart two_inner)
open Arche.Lessons.First.G1Motions.Quadrilaterals (Plane pt dist_sq dist_of_sq
  one_diagonal_not_enough)
open Arche.Lessons.First.G1Affine.Meet (flat mem_flat self_mem_flat)
open Arche.Lessons.First.G1Affine.Frames (HasDim)

/-! ### Tools -/

/-- The two ways to say that a map keeps distances. -/
theorem isometry_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} :
    Isometry f ↔ KeepsDistances f := isometry_iff_dist_eq

/-- Every point of the plane is given by its coordinates. -/
theorem eq_pt (P : Plane) : P = pt (P 0) (P 1) := by ext i; fin_cases i <;> rfl

theorem pt_inj {x y x' y' : ℝ} : pt x y = pt x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨congrArg (fun P : Plane => P 0) h, congrArg (fun P : Plane => P 1) h⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

theorem pt_sub (x y x' y' : ℝ) : pt x y - pt x' y' = pt (x - x') (y - y') := by
  ext i; fin_cases i <;> simp [pt]

theorem pt_add (x y x' y' : ℝ) : pt x y + pt x' y' = pt (x + x') (y + y') := by
  ext i; fin_cases i <;> simp [pt]

theorem smul_pt (c x y : ℝ) : c • pt x y = pt (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [pt]

theorem inner_pt (x y x' y' : ℝ) : ⟪pt x y, pt x' y'⟫ = x * x' + y * y' := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem norm_pt_sq (x y : ℝ) : ‖pt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pt]; ring

/-- A distance in the plane, from its square. -/
theorem dist_eq_iff_sq {x y x' y' d : ℝ} (hd : 0 ≤ d) :
    dist (pt x y) (pt x' y') = d ↔ (x - x') ^ 2 + (y - y') ^ 2 = d ^ 2 := by
  rw [← dist_sq]
  exact ⟨fun h => by rw [h], dist_of_sq hd⟩

/-- The reflection in coordinates. -/
theorem reflect_pt (a b p q x y : ℝ) : reflect (pt a b) (pt p q) (pt x y) =
    pt (x - 2 * ((a * (x - p) + b * (y - q)) / (a * a + b * b)) * a)
      (y - 2 * ((a * (x - p) + b * (y - q)) / (a * a + b * b)) * b) := by
  rw [reflect, vsub_eq_sub, vadd_eq_add, pt_sub, inner_pt, inner_pt, smul_pt, pt_add]
  congr 1 <;> ring

theorem hasDim_plane : HasDim ℝ Plane 2 := ⟨inferInstance, by simp⟩

/-- Isometries of the plane that agree at three points on no line are equal. -/
theorem eq_of_three {f g : Plane → Plane} (hf : Isometry f) (hg : Isometry g) {A B C : Plane}
    (h : ¬ Collinear ℝ {A, B, C}) (hA : f A = g A) (hB : f B = g B) (hC : f C = g C) : f = g := by
  refine eq_of_frame hasDim_plane (F := ![A, B, C]) (ThreePoints.independent_iff.2 h) hf hg ?_
  intro i
  fin_cases i
  exacts [hA, hB, hC]

/-- The line through `A` and `B` as the flat `A + ℝ (B - A)`. -/
theorem line_eq_flat (A B : Plane) :
    (line[ℝ, A, B] : Set Plane) = flat A (Submodule.span ℝ {B -ᵥ A}) := by
  ext C
  rw [SetLike.mem_coe, ThreePoints.mem_line, mem_flat, Submodule.mem_span_singleton]
  refine exists_congr fun r => ?_
  rw [AffineMap.lineMap_apply, eq_comm, eq_vadd_iff_vsub_eq, eq_comm]

/-- In the plane there is a reflection in the line through two different points, and there is a point
outside of this line. -/
theorem exists_line_reflection {A B : Plane} (h : A ≠ B) :
    (∃ s : Plane → Plane, IsReflectionIn s (line[ℝ, A, B] : Set Plane)) ∧
    ∃ C : Plane, ¬ Collinear ℝ {A, B, C} := by
  have hU : Module.finrank ℝ (Submodule.span ℝ {B -ᵥ A}) + 1 = Module.finrank ℝ Plane := by
    rw [finrank_span_singleton (vsub_ne_zero.2 h.symm)]; simp
  rw [line_eq_flat]
  refine ⟨exists_reflection A hU, ?_⟩
  obtain ⟨n, hn, hn'⟩ := exists_normal hU
  refine ⟨n +ᵥ A, fun hc => inner_self_ne hn ?_⟩
  have h1 : n +ᵥ A ∈ (line[ℝ, A, B] : Set Plane) :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h
  rw [line_eq_flat, mem_flat, vadd_vsub] at h1
  exact (hn' n).1 h1

/-- A reflection leaves alone exactly the points of its mirror. -/
theorem fixed_iff {s : Plane → Plane} {H : Set Plane} (hs : IsReflectionIn s H) (P : Plane) :
    s P = P ↔ P ∈ H := by
  obtain ⟨n, M, hn, rfl, rfl⟩ := hs
  exact reflect_eq_iff hn M P

theorem isometry_of {s : Plane → Plane} {H : Set Plane} (hs : IsReflectionIn s H) : Isometry s := by
  obtain ⟨n, M, hn, -, rfl⟩ := hs
  exact isometry_reflect hn M

/-- A reflection is given by any vector in the direction of its normal and any point of its mirror. -/
theorem reflect_change {n : Plane} {M M' : Plane} {c : ℝ} (hc : c ≠ 0)
    (hM : M' ∈ mirror n M) : reflect (c • n) M' = reflect n M := by
  funext R
  have h : ⟪n, R -ᵥ M⟫ = ⟪n, R -ᵥ M'⟫ := by
    rw [← vsub_add_vsub_cancel R M' M, inner_add_right, (hM : ⟪n, M' -ᵥ M⟫ = 0), add_zero]
  rw [reflect, reflect, h, smul_smul, inner_smul_left, inner_smul_left, inner_smul_right]
  congr 2
  simp only [conj_trivial]
  field_simp

/-- There is only one reflection that sends `A` to another point `B`: the one in the mirror between
`A` and `B`. -/
theorem reflect_unique {n M A B : Plane} (hn : n ≠ 0) (hAB : A ≠ B) (h : reflect n M A = B) :
    reflect n M = reflect (B -ᵥ A) (midpoint ℝ A B) ∧
      mirror n M = {P | dist P A = dist P B} := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, B -ᵥ A = c • n := ⟨_, by rw [← h, reflect, vadd_vsub]⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, vsub_eq_zero_iff_eq] at hc
    exact hAB hc.symm
  have hmid : midpoint ℝ A B ∈ mirror n M := by
    have h1 := inner_reflect hn M A
    rw [h] at h1
    have h2 : midpoint ℝ A B -ᵥ M = (1 / 2 : ℝ) • ((A -ᵥ M) + (B -ᵥ M)) := by
      rw [midpoint_vsub]; norm_num
    rw [mirror, Set.mem_ofPred_eq, h2, inner_smul_right, inner_add_right, h1]
    ring
  have e : reflect n M = reflect (B -ᵥ A) (midpoint ℝ A B) := by
    rw [hc, reflect_change hc0 hmid]
  refine ⟨e, Set.ext fun P => ?_⟩
  rw [← reflect_eq_iff hn, e, reflect_eq_iff (vsub_ne_zero.2 hAB.symm)]
  exact (dist_eq_iff A B P).symm

/-- A reflection that leaves two different points alone is the reflection in the line through them. -/
theorem eq_line_reflection {s : Plane → Plane} {A B n M : Plane}
    (hs : IsReflectionIn s (line[ℝ, A, B] : Set Plane)) (hn : n ≠ 0)
    (hA : reflect n M A = A) (hB : reflect n M B = B) : reflect n M = s := by
  rw [reflect_eq_iff hn] at hA hB
  have hBA : ⟪n, B -ᵥ A⟫ = 0 := by
    rw [← vsub_sub_vsub_cancel_right B A M, inner_sub_right, (hA : ⟪n, A -ᵥ M⟫ = 0),
      (hB : ⟪n, B -ᵥ M⟫ = 0), sub_zero]
  rw [line_eq_flat] at hs
  rw [(reflect_eq_of_normal hs hn fun u hu => ?_).2 A (self_mem_flat _ _)]
  · simpa using (reflect_change one_ne_zero hA).symm
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [inner_smul_right, hBA, mul_zero]

/-- A right angle at `A` with two sides that are not `0`: the three points are on no line. -/
theorem not_collinear_of_right {A B C : Plane} (hB : B ≠ A) (hC : C ≠ A)
    (h : ⟪B - A, C - A⟫ = 0) : ¬ Collinear ℝ {A, B, C} := by
  rw [collinear_iff_of_mem (p₀ := A) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨t, ht⟩ := hv C (by simp)
  have hr' : B - A = r • v := by rw [hr, vadd_eq_add, add_sub_cancel_right]
  have ht' : C - A = t • v := by rw [ht, vadd_eq_add, add_sub_cancel_right]
  rw [hr', ht', real_inner_smul_left, real_inner_smul_right] at h
  rcases mul_eq_zero.1 h with h | h
  · exact hB (sub_eq_zero.1 (by rw [hr', h, zero_smul]))
  rcases mul_eq_zero.1 h with h | h
  · exact hC (sub_eq_zero.1 (by rw [ht', h, zero_smul]))
  · exact hB (sub_eq_zero.1 (by rw [hr', inner_self_eq_zero.1 h, smul_zero]))

/-! ### Lengths and angles -/

/-- Drill `dev.geo.motions.isometry.seven-trees/from-three-lengths`, for two vectors of any Euclidean
space: `v · w = -1` and `|v + w|² = 32`, by the calculation of the explanation. The length of the sum
is not the sum `8` of the lengths. In the plane there are two such vectors. -/
theorem from_three_lengths {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (∀ v w : V, ‖v‖ = 3 → ‖w‖ = 5 → ‖v - w‖ = 6 →
      (⟪v, w⟫ = -1 ∧ ‖v + w‖ ^ 2 = 32) ∧
      (2 * ⟪v, w⟫ = 9 + 25 - 36 ∧ ‖v + w‖ ^ 2 = 9 + 2 * ⟪v, w⟫ + 25) ∧ ‖v + w‖ ≠ ‖v‖ + ‖w‖) ∧
    ∃ v w : Plane, ‖v‖ = 3 ∧ ‖w‖ = 5 ∧ ‖v - w‖ = 6 := by
  constructor
  · intro v w hv hw hd
    have h1 := two_inner v w
    have h2 := norm_add_sq_real v w
    rw [hv, hw, hd] at h1
    rw [hv, hw] at h2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_⟩
    rw [h, hv, hw] at h2
    linarith
  · have hs : √(224 / 9 : ℝ) ^ 2 = 224 / 9 := Real.sq_sqrt (by norm_num)
    have key : ∀ (x y d : ℝ), 0 ≤ d → x ^ 2 + y ^ 2 = d ^ 2 → ‖pt x y‖ = d := fun x y d hd h =>
      (pow_left_inj₀ (norm_nonneg _) hd two_ne_zero).1 (by rw [norm_pt_sq, h])
    refine ⟨pt 3 0, pt (-1 / 3) (√(224 / 9)), key _ _ _ (by norm_num) (by norm_num),
      key _ _ _ (by norm_num) (by rw [hs]; norm_num), ?_⟩
    rw [pt_sub]
    exact key _ _ _ (by norm_num) (by rw [zero_sub, neg_sq, hs]; norm_num)

section Corners

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- The inner product of two sides of a triangle at the corner `A`, from the three lengths. -/
theorem corner (A B C : X) :
    2 * ⟪B -ᵥ A, C -ᵥ A⟫ = dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2 := by
  rw [two_inner, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V,
    ← dist_eq_norm_vsub V, dist_comm B A, dist_comm C A]

/-- Two vectors are perpendicular exactly when `|v|² + |w|² = |v - w|²`. -/
theorem perpendicular_iff (v w : V) : ⟪v, w⟫ = 0 ↔ ‖v‖ ^ 2 + ‖w‖ ^ 2 = ‖v - w‖ ^ 2 := by
  have h := two_inner v w
  constructor <;> intro h' <;> linarith

/-- A distance in space, from its square. -/
theorem dist_space {x y z x' y' z' d : ℝ} (hd : 0 ≤ d)
    (h : (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2 = d ^ 2) :
    dist (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) !₂[x', y', z'] = d := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hd, ← h]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- Drill `dev.geo.motions.isometry.seven-trees/which-corner-is-right`. With the
distances `|AB| = 12`, `|AC| = 5`, `|BC| = 13`, `|AD| = 9`, `|BD| = 15`, `|CD| = 9` the first and the
second pair are perpendicular, and the other two are not. At `A` we have `144 + 25 = 169` and
`144 + 81 = 225`, but `25 + 81 ≠ 81`. At `C` we have `25 + 169 ≠ 144`. There are four such points in
space. -/
theorem which_corner_is_right :
    (∀ A B C D : X, dist A B = 12 → dist A C = 5 → dist B C = 13 → dist A D = 9 → dist B D = 15 →
      dist C D = 9 →
      ⟪B -ᵥ A, C -ᵥ A⟫ = 0 ∧ ⟪B -ᵥ A, D -ᵥ A⟫ = 0 ∧ ⟪C -ᵥ A, D -ᵥ A⟫ ≠ 0 ∧
        ⟪A -ᵥ C, B -ᵥ C⟫ ≠ 0) ∧
    (∀ v w : V, ⟪v, w⟫ = 0 ↔ ‖v‖ ^ 2 + ‖w‖ ^ 2 = ‖v - w‖ ^ 2) ∧
    ((12 ^ 2 + 5 ^ 2 : ℝ) = 13 ^ 2 ∧ (12 ^ 2 + 9 ^ 2 : ℝ) = 15 ^ 2 ∧ (5 ^ 2 + 9 ^ 2 : ℝ) ≠ 9 ^ 2 ∧
      (5 ^ 2 + 13 ^ 2 : ℝ) ≠ 12 ^ 2) ∧
    ∃ A B C D : EuclideanSpace ℝ (Fin 3), dist A B = 12 ∧ dist A C = 5 ∧ dist B C = 13 ∧
      dist A D = 9 ∧ dist B D = 15 ∧ dist C D = 9 := by
  refine ⟨fun A B C D hAB hAC hBC hAD hBD hCD => ?_, perpendicular_iff, by norm_num, ?_⟩
  · have h1 := corner (V := V) A B C
    have h2 := corner (V := V) A B D
    have h3 := corner (V := V) A C D
    have h4 := corner (V := V) C A B
    rw [dist_comm C A, dist_comm C B] at h4
    simp only [hAB, hAC, hBC, hAD, hBD, hCD] at h1 h2 h3 h4
    refine ⟨by linarith, by linarith, fun h => ?_, fun h => ?_⟩
    · rw [h] at h3; norm_num at h3
    · rw [h] at h4; norm_num at h4
  · have hs : √(299 / 4 : ℝ) ^ 2 = 299 / 4 := Real.sq_sqrt (by norm_num)
    refine ⟨!₂[0, 0, 0], !₂[12, 0, 0], !₂[0, 5, 0], !₂[0, 5 / 2, √(299 / 4)], ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine dist_space (by norm_num) ?_ <;>
      simp only [zero_sub, neg_sq, hs] <;> norm_num

end Corners

/-! ### Does it keep distances? -/

/-- `(x, y) ↦ (y, x)` -/
def swap (P : Plane) : Plane := pt (P 1) (P 0)

/-- `(x, y) ↦ (x, y + |x|)` -/
def bend (P : Plane) : Plane := pt (P 0) (P 1 + |P 0|)

/-- `t ↦ (3/5 t, 4/5 t)`, from the Euclidean line to the plane -/
noncomputable def slope (t : ℝ) : Plane := pt (3 / 5 * t) (4 / 5 * t)

/-- `(x, y) ↦ (1 - x, y)` -/
def turnOver (P : Plane) : Plane := pt (1 - P 0) (P 1)

/-- `(x, y) ↦ (x + y, x - y)` -/
def sumDiff (P : Plane) : Plane := pt (P 0 + P 1) (P 0 - P 1)

/-- Drill `dev.geo.motions.isometry.seven-trees/which-keep-distances`. The maps 0, 2 and 3 keep the
distance of any two points, and the maps 1 and 4 do not. Then the values of the explanation: the points
`(0, 0)` and `(1, 0)` have the distance `1`, and their images under map 1 and under map 4 have the
distance `√2`. -/
theorem which_keep_distances :
    (KeepsDistances swap ∧ ¬ KeepsDistances bend ∧ KeepsDistances slope ∧ KeepsDistances turnOver ∧
      ¬ KeepsDistances sumDiff) ∧
    (∀ s t : ℝ, |3 / 5 * (s - t)| ^ 2 + |4 / 5 * (s - t)| ^ 2 = |s - t| ^ 2) ∧
    (bend (pt (-1) 0) = pt (-1) 1 ∧ bend (pt 1 0) = pt 1 1 ∧ bend (pt 0 0) = pt 0 0) ∧
    (sumDiff (pt 0 0) = pt 0 0 ∧ sumDiff (pt 1 0) = pt 1 1) ∧
    dist (pt 1 0) (pt 0 0) = 1 ∧ dist (pt 1 1) (pt 0 0) = √2 := by
  have b1 : bend (pt 1 0) = pt 1 1 := by simp [bend, pt]
  have b0 : bend (pt 0 0) = pt 0 0 := by simp [bend, pt]
  have c1 : sumDiff (pt 1 0) = pt 1 1 := by simp [sumDiff, pt]
  have c0 : sumDiff (pt 0 0) = pt 0 0 := by simp [sumDiff, pt]
  have d1 : dist (pt 1 0) (pt 0 0) = 1 := (dist_eq_iff_sq (by norm_num)).2 (by norm_num)
  have d2 : dist (pt 1 1) (pt 0 0) = √2 :=
    (dist_eq_iff_sq (by positivity)).2 (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have ne : √2 ≠ (1 : ℝ) := by
    intro h
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [h] at this
    norm_num at this
  have sq : ∀ s t : ℝ, |3 / 5 * (s - t)| ^ 2 + |4 / 5 * (s - t)| ^ 2 = |s - t| ^ 2 := by
    intro s t; simp only [sq_abs]; ring
  refine ⟨⟨fun P Q => ?_, fun h => ne ?_, fun s t => ?_, fun P Q => ?_, fun h => ne ?_⟩, sq,
    ⟨by simp [bend, pt], b1, b0⟩, ⟨c0, c1⟩, d1, d2⟩
  · refine dist_of_sq dist_nonneg ?_
    conv_rhs => rw [eq_pt P, eq_pt Q]
    rw [swap, swap, dist_sq, dist_sq]; ring
  · have := h (pt 1 0) (pt 0 0)
    rwa [b1, b0, d1, d2] at this
  · refine dist_of_sq dist_nonneg ?_
    rw [slope, slope, dist_sq, Real.dist_eq, ← sq s t]
    simp only [sq_abs]; ring
  · refine dist_of_sq dist_nonneg ?_
    conv_rhs => rw [eq_pt P, eq_pt Q]
    rw [turnOver, turnOver, dist_sq, dist_sq]; ring
  · have := h (pt 1 0) (pt 0 0)
    rwa [c1, c0, d1, d2] at this

/-- Drill `dev.geo.motions.isometry.seven-trees/two-values`. Every map from the line to the plane that
keeps distances and has the two given values sends `10` to `(7, 10)` and `-5` to `(-2, -2)`. It has a
linear part, and so equal steps give equal steps. There is such a map. The step `(3, 4)` has the length
`5`. -/
theorem two_values :
    (∀ f : ℝ → Plane, KeepsDistances f → f 0 = pt 1 2 → f 5 = pt 4 6 →
      f 10 = pt 7 10 ∧ f (-5) = pt (-2) (-2)) ∧
    (∀ f : ℝ → Plane, KeepsDistances f → ∃ L : ℝ →ₗ[ℝ] Plane, ∀ t v, f (t + v) = f t + L v) ∧
    (pt 4 6 - pt 1 2 = pt 3 4 ∧ ‖pt 3 4‖ = 5 ∧ pt 4 6 + pt 3 4 = pt 7 10 ∧
      pt 1 2 - pt 3 4 = pt (-2) (-2)) ∧
    ∃ f : ℝ → Plane, KeepsDistances f ∧ f 0 = pt 1 2 ∧ f 5 = pt 4 6 := by
  have aff : ∀ f : ℝ → Plane, KeepsDistances f →
      ∃ L : ℝ →ₗ[ℝ] Plane, ∀ t v, f (t + v) = f t + L v := by
    intro f hf
    obtain ⟨L, hL, -⟩ := exists_linearPart hf
    refine ⟨L, fun t v => ?_⟩
    have := hL t v
    rwa [vadd_eq_add, vadd_eq_add, add_comm v t, add_comm (L v)] at this
  have e1 : pt 4 6 - pt 1 2 = pt 3 4 := by rw [pt_sub]; norm_num
  have e2 : pt 4 6 + pt 3 4 = pt 7 10 := by rw [pt_add]; norm_num
  have e3 : pt 1 2 - pt 3 4 = pt (-2) (-2) := by rw [pt_sub]; norm_num
  refine ⟨fun f hf h0 h5 => ?_, aff, ⟨e1, ?_, e2, e3⟩, ?_⟩
  · obtain ⟨L, hL⟩ := aff f hf
    have h1 := hL 0 5
    have h2 := hL 5 5
    have h3 := hL (-5) 5
    norm_num only at h1 h2 h3
    rw [h0, h5] at h1
    have hL5 : L 5 = pt 3 4 := by rw [← e1, h1, add_sub_cancel_left]
    exact ⟨by rw [h2, h5, hL5, e2], by rw [← e3, ← h0, h3, hL5, add_sub_cancel_right]⟩
  · refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [norm_pt_sq]; norm_num
  · refine ⟨fun t => pt (1 + 3 / 5 * t) (2 + 4 / 5 * t), fun s t => dist_of_sq dist_nonneg ?_,
      by norm_num, by norm_num⟩
    rw [dist_sq, Real.dist_eq, sq_abs]; ring

/-! ### The mirror between two points -/

/-- Drill `dev.geo.motions.isometry.seven-trees/find-the-mirror`. For a set `H` of points of the plane,
the reflection in `H` exists and exchanges `(1, 0)` and `(3, 4)` exactly when `H` is the line
`x + 2y = 6`. The other three lines are different from it. Then the explanation: the midpoint is
`(2, 2)`, the vector from the one point to the other is `(2, 4)`, and the line has the equation
`2 (x - 2) + 4 (y - 2) = 0`; it consists of the points with equal distances from both. Then the notes:
line 1 goes through both points; the midpoint is not on line 2; it is on line 3, but the vector `(2, 1)`
along line 3 is not perpendicular to `(2, 4)`. -/
theorem find_the_mirror :
    (∀ H : Set Plane, (∃ s : Plane → Plane, IsReflectionIn s H ∧ s (pt 1 0) = pt 3 4 ∧
      s (pt 3 4) = pt 1 0) ↔ H = {P | P 0 + 2 * P 1 = 6}) ∧
    ({P : Plane | 2 * P 0 - P 1 = 2} ≠ {P | P 0 + 2 * P 1 = 6} ∧
      {P : Plane | P 0 + 2 * P 1 = 1} ≠ {P | P 0 + 2 * P 1 = 6} ∧
      {P : Plane | P 0 - 2 * P 1 = -2} ≠ {P | P 0 + 2 * P 1 = 6}) ∧
    (midpoint ℝ (pt 1 0) (pt 3 4) = pt 2 2 ∧ pt 3 4 - pt 1 0 = pt 2 4 ∧
      (∀ x y : ℝ, 2 * (x - 2) + 4 * (y - 2) = 0 ↔ x + 2 * y = 6) ∧
      {P : Plane | dist P (pt 1 0) = dist P (pt 3 4)} = {P | P 0 + 2 * P 1 = 6}) ∧
    (pt 1 0 ∈ {P : Plane | 2 * P 0 - P 1 = 2} ∧ pt 3 4 ∈ {P : Plane | 2 * P 0 - P 1 = 2}) ∧
    pt 2 2 ∉ {P : Plane | P 0 + 2 * P 1 = 1} ∧
    ({P : Plane | P 0 - 2 * P 1 = -2} = {P | ∃ t : ℝ, P = pt 2 2 + t • pt 2 1} ∧
      ⟪pt 2 1, pt 2 4⟫ ≠ 0) := by
  have hne : pt 1 0 ≠ pt 3 4 := by rw [Ne, pt_inj]; norm_num
  have x0 : ∀ x y : ℝ, (pt x y) 0 = x := fun _ _ => rfl
  have x1 : ∀ x y : ℝ, (pt x y) 1 = y := fun _ _ => rfl
  have hset : {P : Plane | dist P (pt 1 0) = dist P (pt 3 4)} = {P | P 0 + 2 * P 1 = 6} := by
    ext P
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, eq_pt P, dist_sq,
      dist_sq, x0, x1]
    constructor <;> intro h <;> linarith
  refine ⟨fun H => ⟨?_, ?_⟩, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨?_, ?_, ?_, hset⟩, ⟨?_, ?_⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨s, ⟨n, M, hn, rfl, rfl⟩, h, -⟩
    rw [(reflect_unique hn hne h).2, hset]
  · rintro rfl
    obtain ⟨-, h1, -, -, h2, -, h3⟩ := bisector.1 _ _ hne
    refine ⟨_, ⟨_, _, vsub_ne_zero.2 hne.symm, hset.symm.trans h1, rfl⟩, h3, ?_⟩
    have := congrFun h2 (pt 1 0)
    rwa [Function.comp_apply, h3] at this
  · have : pt 1 0 ∈ {P : Plane | P 0 + 2 * P 1 = 6} := h ▸ (by simp [pt])
    norm_num [pt] at this
  · have : pt 1 0 ∈ {P : Plane | P 0 + 2 * P 1 = 6} := h ▸ (by simp [pt])
    norm_num [pt] at this
  · have : pt (-2) 0 ∈ {P : Plane | P 0 + 2 * P 1 = 6} := h ▸ (by simp [pt])
    norm_num [pt] at this
  · rw [midpoint_eq_smul_add, pt_add, smul_pt, pt_inj]; norm_num
  · rw [pt_sub]; norm_num
  · intro x y; constructor <;> intro h <;> linarith
  · norm_num [pt]
  · norm_num [pt]
  · norm_num [pt]
  · ext P
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨P 1 - 2, ?_⟩
      rw [smul_pt, pt_add]
      refine (eq_pt P).trans (pt_inj.2 ⟨by linarith, by ring⟩)
    · rintro ⟨t, rfl⟩
      rw [smul_pt, pt_add, x0, x1]; ring
  · rw [inner_pt]; norm_num

/-- Drill `dev.geo.motions.isometry.seven-trees/where-does-it-go`. Every reflection of the plane that
exchanges `(0, 0)` and `(2, 4)` sends `(10, 0)` to `(8, -4)`, and there is such a reflection. Then the
numbers of the explanation. -/
theorem where_does_it_go :
    (∀ s : Plane → Plane, IsReflection (V := Plane) s → s (pt 0 0) = pt 2 4 ∧ s (pt 2 4) = pt 0 0 →
      s (pt 10 0) = pt 8 (-4)) ∧
    (∃ s : Plane → Plane, IsReflection (V := Plane) s ∧ s (pt 0 0) = pt 2 4 ∧
      s (pt 2 4) = pt 0 0) ∧
    (midpoint ℝ (pt 0 0) (pt 2 4) = pt 1 2 ∧ ⟪pt 2 4, pt 10 0 - pt 1 2⟫ = 10 ∧
      ⟪pt 2 4, pt 2 4⟫ = 20 ∧ pt 10 0 - (2 * (10 / 20) : ℝ) • pt 2 4 = pt 8 (-4)) ∧
    dist (pt 10 0) (pt 0 0) = 10 ∧ dist (pt 8 (-4)) (pt 2 4) = 10 := by
  have hne : pt 0 0 ≠ pt 2 4 := by rw [Ne, pt_inj]; norm_num
  have hM : midpoint ℝ (pt 0 0) (pt 2 4) = pt 1 2 := by
    rw [midpoint_eq_smul_add, pt_add, smul_pt, pt_inj]; norm_num
  have hn : pt 2 4 -ᵥ pt 0 0 = pt 2 4 := by rw [vsub_eq_sub, pt_sub]; norm_num
  have h0 : pt 2 4 ≠ 0 := by rw [← hn]; exact vsub_ne_zero.2 hne.symm
  refine ⟨?_, ⟨reflect (pt 2 4) (pt 1 2), ⟨_, _, h0, rfl⟩, ?_, ?_⟩, ⟨hM, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro s ⟨n, M, hn', rfl⟩ ⟨h, -⟩
    rw [(reflect_unique hn' hne h).1, hn, hM, reflect_pt, pt_inj]; norm_num
  · rw [reflect_pt, pt_inj]; norm_num
  · rw [reflect_pt, pt_inj]; norm_num
  · rw [pt_sub, inner_pt]; norm_num
  · rw [inner_pt]; norm_num
  · rw [smul_pt, pt_sub, pt_inj]; norm_num
  · exact (dist_eq_iff_sq (by norm_num)).2 (by norm_num)
  · exact (dist_eq_iff_sq (by norm_num)).2 (by norm_num)

/-! ### How many, and how many ways? -/

/-- The isometries of the plane that send `A` to `A'` and `B` to `B'`. -/
def isos (A B A' B' : Plane) : Set (Plane → Plane) := {f | Isometry f ∧ f A = A' ∧ f B = B'}

/-- If `A ≠ B` and the distances agree, there are exactly two such isometries: some `g`, and `g`
followed by the reflection in the line through `A'` and `B'`. -/
theorem isos_eq {A B A' B' : Plane} (hne : A ≠ B) (h : dist A' B' = dist A B) :
    ∃ g s : Plane → Plane, IsReflectionIn s (line[ℝ, A', B'] : Set Plane) ∧ g ≠ s ∘ g ∧
      isos A B A' B' = {g, s ∘ g} := by
  have hne' : A' ≠ B' := by
    rw [← dist_pos, h]; exact dist_pos.2 hne
  obtain ⟨⟨s, hs⟩, -⟩ := exists_line_reflection hne'
  obtain ⟨-, C, hC⟩ := exists_line_reflection hne
  have hsA : s A' = A' := (fixed_iff hs _).2 (left_mem_affineSpan_pair ℝ A' B')
  have hsB : s B' = B' := (fixed_iff hs _).2 (right_mem_affineSpan_pair ℝ A' B')
  obtain ⟨g, hg, hgP, -⟩ := (congruence.1 2 ![A, B] ![A', B'] (by norm_num) (by
    simp [Fin.forall_fin_two, h, dist_comm B' A', dist_comm B A])).1
  have hgA : g A = A' := hgP 0
  have hgB : g B = B' := hgP 1
  have hsg : Isometry (s ∘ g) := (isometry_of hs).comp hg
  -- an isometry of the set that differs from `g` is `s ∘ g`
  have two : ∀ f ∈ isos A B A' B', f ≠ g → f = s ∘ g := by
    rintro f ⟨hf, hfA, hfB⟩ hfg
    have hfC : g C ≠ f C := fun e =>
      hfg (eq_of_three hf hg hC (by rw [hfA, hgA]) (by rw [hfB, hgB]) e.symm)
    obtain ⟨-, -, -, ht, -, hfix, hsend⟩ := bisector.1 _ _ hfC
    have hn : f C -ᵥ g C ≠ 0 := vsub_ne_zero.2 hfC.symm
    have fixes : ∀ {Q Q' : Plane}, f Q = Q' → g Q = Q' →
        reflect (f C -ᵥ g C) (midpoint ℝ (g C) (f C)) Q' = Q' := fun {Q Q'} h1 h2 =>
      (hfix Q').2 ((dist_eq_iff _ _ _).1 (by
        conv_lhs => rw [← h2, hg.dist_eq]
        rw [← h1, hf.dist_eq]))
    have e := eq_line_reflection hs hn (fixes hfA hgA) (fixes hfB hgB)
    rw [e] at hsend
    exact eq_of_three hf hsg hC (by rw [Function.comp_apply, hfA, hgA, hsA])
      (by rw [Function.comp_apply, hfB, hgB, hsB]) hsend.symm
  refine ⟨g, s, hs, fun e => ?_, Set.ext fun f => ⟨fun hf => ?_, ?_⟩⟩
  · -- `g(C)` is not on the line, so the reflection moves it
    obtain ⟨-, C', hC'⟩ := exists_line_reflection hne'
    have hbij := (Arche.Lessons.First.G1Motions.Isometry.isometry_by_inner_products
      (V := Plane) (W := Plane) (X := Plane) (Y := Plane)).2 inferInstance g (isometry_iff.1 hg)
    obtain ⟨D, rfl⟩ := hbij.2 C'
    have h1 := (fixed_iff hs (g D)).1 (congrFun e D).symm
    refine hC' ?_
    have := collinear_insert_of_mem_affineSpan_pair (SetLike.mem_coe.1 h1)
    refine this.subset ?_
    intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · by_cases hfg : f = g
    · exact Or.inl hfg
    · exact Or.inr (two f hf hfg)
  · rintro (rfl | rfl)
    · exact ⟨hg, hgA, hgB⟩
    · exact ⟨hsg, by rw [Function.comp_apply, hgA, hsA], by rw [Function.comp_apply, hgB, hsB]⟩

/-- Drill `dev.geo.motions.isometry.seven-trees/count-the-isometries`, for any two points `A` and `B`
of the plane with the distance `2`. Case 0: there are exactly two isometries for any `A'` and `B'` with
the distance `2`. Case 1: there is none if `A'` and `B'` have the distance `3`. Case 2: there is exactly
one if `A, B, C` have the distances `2` and `A', B', C'` have them, too.
Then the explanation. In case 0 the two are some `g` and `g` followed by the reflection in the line
through `A'` and `B'`; and each point `C` that is not on the line through `A` and `B` has exactly two
possible places. The points `A, B, C` of case 2 are not on a line, and isometries that agree at three
points on no line are equal. The three cases occur. -/
theorem count_the_isometries :
    (∀ A B : Plane, dist A B = 2 →
      (∀ A' B' : Plane, dist A' B' = 2 → {f | Isometry f ∧ f A = A' ∧ f B = B'}.ncard = 2) ∧
      (∀ A' B' : Plane, dist A' B' = 3 → {f | Isometry f ∧ f A = A' ∧ f B = B'} = ∅) ∧
      (∀ C : Plane, dist C A = 2 → dist C B = 2 → ∀ A' B' C' : Plane, dist A' B' = 2 →
        dist A' C' = 2 → dist B' C' = 2 →
        {f | Isometry f ∧ f A = A' ∧ f B = B' ∧ f C = C'}.ncard = 1)) ∧
    (∀ A B A' B' : Plane, dist A B = 2 → dist A' B' = 2 →
      (∃ g s : Plane → Plane, IsReflectionIn s (line[ℝ, A', B'] : Set Plane) ∧
        {f | Isometry f ∧ f A = A' ∧ f B = B'} = {g, s ∘ g}) ∧
      ∀ C, C ∉ line[ℝ, A, B] → {C' | ∃ f, Isometry f ∧ f A = A' ∧ f B = B' ∧ f C = C'}.ncard = 2) ∧
    (∀ A B C : Plane, dist A B = 2 → dist C A = 2 → dist C B = 2 → ¬ Collinear ℝ {A, B, C}) ∧
    (∀ f g : Plane → Plane, Isometry f → Isometry g → ∀ A B C, ¬ Collinear ℝ {A, B, C} →
      f A = g A → f B = g B → f C = g C → f = g) ∧
    ((∃ A B C : Plane, dist A B = 2 ∧ dist C A = 2 ∧ dist C B = 2) ∧
      ∃ A' B' : Plane, dist A' B' = 3) := by
  have ne_of : ∀ {A B : Plane}, dist A B = 2 → A ≠ B := by
    rintro A _ h rfl
    rw [dist_self] at h; norm_num at h
  have tri : ∀ A B C : Plane, dist A B = 2 → dist C A = 2 → dist C B = 2 →
      ¬ Collinear ℝ {A, B, C} := by
    intro A B C hAB hCA hCB hc
    rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h <;> have := dist_add_dist_eq_iff.2 h
    · rw [hAB, dist_comm, hCB, dist_comm, hCA] at this; norm_num at this
    · rw [dist_comm B C, hCB, hCA, dist_comm, hAB] at this; norm_num at this
    · rw [hCA, hAB, hCB] at this; norm_num at this
  refine ⟨fun A B hAB => ⟨fun A' B' h => ?_, fun A' B' h => ?_, ?_⟩, fun A B A' B' hAB h => ⟨?_, ?_⟩,
    tri, fun f g hf hg A B C h => eq_of_three hf hg h, ⟨pt 0 0, pt 2 0, pt 1 (√3), ?_⟩,
    pt 0 0, pt 3 0, ?_⟩
  · obtain ⟨g, s, -, hgs, e⟩ := isos_eq (ne_of hAB) (h.trans hAB.symm)
    exact (congrArg Set.ncard e).trans (Set.ncard_pair hgs)
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro f ⟨hf, rfl, rfl⟩
    rw [hf.dist_eq, hAB] at h
    norm_num at h
  · intro C hCA hCB A' B' C' h1 h2 h3
    obtain ⟨f, hf, hfP, -⟩ := (congruence.1 3 ![A, B, C] ![A', B', C'] (by norm_num) (by
      simp [Fin.forall_fin_succ, h1, h2, h3, hAB, hCA, hCB, dist_comm B' A', dist_comm B A,
        dist_comm C' A', dist_comm C' B', dist_comm A C, dist_comm B C])).1
    have hA : f A = A' := hfP 0
    have hB : f B = B' := hfP 1
    have hC : f C = C' := hfP 2
    refine Set.ncard_eq_one.2 ⟨f, Set.ext fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨hg, gA, gB, gC⟩
      exact eq_of_three hg hf (tri A B C hAB hCA hCB) (gA.trans hA.symm) (gB.trans hB.symm)
        (gC.trans hC.symm)
    · rintro rfl
      exact ⟨hf, hA, hB, hC⟩
  · obtain ⟨g, s, hs, -, e⟩ := isos_eq (ne_of hAB) (h.trans hAB.symm)
    exact ⟨g, s, hs, e⟩
  · intro C hC
    obtain ⟨g, s, hs, hgs, e⟩ := isos_eq (ne_of hAB) (h.trans hAB.symm)
    have hg : g ∈ isos A B A' B' := by rw [e]; exact Or.inl rfl
    have hsg : s ∘ g ∈ isos A B A' B' := by rw [e]; exact Or.inr rfl
    have hC' : ¬ Collinear ℝ {A, B, C} := fun hc =>
      hC (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (ne_of hAB))
    have hne : g C ≠ (s ∘ g) C := fun hc => hgs (eq_of_three hg.1 hsg.1 hC'
      (hg.2.1.trans hsg.2.1.symm) (hg.2.2.trans hsg.2.2.symm) hc)
    refine Eq.trans (congrArg Set.ncard ?_) (Set.ncard_pair hne)
    ext D
    constructor
    · rintro ⟨f, hf, hA, hB, rfl⟩
      have : f ∈ isos A B A' B' := ⟨hf, hA, hB⟩
      rw [e] at this
      rcases this with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨g, hg.1, hg.2.1, hg.2.2, rfl⟩, ⟨_, hsg.1, hsg.2.1, hsg.2.2, rfl⟩]
  · have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_⟩ <;> refine (dist_eq_iff_sq (by norm_num)).2 ?_
    · norm_num
    · rw [sub_zero, sub_zero, h3]; norm_num
    · rw [sub_zero, h3]; norm_num
  · exact (dist_eq_iff_sq (by norm_num)).2 (by norm_num)

/-- The values at the points of `S` always determine an isometry of the plane: two isometries that
agree at all points of `S` are equal. -/
def Decides (S : Set Plane) : Prop :=
  ∀ f g : Plane → Plane, Isometry f → Isometry g → (∀ P ∈ S, f P = g P) → f = g

/-- If all points of `S` are on one line, there is a reflection in a line that leaves them alone. If
one puts it before any isometry, one gets another isometry with the same values at `S`. -/
theorem of_collinear {S : Set Plane} (h : Collinear ℝ S) :
    ∃ s : Plane → Plane, IsReflection (V := Plane) s ∧ (∀ P ∈ S, s P = P) ∧
      ∀ f : Plane → Plane, Isometry f →
        Isometry (f ∘ s) ∧ f ∘ s ≠ f ∧ ∀ P ∈ S, (f ∘ s) P = f P := by
  obtain ⟨A, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).1 h
  -- a direction that is not `0`
  obtain ⟨w, hw, hS⟩ : ∃ w : Plane, w ≠ 0 ∧ ∀ P ∈ S, ∃ r : ℝ, P = r • w +ᵥ A := by
    by_cases h0 : v = 0
    · refine ⟨pt 1 0, fun h => ?_, fun P hP => ⟨0, ?_⟩⟩
      · have := congrArg (fun P : Plane => P 0) h
        simp [pt] at this
      · obtain ⟨r, hr⟩ := hv P hP
        rw [hr, h0, smul_zero, zero_smul]
    · exact ⟨v, h0, hv⟩
  have hne : A ≠ w +ᵥ A := fun h => hw (by
    have := congrArg (· -ᵥ A) h
    simpa using this.symm)
  obtain ⟨⟨s, hs⟩, C, hC⟩ := exists_line_reflection hne
  have hfix : ∀ P ∈ S, s P = P := fun P hP => (fixed_iff hs P).2 (by
    obtain ⟨r, rfl⟩ := hS P hP
    rw [line_eq_flat, mem_flat, vadd_vsub, vadd_vsub]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self w))
  have hs' := isometry_of hs
  have hmove : s C ≠ C := fun e => hC (by
    have := collinear_insert_of_mem_affineSpan_pair (SetLike.mem_coe.1 ((fixed_iff hs C).1 e))
    refine this.subset ?_
    intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  refine ⟨s, ?_, hfix, fun f hf => ⟨hf.comp hs', fun e => hmove (hf.injective (congrFun e C)),
    fun P hP => by rw [Function.comp_apply, hfix P hP]⟩⟩
  obtain ⟨n, M, hn, -, rfl⟩ := hs
  exact ⟨n, M, hn, rfl⟩

/-- The rule behind the drill: the points of a set decide exactly when they are not all on one line. -/
theorem decides_iff (S : Set Plane) : Decides S ↔ ¬ Collinear ℝ S := by
  constructor
  · intro h hc
    obtain ⟨s, -, -, hs⟩ := of_collinear hc
    obtain ⟨h1, h2, h3⟩ := hs id isometry_id
    exact h2 (h _ _ h1 isometry_id h3)
  · intro hc f g hf hg hfg
    -- three points of `S` that are not on a line
    by_cases hsub : S.Subsingleton
    · rcases hsub.eq_empty_or_singleton with rfl | ⟨P, rfl⟩
      exacts [absurd (collinear_empty ℝ _) hc, absurd (collinear_singleton ℝ P) hc]
    obtain ⟨A, hA, B, hB, hAB⟩ := Set.not_subsingleton_iff.1 hsub
    obtain ⟨C, hC, hC'⟩ : ∃ C ∈ S, C ∉ line[ℝ, A, B] := by
      by_contra hno
      push Not at hno
      refine hc ((collinear_iff_exists_forall_eq_smul_vadd S).2 ⟨A, B -ᵥ A, fun P hP => ?_⟩)
      obtain ⟨r, hr⟩ := ThreePoints.mem_line.1 (hno P hP)
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    exact eq_of_three hf hg (fun h => hC' (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp)
      (by simp) hAB)) (hfg A hA) (hfg B hB) (hfg C hC)

/-- `A, B, C, D` are the corners of a square, in this order: `ABCD` is a parallelogram, and the sides
at `A` are perpendicular, equally long, and not `0`. -/
def IsSquare (A B C D : Plane) : Prop :=
  C - B = D - A ∧ ⟪B - A, D - A⟫ = 0 ∧ ‖B - A‖ = ‖D - A‖ ∧ A ≠ B

/-- One may begin with the next corner. -/
theorem IsSquare.next {A B C D : Plane} (h : IsSquare A B C D) : IsSquare B C D A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : D - C = A - B := by rw [← sub_eq_zero] at h1 ⊢; rw [← neg_eq_zero, ← h1]; abel
  refine ⟨e, ?_, ?_, fun h => h4 ?_⟩
  · rw [h1, ← neg_sub B A, inner_neg_right, real_inner_comm, h2, neg_zero]
  · rw [h1, ← h3, norm_sub_rev]
  · rw [h, sub_self] at h1
    rw [← h1, norm_zero, norm_eq_zero, sub_eq_zero] at h3
    exact h3.symm

/-- The corner `A` and its two neighbours are not on a line. -/
theorem IsSquare.not_collinear {A B C D : Plane} (h : IsSquare A B C D) :
    ¬ Collinear ℝ {A, B, D} := by
  obtain ⟨-, h2, h3, h4⟩ := h
  refine not_collinear_of_right h4.symm (fun e => h4 ?_) h2
  rw [e, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h3
  exact h3.symm

/-- Drill `dev.geo.motions.isometry.seven-trees/which-decide`. The lists 0 and 3 always determine an
isometry of the plane, the others do not. For list 3, whichever corner of whichever square is left out;
for list 4, any three points with these distances.
Then the explanation: a set of points decides exactly when its points are not all on one line. If they
are, there is a reflection that leaves them alone, and if it is put before any isometry, no value
changes, but the isometry does. The three points of list 4 are on one line. There are such points, and
there are squares. -/
theorem which_decide :
    (Decides {pt 0 0, pt 1 0, pt 0 1} ∧ ¬ Decides {pt 0 0, pt 1 1, pt 2 2} ∧
      ¬ Decides {P | P 1 = 0} ∧
      (∀ A B C D : Plane, IsSquare A B C D →
        Decides {A, B, C} ∧ Decides {B, C, D} ∧ Decides {C, D, A} ∧ Decides {D, A, B}) ∧
      ∀ A B C : Plane, dist A B = 2 → dist B C = 3 → dist A C = 5 → ¬ Decides {A, B, C}) ∧
    (∀ S : Set Plane, Decides S ↔ ¬ Collinear ℝ S) ∧
    (∀ S : Set Plane, Collinear ℝ S → ∃ s : Plane → Plane, IsReflection (V := Plane) s ∧
      (∀ P ∈ S, s P = P) ∧ ∀ f : Plane → Plane, Isometry f →
        Isometry (f ∘ s) ∧ f ∘ s ≠ f ∧ ∀ P ∈ S, (f ∘ s) P = f P) ∧
    (∀ A B C : Plane, dist A B = 2 → dist B C = 3 → dist A C = 5 → Wbtw ℝ A B C) ∧
    (∃ A B C : Plane, dist A B = 2 ∧ dist B C = 3 ∧ dist A C = 5) ∧
    IsSquare (pt 0 0) (pt 1 0) (pt 1 1) (pt 0 1) := by
  have five : ∀ A B C : Plane, dist A B = 2 → dist B C = 3 → dist A C = 5 → Wbtw ℝ A B C :=
    fun A B C h1 h2 h3 => dist_add_dist_eq_iff.1 (by rw [h1, h2, h3]; norm_num)
  have hsq : IsSquare (pt 0 0) (pt 1 0) (pt 1 1) (pt 0 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pt_sub, pt_sub]; norm_num
    · rw [pt_sub, pt_sub, inner_pt]; norm_num
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), pt_sub, pt_sub, norm_pt_sq, norm_pt_sq]
      norm_num
    · rw [Ne, pt_inj]; norm_num
  have corner3 : ∀ {A B C D : Plane}, IsSquare A B C D → Decides {D, A, B} := fun {A B C D} h => by
    rw [decides_iff]
    refine fun hc => h.not_collinear (hc.subset ?_)
    intro x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨⟨(decides_iff _).2 hsq.not_collinear, fun h => (decides_iff _).1 h ?_,
    fun h => (decides_iff _).1 h ?_, fun A B C D h => ⟨corner3 h.next, corner3 h.next.next,
      corner3 h.next.next.next, corner3 h⟩,
    fun A B C h1 h2 h3 h => (decides_iff _).1 h (five A B C h1 h2 h3).collinear⟩, decides_iff,
    fun S => of_collinear, five, ⟨pt 0 0, pt 2 0, pt 5 0, ?_, ?_, ?_⟩, hsq⟩
  · refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨pt 0 0, pt 1 1, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, vadd_eq_add,
      smul_pt, pt_add, pt_inj]
    exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨pt 0 0, pt 1 0, fun P hP => ⟨P 0, ?_⟩⟩
    rw [vadd_eq_add, smul_pt, pt_add]
    refine (eq_pt P).trans (pt_inj.2 ⟨by ring, ?_⟩)
    rw [(hP : P 1 = 0)]; ring
  all_goals exact (dist_eq_iff_sq (by norm_num)).2 (by norm_num)

/-! ### A list with holes -/

/-- The equal distances of the pairs in the list `E` are always enough: whenever four points of the
plane and four others have equal distances for the pairs in `E`, an isometry of the plane sends the
first four to the others, in their order. The points `A, B, C, D` have the numbers `0, 1, 2, 3`. -/
def Enough (E : List (Fin 4 × Fin 4)) : Prop :=
  ∀ P Q : Fin 4 → Plane, (∀ e ∈ E, dist (P e.1) (P e.2) = dist (Q e.1) (Q e.2)) →
    ∃ f : Plane → Plane, Isometry f ∧ ∀ i, f (P i) = Q i

/-- If the distance of one pair `i, j` is missing in the list, the list is not enough. The other two
points are at `(0, 0)` and `(1, 0)`, the point `i` is at `(0, 1)`, and `j` jumps from `(1, 1)` to
`(1, -1)`. -/
theorem not_enough_without {E : List (Fin 4 × Fin 4)} {i j : Fin 4} (hij : i ≠ j)
    (h1 : (i, j) ∉ E) (h2 : (j, i) ∉ E) : ¬ Enough E := by
  -- number the points so that the missing pair has the numbers 2 and 3
  obtain ⟨σ, hi, hj⟩ : ∃ σ : Equiv.Perm (Fin 4), σ i = 2 ∧ σ j = 3 := by
    clear h1 h2; revert i j; decide
  have dd : ∀ {x y x' y' z w z' w' : ℝ},
      dist (pt x y) (pt x' y') = dist (pt z w) (pt z' w') ↔
        (x - x') ^ 2 + (y - y') ^ 2 = (z - z') ^ 2 + (w - w') ^ 2 := by
    intro x y x' y' z w z' w'
    rw [← dist_sq, ← dist_sq, sq_eq_sq₀ dist_nonneg dist_nonneg]
  have keep : ∀ a b : Fin 4, ¬ (a = 2 ∧ b = 3) → ¬ (a = 3 ∧ b = 2) →
      dist ((![pt 0 0, pt 1 0, pt 0 1, pt 1 1] : Fin 4 → Plane) a)
        ((![pt 0 0, pt 1 0, pt 0 1, pt 1 1] : Fin 4 → Plane) b) =
      dist ((![pt 0 0, pt 1 0, pt 0 1, pt 1 (-1)] : Fin 4 → Plane) a)
        ((![pt 0 0, pt 1 0, pt 0 1, pt 1 (-1)] : Fin 4 → Plane) b) := by
    intro a b hab hba
    fin_cases a <;> fin_cases b <;> first
      | exact absurd ⟨rfl, rfl⟩ hab
      | exact absurd ⟨rfl, rfl⟩ hba
      | rfl
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, dd]; norm_num)
  intro h
  obtain ⟨f, hf, hfP⟩ := h (fun a => ![pt 0 0, pt 1 0, pt 0 1, pt 1 1] (σ a))
    (fun a => ![pt 0 0, pt 1 0, pt 0 1, pt 1 (-1)] (σ a)) (by
      rintro ⟨a, b⟩ he
      refine keep _ _ (fun ⟨ha, hb⟩ => h1 ?_) (fun ⟨ha, hb⟩ => h2 ?_)
      · rwa [σ.injective (hi.trans ha.symm), σ.injective (hj.trans hb.symm)]
      · rwa [σ.injective (hj.trans ha.symm), σ.injective (hi.trans hb.symm)])
  have a := hfP i
  have b := hfP j
  simp only [hi, hj, Matrix.cons_val] at a b
  have := hf.dist_eq (pt 0 1) (pt 1 1)
  rw [a, b, dd] at this
  norm_num at this

/-- All six distances are enough. -/
theorem six_enough : Enough [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
  intro P Q h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨f, hf, hfP, -⟩ := (congruence.1 4 P Q (by norm_num) (by
    simp [Fin.forall_fin_succ, h1, h2, h3, h4, h5, h6, dist_comm (P 1) (P 0),
      dist_comm (P 2) (P 0), dist_comm (P 3) (P 0), dist_comm (P 2) (P 1), dist_comm (P 3) (P 1),
      dist_comm (P 3) (P 2), dist_comm (Q 1) (Q 0), dist_comm (Q 2) (Q 0), dist_comm (Q 3) (Q 0),
      dist_comm (Q 2) (Q 1), dist_comm (Q 3) (Q 1), dist_comm (Q 3) (Q 2)])).1
  exact ⟨f, hf, hfP⟩

/-- A list of pairs is enough exactly if it contains all six pairs, each in one of the two orders. -/
theorem enough_iff (E : List (Fin 4 × Fin 4)) :
    Enough E ↔ ∀ i j : Fin 4, i ≠ j → (i, j) ∈ E ∨ (j, i) ∈ E := by
  refine ⟨fun h i j hij => ?_, fun h P Q hPQ => six_enough P Q ?_⟩
  · by_contra hc
    rw [not_or] at hc
    exact not_enough_without hij hc.1 hc.2 h
  · have ne : ∀ e : Fin 4 × Fin 4, e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] →
        e.1 ≠ e.2 := by decide
    rintro ⟨a, b⟩ he
    rcases h a b (ne _ he) with h | h
    · exact hPQ _ h
    · have k : dist (P b) (P a) = dist (Q b) (Q a) := hPQ (b, a) h
      rwa [dist_comm (P b), dist_comm (Q b)] at k

/-- Whichever of the six distances is left out, the other five are not enough. -/
theorem five_not_enough : ∀ e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    ¬ Enough ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].erase e) := by
  have missing : ∀ e : Fin 4 × Fin 4, e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] →
      e.1 ≠ e.2 ∧ e ∉ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].erase e ∧
        (e.2, e.1) ∉ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].erase e := by decide
  intro e he
  exact not_enough_without (missing e he).1 (missing e he).2.1 (missing e he).2.2

/-- Drill `dev.geo.motions.isometry.seven-trees/which-suffice`. All six distances are always enough, and
each of the three shorter lists is not. No other choice is enough either: a list of pairs is enough
exactly if it contains all six pairs, in any order; so whichever single distance is left out, the other
five are not enough.
Then the explanation: a square can be pushed over, so that the four sides agree and the diagonals `AC`
do not. With the four sides and `AC`, and also in the third case, there are figures in which `A, B, C`
have not moved, `D` and `D'` are mirror images in the line `AC`, or in the line `AB`, and no isometry
sends the one figure to the other. -/
theorem which_suffice :
    (¬ Enough [(0, 1), (1, 2), (2, 3), (3, 0)] ∧ ¬ Enough [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] ∧
      ¬ Enough [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3)] ∧
      Enough [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) ∧
    ((∀ E : List (Fin 4 × Fin 4), Enough E ↔ ∀ i j : Fin 4, i ≠ j → (i, j) ∈ E ∨ (j, i) ∈ E) ∧
      ∀ e ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
        ¬ Enough ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].erase e)) ∧
    (∃ A B C D C' D' : Plane, IsSquare A B C D ∧ dist B C = dist B C' ∧ dist C D = dist C' D' ∧
      dist D A = dist D' A ∧ dist A C ≠ dist A C') ∧
    (∃ A B C D D' : Plane, dist C D = dist C D' ∧ dist D A = dist D' A ∧
      (∃ s : Plane → Plane, IsReflectionIn s (line[ℝ, A, C] : Set Plane) ∧ s D = D' ∧ D ≠ D') ∧
      ¬ ∃ f : Plane → Plane, Isometry f ∧ f A = A ∧ f B = B ∧ f C = C ∧ f D = D') ∧
    (∃ A B C D D' : Plane, dist A D = dist A D' ∧ dist B D = dist B D' ∧ dist C D ≠ dist C D' ∧
      (∃ s : Plane → Plane, IsReflectionIn s (line[ℝ, A, B] : Set Plane) ∧ s D = D' ∧ D ≠ D') ∧
      ¬ ∃ f : Plane → Plane, Isometry f ∧ f A = A ∧ f B = B ∧ f C = C ∧ f D = D') := by
  -- two points with the same distances from two different points `A` and `B` are mirror images
  have flip : ∀ {A B D D' : Plane}, A ≠ B → D ≠ D' → dist A D = dist A D' → dist B D = dist B D' →
      ∃ s : Plane → Plane, IsReflectionIn s (line[ℝ, A, B] : Set Plane) ∧ s D = D' ∧ D ≠ D' := by
    intro A B D D' hAB hD h1 h2
    obtain ⟨⟨s, hs⟩, -⟩ := exists_line_reflection hAB
    obtain ⟨-, -, -, -, -, hfix, hsend⟩ := bisector.1 _ _ hD
    have e := eq_line_reflection hs (vsub_ne_zero.2 hD.symm) ((hfix A).2 ((dist_eq_iff _ _ _).1 h1))
      ((hfix B).2 ((dist_eq_iff _ _ _).1 h2))
    exact ⟨s, hs, e ▸ hsend, hD⟩
  have dd : ∀ {x y x' y' z w z' w' : ℝ},
      dist (pt x y) (pt x' y') = dist (pt z w) (pt z' w') ↔
        (x - x') ^ 2 + (y - y') ^ 2 = (z - z') ^ 2 + (w - w') ^ 2 := by
    intro x y x' y' z w z' w'
    rw [← dist_sq, ← dist_sq, sq_eq_sq₀ dist_nonneg dist_nonneg]
  -- the kite: `B` and `D'` on one side of `AC`, and `D` on the other
  have kite : ¬ ∃ f : Plane → Plane, Isometry f ∧ f (pt 0 0) = pt 0 0 ∧ f (pt 1 1) = pt 1 1 ∧
      f (pt 2 0) = pt 2 0 ∧ f (pt 1 (-2)) = pt 1 2 := by
    rintro ⟨f, hf, h0, h1, h2, h3⟩
    exact one_diagonal_not_enough.2 ⟨f, hf.dist_eq, h0, h1, h2, h3⟩
  have jump : ¬ ∃ f : Plane → Plane, Isometry f ∧ f (pt 0 0) = pt 0 0 ∧ f (pt 1 0) = pt 1 0 ∧
      f (pt 0 1) = pt 0 1 ∧ f (pt 1 1) = pt 1 (-1) := by
    rintro ⟨f, hf, -, -, h2, h3⟩
    have := hf.dist_eq (pt 0 1) (pt 1 1)
    rw [h2, h3, dd] at this
    norm_num at this
  have n1 : ¬ Enough [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] := by
    intro h
    obtain ⟨f, hf, hfP⟩ := h ![pt 0 0, pt 1 1, pt 2 0, pt 1 (-2)]
      ![pt 0 0, pt 1 1, pt 2 0, pt 1 2] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Matrix.cons_val, dd]
      norm_num)
    exact kite ⟨f, hf, hfP 0, hfP 1, hfP 2, hfP 3⟩
  refine ⟨⟨fun h => n1 fun P Q hPQ => h P Q fun e he => hPQ e ?_, n1, fun h => ?_, six_enough⟩,
    ⟨enough_iff, five_not_enough⟩, ⟨pt 0 0, pt 5 0, pt 5 5, pt 0 5, pt 8 4, pt 3 4, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨pt 0 0, pt 1 1, pt 2 0, pt 1 (-2), pt 1 2, ?_, ?_, flip ?_ ?_ ?_ ?_, kite⟩,
    ⟨pt 0 0, pt 1 0, pt 0 1, pt 1 1, pt 1 (-1), ?_, ?_, ?_, flip ?_ ?_ ?_ ?_, jump⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; tauto
  · obtain ⟨f, hf, hfP⟩ := h ![pt 0 0, pt 1 0, pt 0 1, pt 1 1]
      ![pt 0 0, pt 1 0, pt 0 1, pt 1 (-1)] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Matrix.cons_val, dd]
      norm_num)
    exact jump ⟨f, hf, hfP 0, hfP 1, hfP 2, hfP 3⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pt_sub, pt_sub]; norm_num
    · rw [pt_sub, pt_sub, inner_pt]; norm_num
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), pt_sub, pt_sub, norm_pt_sq, norm_pt_sq]
      norm_num
    · rw [Ne, pt_inj]; norm_num
  all_goals first
    | (rw [dd]; norm_num)
    | (rw [Ne, dd]; norm_num)
    | (rw [Ne, pt_inj]; norm_num)

/-- Drill `dev.geo.motions.isometry.seven-trees/find-the-place`. Exactly the point `(3, 4)` of the plane
has the three distances. The points with equal distances from `(0, 0)` and `(6, 0)` are those with
`x = 3`; exactly `(3, 4)` and `(3, -4)` have the first two distances; and these two have the distances
`1` and `7` from `(3, 3)`. -/
theorem find_the_place :
    (∀ P : Plane, dist P (pt 0 0) = 5 ∧ dist P (pt 6 0) = 5 ∧ dist P (pt 3 3) = 1 ↔ P = pt 3 4) ∧
    (∀ P : Plane, dist P (pt 0 0) = dist P (pt 6 0) ↔ P 0 = 3) ∧
    (∀ P : Plane, dist P (pt 0 0) = 5 ∧ dist P (pt 6 0) = 5 ↔ P = pt 3 4 ∨ P = pt 3 (-4)) ∧
    dist (pt 3 4) (pt 3 3) = 1 ∧ dist (pt 3 (-4)) (pt 3 3) = 7 := by
  have d1 : dist (pt 3 4) (pt 3 3) = 1 := (dist_eq_iff_sq (by norm_num)).2 (by norm_num)
  have d7 : dist (pt 3 (-4)) (pt 3 3) = 7 := (dist_eq_iff_sq (by norm_num)).2 (by norm_num)
  have two : ∀ P : Plane, dist P (pt 0 0) = 5 ∧ dist P (pt 6 0) = 5 ↔
      P = pt 3 4 ∨ P = pt 3 (-4) := by
    intro P
    rw [eq_pt P, dist_eq_iff_sq (by norm_num), dist_eq_iff_sq (by norm_num), pt_inj, pt_inj]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : P 0 = 3 := by linarith
      rw [hx] at h1
      have : (P 1 - 4) * (P 1 + 4) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl ⟨hx, by linarith⟩
      · exact Or.inr ⟨hx, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> norm_num
  refine ⟨fun P => ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩, fun P => ?_, two, d1, d7⟩
  · rcases (two P).1 ⟨h1, h2⟩ with h | h
    · exact h
    · rw [h, d7] at h3; norm_num at h3
  · rintro rfl
    exact ⟨((two _).2 (Or.inl rfl)).1, ((two _).2 (Or.inl rfl)).2, d1⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
    conv_lhs => rw [eq_pt P, dist_sq, dist_sq]
    constructor <;> intro h
    · linarith
    · rw [h]; ring

end Arche.Drills.Items.SevenTrees
