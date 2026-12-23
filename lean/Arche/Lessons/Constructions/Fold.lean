import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The fold of Beloch. A fold along a line is the reflection at this line. -/

noncomputable section
namespace Arche.Lessons.Constructions.Fold

open Module EuclideanGeometry
open scoped InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma plane_ext {z w : Plane} (h : z 0 = w 0) (k : z 1 = w 1) : z = w := by
  ext i; fin_cases i
  · exact h
  · exact k

lemma inner_eq (z w : Plane) : ⟪z, w⟫_ℝ = z 0 * w 0 + z 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The line `y = t x + u`. -/
def slopeLine (t u : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' !₂[0, u] (ℝ ∙ (!₂[1, t] : Plane))

instance (t u : ℝ) : Nonempty (slopeLine t u) := by
  unfold slopeLine; infer_instance

lemma mem_slopeLine (t u : ℝ) (z : Plane) : z ∈ slopeLine t u ↔ z 1 = t * z 0 + u := by
  rw [slopeLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrFun (congrArg (fun w : Plane => (w : Fin 2 → ℝ)) hr) 0
    have h1 := congrFun (congrArg (fun w : Plane => (w : Fin 2 → ℝ)) hr) 1
    simp at h0 h1
    rw [← h0]; linarith
  · intro h
    refine ⟨z 0, plane_ext ?_ ?_⟩
    · simp
    · simp [h]; ring

lemma slopeLine_direction (t u : ℝ) : (slopeLine t u).direction = ℝ ∙ (!₂[1, t] : Plane) :=
  AffineSubspace.direction_mk' _ _

lemma slopeLine_finrank (t u : ℝ) : finrank ℝ (slopeLine t u).direction = 1 := by
  rw [slopeLine_direction]
  apply finrank_span_singleton
  intro h
  simpa using congrFun (congrArg (fun w : Plane => (w : Fin 2 → ℝ)) h) 0

/-- A mirror image: the midpoint is on the line and the segment is perpendicular to it. -/
lemma mirror (ℓ : AffineSubspace ℝ Plane) [Nonempty ℓ] (z w : Plane)
    (hm : midpoint ℝ z w ∈ ℓ) (ho : z - midpoint ℝ z w ∈ ℓ.directionᗮ) :
    reflection ℓ z = w := by
  have h := (coe_orthogonalProjection_eq_iff_mem (s := ℓ) (p := z)).mpr ⟨hm, ho⟩
  rw [reflection_apply', h]
  simp only [midpoint_eq_smul_add, vsub_eq_sub, vadd_eq_add, invOf_eq_inv]
  module

/-- The formula for the mirror image at `y = t x + u`. -/
lemma mirror_formula (t u : ℝ) (z : Plane) : reflection (slopeLine t u) z =
    !₂[z 0 - 2 * t * (t * z 0 - z 1 + u) / (1 + t^2), z 1 + 2 * (t * z 0 - z 1 + u) / (1 + t^2)] := by
  have pos : (1 + t^2 : ℝ) ≠ 0 := by positivity
  apply mirror
  · rw [mem_slopeLine, midpoint_eq_smul_add]
    simp
    field_simp
    ring
  · rw [slopeLine_direction, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq,
      midpoint_eq_smul_add]
    simp
    field_simp
    ring

/-- A line is vertical or it has a slope. -/
lemma vertical_or_slope (ℓ : AffineSubspace ℝ Plane) [ne : Nonempty ℓ]
    (dim : finrank ℝ ℓ.direction = 1) :
    (∃ k : ℝ, (∀ z : Plane, z ∈ ℓ ↔ z 0 = k) ∧ ∀ v ∈ ℓ.direction, v 0 = 0) ∨
    ∃ t u, ℓ = slopeLine t u := by
  obtain ⟨p, hp⟩ := ne
  obtain ⟨⟨v, hv⟩, nv, span⟩ := finrank_eq_one_iff'.mp dim
  have mem (z : Plane) : z ∈ ℓ ↔ ∃ r : ℝ, r • v = z - p := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp, vsub_eq_sub]
    constructor
    · intro h
      obtain ⟨r, hr⟩ := span ⟨_, h⟩
      exact ⟨r, congrArg Subtype.val hr⟩
    · rintro ⟨r, hr⟩
      exact hr ▸ ℓ.direction.smul_mem r hv
  by_cases h0 : v 0 = 0
  · left
    have h1 : v 1 ≠ 0 := fun h1 => nv (Subtype.ext (plane_ext h0 h1))
    refine ⟨p 0, fun z => ?_, fun w hw => ?_⟩
    · rw [mem]
      constructor
      · rintro ⟨r, hr⟩
        have := congrArg (fun w : Plane => w 0) hr
        simp [h0] at this
        linarith
      · intro h
        refine ⟨(z 1 - p 1) / v 1, plane_ext ?_ ?_⟩
        · simp [h0, h]
        · simp [h1]
    · obtain ⟨r, hr⟩ := span ⟨w, hw⟩
      have := congrArg (fun w : ℓ.direction => (w : Plane) 0) hr
      simp [h0] at this
      exact this.symm
  · right
    refine ⟨v 1 / v 0, p 1 - v 1 / v 0 * p 0, ?_⟩
    ext z
    rw [mem, mem_slopeLine]
    constructor
    · rintro ⟨r, hr⟩
      have a := congrArg (fun w : Plane => w 0) hr
      have b := congrArg (fun w : Plane => w 1) hr
      simp at a b
      field_simp
      linear_combination (-v 0) * b + v 1 * a
    · intro h
      refine ⟨(z 0 - p 0) / v 0, plane_ext ?_ ?_⟩
      · simp [h0]
      · simp [h]; field_simp; ring

/-- Step 1. A reflection at a vertical line keeps the second coordinate. -/
lemma vertical_keeps (ℓ : AffineSubspace ℝ Plane) [Nonempty ℓ] (k : ℝ)
    (h : ∀ z : Plane, z ∈ ℓ ↔ z 0 = k) (d : ∀ v ∈ ℓ.direction, v 0 = 0) (z : Plane) :
    reflection ℓ z 1 = z 1 := by
  rw [mirror ℓ z !₂[2 * k - z 0, z 1]]
  · simp
  · rw [h, midpoint_eq_smul_add]; simp; ring
  · rw [Submodule.mem_orthogonal]
    intro v hv
    rw [inner_eq, d v hv, midpoint_eq_smul_add]
    simp
    right; ring

/-- Step 2. The condition for `P`. -/
lemma first_condition (a t u : ℝ) :
    reflection (slopeLine t u) !₂[a, 1] 1 = -1 ↔ u = -a * t - t^2 := by
  have pos : (1 + t^2 : ℝ) ≠ 0 := by positivity
  have e : reflection (slopeLine t u) !₂[a, 1] 1 = 1 + 2 * (t * a - 1 + u) / (1 + t^2) := by
    rw [mirror_formula]; simp
  rw [e]
  constructor
  · intro h
    field_simp at h
    linarith
  · rintro rfl
    field_simp
    ring

/-- Step 3. The condition for `Q`. -/
lemma second_condition (a b c t : ℝ) :
    reflection (slopeLine t (-a * t - t^2)) !₂[c, b] 0 = -c ↔ t^3 + a * t^2 + b * t + c = 0 := by
  have pos : (1 + t^2 : ℝ) ≠ 0 := by positivity
  have e : reflection (slopeLine t (-a * t - t^2)) !₂[c, b] 0 =
      c - 2 * t * (t * c - b + (-a * t - t^2)) / (1 + t^2) := by
    rw [mirror_formula]; simp
  rw [e]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

/-- The fold along `ℓ` brings `(a,1)` onto `y = -1` and `(c,b)` onto `x = -c`. -/
def IsFold (a b c : ℝ) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  finrank ℝ ℓ.direction = 1 ∧ ∃ _ : Nonempty ℓ,
    reflection ℓ !₂[a, 1] 1 = -1 ∧ reflection ℓ !₂[c, b] 0 = -c

theorem isFold_iff (a b c : ℝ) (ℓ : AffineSubspace ℝ Plane) :
    IsFold a b c ℓ ↔ ∃ t : ℝ, t^3 + a * t^2 + b * t + c = 0 ∧ ℓ = slopeLine t (-a * t - t^2) := by
  constructor
  · rintro ⟨dim, ne, hP, hQ⟩
    obtain ⟨k, h, d⟩ | ⟨t, u, rfl⟩ := vertical_or_slope ℓ dim
    · rw [vertical_keeps ℓ k h d] at hP
      norm_num at hP
    · obtain rfl := (first_condition a t u).mp hP
      exact ⟨t, (second_condition a b c t).mp hQ, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨slopeLine_finrank _ _, inferInstance, (first_condition a t _).mpr rfl,
      (second_condition a b c t).mpr ht⟩

lemma slope_injective {t s u v : ℝ} (h : slopeLine t u = slopeLine s v) : t = s := by
  have h0 := (mem_slopeLine s v !₂[0, u]).mp (h ▸ (mem_slopeLine t u _).mpr (by simp))
  have h1 := (mem_slopeLine s v !₂[1, t + u]).mp (h ▸ (mem_slopeLine t u _).mpr (by simp))
  simp at h0 h1
  linarith

/-- Step 4, first example. -/
lemma cube_root (t : ℝ) : t^3 = 2 ↔ t = (2 : ℝ) ^ (1/3 : ℝ) := by
  have h : ((2 : ℝ) ^ (1/3 : ℝ))^3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  constructor
  · intro ht
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective (ht.trans h.symm)
  · rintro rfl; exact h

/-- Step 4, second example. -/
lemma third_angle (α : ℝ) :
    (2 * Real.cos (α/3))^3 - 3 * (2 * Real.cos (α/3)) - 2 * Real.cos α = 0 := by
  have h := Real.cos_three_mul (α/3)
  rw [show 3 * (α/3) = α by ring] at h
  rw [h]; ring

/-- geo.constructions.origami.proof. The folds are exactly the lines of the statement, one for each
real root, with the root as its slope. The line for the cube root of 2 is the only fold in its
case, and `2 cos (α/3)` is the slope of a fold. -/
theorem beloch :
    (∀ a b c : ℝ, c ≠ 0 →
      {ℓ | IsFold a b c ℓ} =
        (fun t => slopeLine t (-a * t - t^2)) '' {t : ℝ | t^3 + a * t^2 + b * t + c = 0} ∧
      Function.Injective (fun t => slopeLine t (-a * t - t^2))) ∧
    (∀ t u : ℝ, (slopeLine t u : Set Plane) = {z | z 1 = t * z 0 + u}) ∧
    (∀ a b t : ℝ, t^3 + a * t^2 + b * t + 0 = 0 ↔ t = 0 ∨ t^2 + a * t + b = 0) ∧
    ((∀ t : ℝ, t^3 - 2 = 0 ↔ t = (2 : ℝ) ^ (1/3 : ℝ)) ∧
      ∀ ℓ, IsFold 0 0 (-2) ℓ ↔ ℓ = slopeLine ((2 : ℝ) ^ (1/3 : ℝ)) (-((2 : ℝ) ^ (1/3 : ℝ))^2)) ∧
    ∀ α : ℝ, Real.cos α ≠ 0 →
      (2 * Real.cos (α/3))^3 - 3 * (2 * Real.cos (α/3)) - 2 * Real.cos α = 0 ∧
      -2 * Real.cos α ≠ 0 ∧
      IsFold 0 (-3) (-2 * Real.cos α)
        (slopeLine (2 * Real.cos (α/3)) (-(2 * Real.cos (α/3))^2)) := by
  refine ⟨fun a b c _ => ⟨?_, fun t s h => slope_injective h⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · ext ℓ
    simp only [Set.mem_ofPred_eq, isFold_iff, Set.mem_image, eq_comm]
  · intro t u
    ext z
    exact mem_slopeLine t u z
  · intro a b t
    rw [show t^3 + a * t^2 + b * t + 0 = t * (t^2 + a * t + b) by ring, mul_eq_zero]
  · intro t
    rw [sub_eq_zero, cube_root]
  · intro ℓ
    rw [isFold_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain rfl := (cube_root t).mp (by linarith)
      congr 1; ring
    · rintro rfl
      refine ⟨_, ?_, by congr 1; ring⟩
      linarith [(cube_root _).mpr rfl]
  · intro α h
    refine ⟨third_angle α, by simpa using h, (isFold_iff _ _ _ _).mpr ⟨_, ?_, by congr 1; ring⟩⟩
    linear_combination third_angle α

end Arche.Lessons.Constructions.Fold
