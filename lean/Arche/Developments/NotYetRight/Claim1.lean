import Arche.Lessons.First.W2Sequences.Ends
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.NotYetRight.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.sequences.short-five.not-yet-right`, stated in the opening
and in the pause of the section "A diagram".
-/

open Function Arche.Lessons.First.W2Sequences.Ends

/-- `f(x) = (x, 0)`. -/
abbrev f : ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.inl ℝ ℝ ℝ

/-- `g(x, y) = y`. -/
abbrev g : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

/-- Multiplication by the number `a` on `ℝ`. -/
def scale (a : ℝ) : ℝ →ₗ[ℝ] ℝ := LinearMap.mulLeft ℝ a

/-- The map `(x, y) ↦ (ax + ty, dy)` of the plane. -/
def plane (a t d : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod (a • LinearMap.fst ℝ ℝ ℝ + t • LinearMap.snd ℝ ℝ ℝ) (d • LinearMap.snd ℝ ℝ ℝ)

theorem scale_apply (a x : ℝ) : scale a x = a * x := rfl

theorem plane_apply (a t d x y : ℝ) : plane a t d (x, y) = (a * x + t * y, d * y) := rfl

/-- `0 → ℝ → ℝ² → ℝ → 0` with `f` and `g` is short exact. -/
theorem exact_plane : ShortExact f g :=
  ⟨(exact_left _).2 LinearMap.inl_injective, LinearMap.range_inl ℝ ℝ ℝ,
    (exact_right _).2 LinearMap.snd_surjective⟩

/-- Both squares commute, whatever `a`, `t` and `d` are. -/
theorem squares (a t d : ℝ) :
    (∀ x, plane a t d (f x) = f (scale a x)) ∧ ∀ p, scale d (g p) = g (plane a t d p) :=
  ⟨fun x => by simp [plane, scale], fun _ => rfl⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the map of the opening is linear, and it is bijective
    ((∀ x y, plane 3 5 2 (x, y) = (3 * x + 5 * y, 2 * y)) ∧ Bijective (plane 3 5 2)) ∧
    -- it maps the horizontal axis into itself
    (∀ p : ℝ × ℝ, p.2 = 0 → (plane 3 5 2 p).2 = 0) ∧
    -- the two equations have exactly the solution `x = -3`, `y = 2`
    (plane 3 5 2 (-3, 2) = (1, 4) ∧
      ∀ x y : ℝ, 3 * x + 5 * y = 1 ∧ 2 * y = 4 ↔ x = -3 ∧ y = 2) ∧
    -- the first try `(0, 2)`: the second entry is right, and the error comes from `-3`
    (plane 3 5 2 (0, 2) = (10, 4) ∧ ((1, 4) : ℝ × ℝ) - plane 3 5 2 (0, 2) = (-9, 0) ∧
      ((-9, 0) : ℝ × ℝ) = f (scale 3 (-3))) ∧
    -- the diagram: `f`, `g`, the outer maps, the exact row, and both squares
    ((∀ x, f x = (x, 0)) ∧ (∀ x y, g (x, y) = y) ∧ (∀ x, scale 3 x = 3 * x) ∧
      (∀ x, scale 2 x = 2 * x) ∧ ShortExact f g ∧
      (∀ x, plane 3 5 2 (f x) = f (scale 3 x)) ∧ ∀ p, scale 2 (g p) = g (plane 3 5 2 p)) := by
  refine ⟨⟨plane_apply 3 5 2, ?_, ?_⟩, ?_, ⟨?_, fun x y => ?_⟩, ⟨?_, ?_, ?_⟩,
    fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, exact_plane, squares 3 5 2⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    rw [plane_apply, plane_apply, Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    constructor <;> linarith [h.1, h.2]
  · rintro ⟨u, v⟩
    refine ⟨((u - 5 * (v / 2)) / 3, v / 2), ?_⟩
    rw [plane_apply, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨x, y⟩ h
    rw [plane_apply]
    change 2 * y = 0
    rw [show y = 0 from h, mul_zero]
  · rw [plane_apply]; norm_num
  · constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨rfl, rfl⟩; norm_num
  · rw [plane_apply]; norm_num
  · rw [plane_apply]; norm_num
  · change ((-9, 0) : ℝ × ℝ) = (3 * -3, 0); norm_num

end Arche.Developments.NotYetRight.Claim1
