import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import Arche.Lessons.First.G1Affine.Averages

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Maps that keep distances are affine: the proof by inner products

A Euclidean space `X` with the direction `V` is given by `[NormedAddCommGroup V]
[InnerProductSpace ℝ V] [MetricSpace X] [NormedAddTorsor V X]`. The dimension is arbitrary, and `V`
is not assumed to be complete. The point `P + v` of the prose is `v +ᵥ P`, the vector `Q - P` is
`Q -ᵥ P`, and `dist P Q` is the length of `P - Q`. Affine maps are those of
`Arche.Lessons.First.G1Affine.Averages`: `f(P + v) = f(P) + L(v)` with a linear map `L`.
-/

namespace Arche.Lessons.First.G1Motions.Isometry

open Arche.Lessons.First.G1Affine.Averages
open scoped RealInnerProductSpace

/-- `f` keeps the distance of any two points. Nothing else is asked of `f`. -/
def KeepsDistances {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ P Q : X, dist (f P) (f Q) = dist P Q

/-- The linear map `L` is the linear part of `f`: `f(P + v) = f(P) + L(v)` for all `P`, `v`. -/
def HasLinearPart {V W X Y : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    [AddCommGroup W] [Module ℝ W] [AddTorsor W Y] (f : X → Y) (L : V →ₗ[ℝ] W) : Prop :=
  ∀ (P : X) (v : V), f (v +ᵥ P) = L v +ᵥ f P

section
variable {V W X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace Y]
  [NormedAddTorsor W Y]

/-- The second rule of `geo.motions.space`: lengths determine the inner product. -/
theorem two_inner (v w : V) : 2 * ⟪v, w⟫ = ‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ ^ 2 := by
  rw [norm_sub_sq_real]; ring

/-- If `f(P) = f(Q)`, then `|PQ| = 0` and `P = Q`. -/
theorem KeepsDistances.injective {f : X → Y} (hf : KeepsDistances f) : Function.Injective f := by
  intro P Q h
  rw [← dist_eq_zero, ← hf P Q, h, dist_self]

/-- If `X = Y` has finite dimension, the injective linear part is bijective, and so is `f`. -/
theorem bijective_of_linearPart [FiniteDimensional ℝ V] {f : X → X} (hf : Function.Injective f)
    {L : V →ₗ[ℝ] V} (hL : HasLinearPart f L) : Function.Bijective f := by
  let O : X := Classical.arbitrary X
  have hLi : Function.Injective L := fun v w h =>
    vadd_right_cancel O (hf (by rw [hL O v, hL O w, h]))
  have hLs : Function.Surjective L := LinearMap.injective_iff_surjective.1 hLi
  refine ⟨hf, fun Q => ?_⟩
  obtain ⟨v, hv⟩ := hLs (Q -ᵥ f O)
  exact ⟨v +ᵥ O, by rw [hL O v, hv, vsub_vadd]⟩

/-- The map `g(v) = f(O + v) - f(O)`. -/
def shiftMap (f : X → Y) (O : X) (v : V) : W := f (v +ᵥ O) -ᵥ f O

/-- `|g(v)| = |v|`, since `g(v)` goes from `f(O)` to `f(O + v)`. -/
theorem norm_shiftMap {f : X → Y} (hf : KeepsDistances f) (O : X) (v : V) :
    ‖(shiftMap f O v : W)‖ = ‖v‖ := by
  rw [shiftMap, ← dist_eq_norm_vsub W, hf, dist_eq_norm_vsub V, vadd_vsub]

/-- `|g(v) - g(w)| = |v - w|`, since `g(v) - g(w)` goes from `f(O + w)` to `f(O + v)`. -/
theorem norm_shiftMap_sub {f : X → Y} (hf : KeepsDistances f) (O : X) (v w : V) :
    ‖(shiftMap f O v - shiftMap f O w : W)‖ = ‖v - w‖ := by
  rw [shiftMap, shiftMap, vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub W, hf,
    dist_eq_norm_vsub V, vadd_vsub_vadd_cancel_right]

/-- Step 1. `g(v) · g(w) = v · w`. -/
theorem inner_shiftMap {f : X → Y} (hf : KeepsDistances f) (O : X) (v w : V) :
    ⟪(shiftMap f O v : W), shiftMap f O w⟫ = ⟪v, w⟫ := by
  have h1 := two_inner v w
  have h2 := two_inner (shiftMap f O v : W) (shiftMap f O w)
  rw [norm_shiftMap hf, norm_shiftMap hf, norm_shiftMap_sub hf] at h2
  linarith

/-- Step 2, sums. The vector `x = g(v + w) - g(v) - g(w)` has the length of `(v + w) - v - w`. -/
theorem shiftMap_add {f : X → Y} (hf : KeepsDistances f) (O : X) (v w : V) :
    (shiftMap f O (v + w) : W) = shiftMap f O v + shiftMap f O w := by
  have h : ⟪(shiftMap f O (v + w) - shiftMap f O v - shiftMap f O w : W),
      shiftMap f O (v + w) - shiftMap f O v - shiftMap f O w⟫ =
      ⟪(v + w) - v - w, (v + w) - v - w⟫ := by
    simp only [inner_sub_left, inner_sub_right, inner_shiftMap hf]
  have h0 : (v + w) - v - w = 0 := by abel
  rw [h0, inner_zero_left, inner_self_eq_zero, sub_sub, sub_eq_zero] at h
  exact h

/-- Step 2, multiples. The vector `g(a v) - a g(v)` has the length of `a v - a v`. -/
theorem shiftMap_smul {f : X → Y} (hf : KeepsDistances f) (O : X) (a : ℝ) (v : V) :
    (shiftMap f O (a • v) : W) = a • shiftMap f O v := by
  have h : ⟪(shiftMap f O (a • v) - a • shiftMap f O v : W),
      shiftMap f O (a • v) - a • shiftMap f O v⟫ = ⟪a • v - a • v, a • v - a • v⟫ := by
    have e (x y : W) : ⟪x - a • y, x - a • y⟫ =
        ⟪x, x⟫ - a * ⟪x, y⟫ - (a * ⟪y, x⟫ - a * (a * ⟪y, y⟫)) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    have e' (x y : V) : ⟪x - a • y, x - a • y⟫ =
        ⟪x, x⟫ - a * ⟪x, y⟫ - (a * ⟪y, x⟫ - a * (a * ⟪y, y⟫)) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [e, e']
    simp only [inner_shiftMap hf]
  rwa [sub_self (a • v), inner_zero_left, inner_self_eq_zero, sub_eq_zero] at h

/-- Steps 1 and 2 together: `f` is affine, and its linear part `g` keeps inner products. -/
theorem exists_linearPart {f : X → Y} (hf : KeepsDistances f) :
    ∃ L : V →ₗ[ℝ] W, HasLinearPart f L ∧ ∀ v w : V, ⟪L v, L w⟫ = ⟪v, w⟫ := by
  let O : X := Classical.arbitrary X
  obtain ⟨L, hL⟩ : IsAffine ℝ f := isAffine_of_origin O (shiftMap_add hf O) (shiftMap_smul hf O)
  have hg : ∀ v, L v = shiftMap f O v := fun v => by rw [shiftMap, hL O v, vadd_vsub]
  exact ⟨L, hL, fun v w => by rw [hg, hg, inner_shiftMap hf]⟩

/-- Certifies `geo.motions.isometry.proof-by-inner-products`. A map between Euclidean spaces that
keeps distances is affine, its linear part keeps inner products, and it is injective. If both spaces
are the same and the dimension is finite, it is bijective. -/
theorem isometry_by_inner_products :
    (∀ f : X → Y, KeepsDistances f →
      (∃ L : V →ₗ[ℝ] W, HasLinearPart f L ∧ ∀ v w : V, ⟪L v, L w⟫ = ⟪v, w⟫) ∧
      Function.Injective f) ∧
    (FiniteDimensional ℝ V → ∀ f : X → X, KeepsDistances f → Function.Bijective f) := by
  refine ⟨fun f hf => ⟨exists_linearPart hf, hf.injective⟩, fun _ f hf => ?_⟩
  obtain ⟨L, hL, -⟩ := exists_linearPart hf
  exact bijective_of_linearPart hf.injective hL

end

end Arche.Lessons.First.G1Motions.Isometry
