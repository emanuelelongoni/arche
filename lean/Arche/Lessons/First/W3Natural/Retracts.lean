import Arche.Lessons.First.W3Natural.FundamentalGroup
import Mathlib.Analysis.Complex.Basic

/-!
Retracts of a topological space: a point, the circle in the punctured plane, and the fundamental
group of a retract. The fundamental group `Pi1`, the homomorphism `star` (written `f_*` in the prose)
and the injectivity of `i_*` come from `FundamentalGroup.lean`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Natural.Retracts

open Arche.Lessons.First.W3Natural.FundamentalGroup

universe u

/-- `A` is a retract of `X`: there is a continuous `r : X → A` with `r(x) = x` for all `x ∈ A`. -/
def IsRetract {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ r : C(X, A), ∀ a : A, r a = a

/-! ### Step 1: one point -/

/-- If `A = {a}`, the constant map `X → A` is a retraction. -/
theorem point {X : Type u} [TopologicalSpace X] (A : Set X) (a : X) (hA : A = {a}) :
    IsRetract A := by
  subst hA
  refine ⟨⟨fun _ => ⟨a, rfl⟩, continuous_const⟩, fun x => ?_⟩
  -- The only point `x` of `A` is `a`, and `r(a) = a`.
  exact Subtype.ext (Set.mem_singleton_iff.mp x.2).symm

/-! ### Step 2: the circle -/

/-- The plane without the point `0`. -/
abbrev PuncturedPlane : Type := {z : ℂ // z ≠ 0}

/-- The circle `|z| = 1`, as a subspace of the plane without `0`. -/
def circle : Set PuncturedPlane := {z | ‖(z : ℂ)‖ = 1}

theorem norm_ne_zero (z : PuncturedPlane) : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.2)

/-- The values of `z / |z|` have absolute value `1`. -/
theorem norm_div (z : PuncturedPlane) : ‖(z : ℂ) / (‖(z : ℂ)‖ : ℂ)‖ = 1 := by
  rw [_root_.norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.mpr z.2)

/-- The map `r(z) = z / |z|`. It is continuous because `|z|` is continuous and not `0`. -/
noncomputable def radial : C(PuncturedPlane, circle) where
  toFun z := ⟨⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), div_ne_zero z.2 (norm_ne_zero z)⟩, norm_div z⟩
  continuous_toFun := by
    have habs : Continuous fun z : PuncturedPlane => ((‖(z : ℂ)‖ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp continuous_subtypeVal.norm
    exact ((continuous_subtypeVal.div habs norm_ne_zero).subtype_mk _).subtype_mk _

/-- `|z| = 1` gives `r(z) = z`. -/
theorem radial_fixes (z : circle) : radial z = z := by
  have hz : ‖((z : PuncturedPlane) : ℂ)‖ = 1 := z.2
  apply Subtype.ext
  apply Subtype.ext
  change ((z : PuncturedPlane) : ℂ) / (‖((z : PuncturedPlane) : ℂ)‖ : ℂ) = _
  rw [hz, Complex.ofReal_one, div_one]

/-! ### Step 3: abelian groups -/

/-- If `π₁(X, b)` is abelian, then so is `π₁(A, b)`, because `i_*` is injective. -/
theorem abelian {X : Type u} [TopologicalSpace X] (A : Set X) (hA : IsRetract A) (b : A)
    (hX : ∀ x y : Pi1 X (b : X), x * y = y * x) (x y : Pi1 A b) : x * y = y * x := by
  obtain ⟨r, hr⟩ := hA
  -- Part (c) of `cat.natural.fundamental-group`.
  have hi : Function.Injective (star (incl A) (rfl : incl A b = (b : X))) :=
    (fundamental_group.2.2 X A r hr b).1
  apply hi
  -- `i_*(xy) = i_*(x) i_*(y) = i_*(y) i_*(x) = i_*(yx)`.
  exact (map_mul _ x y).trans ((hX _ _).trans (map_mul _ y x).symm)

/-- `x.cat.natural.retracts.solution`, for the problem `x.cat.natural.retracts`.

(a) Every subspace with exactly one point is a retract.
(b) The circle `|z| = 1` is a retract of the plane without `0`, by the map `r(z) = z / |z|`.
(c) If `A` is a retract of `X`, `b ∈ A` and `π₁(X, b)` is abelian, then `π₁(A, b)` is abelian. -/
theorem retracts :
    (∀ (X : Type u) [TopologicalSpace X] (A : Set X), (∃! a, a ∈ A) → IsRetract A) ∧
    (IsRetract circle ∧
      ∃ r : C(PuncturedPlane, circle), (∀ a : circle, r a = a) ∧
        ∀ z : PuncturedPlane, ((r z : PuncturedPlane) : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ∧
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X), IsRetract A → ∀ b : A,
      (∀ x y : Pi1 X (b : X), x * y = y * x) → ∀ x y : Pi1 A b, x * y = y * x := by
  refine ⟨?_, ⟨⟨radial, radial_fixes⟩, radial, radial_fixes, fun _ => rfl⟩, ?_⟩
  · rintro X _ A ⟨a, ha, huniq⟩
    exact point A a (Set.eq_singleton_iff_unique_mem.mpr ⟨ha, huniq⟩)
  · intro X _ A hA b hX
    exact abelian A hA b hX

end Arche.Lessons.First.W3Natural.Retracts
