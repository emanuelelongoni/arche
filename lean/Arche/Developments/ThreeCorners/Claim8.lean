import Arche.Developments.ThreeCorners.Claim2
import Arche.Lessons.First.W2Structures.Clock
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim8
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abAlg)
open Arche.Lessons.First.W2Structures.Clock (abHom)

/-!
Certificate for the claim `m8` of `dev.alg.structures.two-factors.three-corners`, the problem "A table
of functions". `abAlg (ℝ → ℝ)` is the set of all functions with the keys `0`, change of sign and `+`.
-/

/-- `f ↦ f(-x) - f(x)`. It vanishes exactly on the even functions. -/
def oddness : (ℝ → ℝ) →+ (ℝ → ℝ) where
  toFun f x := f (-x) - f x
  map_zero' := by ext; simp
  map_add' f g := by ext; simp only [Pi.add_apply]; ring

/-- `f ↦ f(-x) + f(x)`. It vanishes exactly on the odd functions. -/
def evenness : (ℝ → ℝ) →+ (ℝ → ℝ) where
  toFun f x := f (-x) + f x
  map_zero' := by ext; simp
  map_add' f g := by ext; simp only [Pi.add_apply]; ring

theorem even_iff (f g : ℝ → ℝ) :
    (ker (abHom oddness)).rel f g ↔ ∀ x, (f - g) (-x) = (f - g) x := by
  refine funext_iff.trans (forall_congr' fun x => ?_)
  change f (-x) - f x = g (-x) - g x ↔ f (-x) - g (-x) = f x - g x
  constructor <;> intro h <;> linarith

theorem odd_iff (f g : ℝ → ℝ) :
    (ker (abHom evenness)).rel f g ↔ ∀ x, (f - g) (-x) = -(f - g) x := by
  refine funext_iff.trans (forall_congr' fun x => ?_)
  change f (-x) + f x = g (-x) + g x ↔ f (-x) - g (-x) = -(f x - g x)
  constructor <;> intro h <;> linarith

/-- The function in the row of `f` and the column of `g` is `f` plus the even part of `g - f`. -/
theorem solve (f g h : ℝ → ℝ) :
    ((∀ x, (f - h) (-x) = (f - h) x) ∧ ∀ x, (h - g) (-x) = -(h - g) x) ↔
      h = fun x => f x + ((g x - f x) + (g (-x) - f (-x))) / 2 := by
  simp only [Pi.sub_apply]
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    linarith [h1 x, h2 x]
  · rintro rfl
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> simp only [neg_neg] <;> ring

/-- The claim `m8`. -/
theorem certificate :
    ∃ α β : Cong (abAlg (ℝ → ℝ)),
      -- `f α g` iff `f - g` is even, `f β g` iff `f - g` is odd, and both are congruences for `+`
      (∀ f g : ℝ → ℝ, α.rel f g ↔ ∀ x, (f - g) (-x) = (f - g) x) ∧
      (∀ f g : ℝ → ℝ, β.rel f g ↔ ∀ x, (f - g) (-x) = -(f - g) x) ∧
      -- only equal functions are related by both
      (∀ f g : ℝ → ℝ, α.rel f g ∧ β.rel f g ↔ f = g) ∧
      -- for all `f` and `g` there is exactly one `h` with `f α h β g`
      (∀ f g : ℝ → ℝ, ∃! h : ℝ → ℝ, α.rel f h ∧ β.rel h g) ∧
      -- so every place of the table holds exactly one function
      (∀ (p : α.quotient) (q : β.quotient), ∃! h, α.proj h = p ∧ β.proj h = q) ∧
      -- for `f = 0` and `g = exp` it is `cosh`
      (∀ h : ℝ → ℝ, α.rel (0 : ℝ → ℝ) h ∧ β.rel h Real.exp ↔ h = Real.cosh) ∧
      -- for `f = exp` and `g = 0` it is `sinh`
      (∀ h : ℝ → ℝ, α.rel Real.exp h ∧ β.rel h (0 : ℝ → ℝ) ↔ h = Real.sinh) ∧
      -- the formulas, and `exp` is the sum of both
      ∀ x, Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 ∧
        Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 ∧ Real.exp x = Real.cosh x + Real.sinh x := by
  have one (f g h : ℝ → ℝ) : (ker (abHom oddness)).rel f h ∧ (ker (abHom evenness)).rel h g ↔
      h = fun x => f x + ((g x - f x) + (g (-x) - f (-x))) / 2 :=
    (and_congr (even_iff f h) (odd_iff h g)).trans (solve f g h)
  have all (f g : ℝ → ℝ) : ∃! h : ℝ → ℝ,
      (ker (abHom oddness)).rel f h ∧ (ker (abHom evenness)).rel h g :=
    ⟨_, (one f g _).2 rfl, fun h => (one f g h).1⟩
  refine ⟨ker (abHom oddness), ker (abHom evenness), even_iff, odd_iff, fun f g => ?_, all,
    (Claim2.places_iff _ _).1 ((classes_bijective _ _).2 all), fun h => (one _ _ h).trans ?_,
    fun h => (one _ _ h).trans ?_, fun x => ⟨Real.cosh_eq x, Real.sinh_eq x,
      (Real.cosh_add_sinh x).symm⟩⟩
  · rw [even_iff, odd_iff]
    constructor
    · rintro ⟨h, k⟩
      -- the value `v` of `f - g` at `x` satisfies `v = -v`
      ext x
      have := (h x).symm.trans (k x)
      simp only [Pi.sub_apply] at this
      linarith
    · rintro rfl
      simp
  · refine iff_of_eq (congrArg (h = ·) (funext fun x => ?_))
    rw [Real.cosh_eq]
    simp
  · refine iff_of_eq (congrArg (h = ·) (funext fun x => ?_))
    rw [Real.sinh_eq]
    simp only [Pi.zero_apply]
    ring

end Arche.Developments.ThreeCorners.Claim8
