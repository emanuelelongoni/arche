import Arche.Lessons.Next.N9Extensions.AmongGroups
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! `mod.glue.eg-eight`: the eight central extensions of the four-group by a group of two elements. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.EgEight

open Function Multiplicative Arche.Sections Arche.Lessons.LowDegree.BaerSum SharedGroups AmongGroups

/-- `Q = ℤ/2 ⊕ ℤ/2`. -/
abbrev V := ZMod 2 × ZMod 2

instance : DecidableEq (Up V) := inferInstanceAs (DecidableEq V)
instance : Fintype (Up V) := inferInstanceAs (Fintype V)

/-! ### Classes and quadratic forms -/

/-- The quadratic form `α x₁ + β x₂ + γ x₁ x₂`. -/
def quad (α β γ : ZMod 2) (x : V) : ZMod 2 := α * x.1 + β * x.2 + γ * (x.1 * x.2)

/-- The class of a cocycle `b` goes to `x ↦ b(x, x)`. -/
def form : H V (ZMod 2) →+ (V → ZMod 2) :=
  QuotientAddGroup.lift _
    { toFun := fun f x => f.1 (up x) (up x)
      map_zero' := rfl
      map_add' := fun _ _ => rfl } (by
    rintro f ⟨c, c1, hc⟩
    funext x
    change f.1 (up x) (up x) = 0
    have : up x * up x = 1 := (by decide : ∀ x : V, up x * up x = 1) x
    rw [hc, triv, this, c1, sub_zero]
    exact CharTwo.add_self_eq_zero _)

theorem form_mk (f : Z2 (Up V) (ZMod 2)) (x : V) :
    form (QuotientAddGroup.mk f) x = f.1 (up x) (up x) := rfl

/-- The six values of a cocycle with `f(x, x) = 0` at two different elements that are not `0` agree,
and then the cocycle is a coboundary. -/
theorem form_injective : Injective form := by
  refine (injective_iff_map_eq_zero _).mpr fun c h => ?_
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
  have diag (x : V) : f.1 (up x) (up x) = 0 := congrFun h x
  have one (x : V) : f.1 (up 0) (up x) = 0 ∧ f.1 (up x) (up 0) = 0 := f.2.1 (up x)
  have two (x : V) : x + x = 0 := (by decide : ∀ x : V, x + x = 0) x
  have right (x y : V) : f.1 (up x) (up (x + y)) = f.1 (up x) (up y) := by
    have := cocycle_eq f (up x) (up x) (up y)
    rw [← up_add, ← up_add, two, diag, (one y).1, zero_add] at this
    exact (CharTwo.add_eq_zero.mp this).symm
  have left (x y : V) : f.1 (up (x + y)) (up y) = f.1 (up x) (up y) := by
    have := cocycle_eq f (up x) (up y) (up y)
    rw [← up_add, ← up_add, two, diag, (one x).2, zero_add] at this
    exact (CharTwo.add_eq_zero.mp this.symm).symm
  have ac := right (1, 0) (0, 1)
  have cb := left (1, 0) (0, 1)
  have ca := (right (1, 1) (0, 1)).trans cb
  have ba := (left (0, 1) (1, 0)).symm.trans ca
  have bc := (right (0, 1) (1, 0)).trans ba
  refine (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨fun x => if x = up (1, 1) then f.1 (up (1, 0)) (up (0, 1)) else 0, rfl, fun x y => ?_⟩
  have cases (x : Up V) : x = up 0 ∨ x = up (1, 0) ∨ x = up (0, 1) ∨ x = up (1, 1) := by
    revert x; decide
  set v := f.1 (up (1, 0)) (up (0, 1)) with hv
  have vv : v + v = 0 := CharTwo.add_self_eq_zero v
  have table (P : Up V → Up V → Prop) (h : ∀ x y : V, P (up x) (up y)) : ∀ x y, P x y := h
  sorry

end Arche.Lessons.Next.N9Extensions.EgEight
