import Arche.Lessons.Category.OneObjectMonoids
import Arche.Lessons.Category.Universal
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic

/-!
An epic arrow whose pullback is not epic: the inclusion of the natural numbers in the integers, pulled
back along the inclusion of the numbers `0, -1, -2, …`. The category is that of all monoids with all
homomorphisms. Addition is written multiplicatively. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Match.FalseEpic

open CategoryTheory Multiplicative Arche.Lessons.Category.Universal
open Arche.Lessons.Category.OneObjectMonoids

/-- The monoid `X = {0, -1, -2, …}`. -/
def below : Submonoid (Multiplicative ℤ) where
  carrier := {k | toAdd k ≤ 0}
  one_mem' := le_refl (0 : ℤ)
  mul_mem' {a b} ha hb := show toAdd a + toAdd b ≤ 0 from add_nonpos ha hb

/-- The inclusion `f : X → ℤ`. -/
def f : Mon.mk below ⟶ Mon.mk (Multiplicative ℤ) :=
  (⟨fun x => x.1, fun _ _ => rfl, rfl⟩ : MonoidMap below (Multiplicative ℤ))

/-- The inclusion `g : ℕ → ℤ`. -/
def g : Mon.mk (Multiplicative ℕ) ⟶ Mon.mk (Multiplicative ℤ) := inclusion

/-- The inclusion of `{0}` in a monoid. -/
def zeroIn (M : Mon.{0}) : Mon.mk PUnit.{1} ⟶ M :=
  (⟨fun _ => 1, fun _ _ => (one_mul 1).symm, rfl⟩ : MonoidMap PUnit.{1} M.carrier)

/-- A number that is at most 0 and at least 0. -/
theorem both_zero (x : below) (n : Multiplicative ℕ) (h : x.1 = inclusion.val n) :
    x = 1 ∧ n = 1 := by
  have h' : toAdd x.1 = ((toAdd n : ℕ) : ℤ) := congrArg toAdd h
  have hx : toAdd x.1 ≤ 0 := x.2
  have hn : toAdd n = 0 := by omega
  have hz : toAdd x.1 = 0 := by omega
  exact ⟨Subtype.ext (toAdd.injective hz), toAdd.injective hn⟩

/-- Step 1. The monoid `{0}` with its two inclusions is a pullback. -/
theorem pullback : Pullback f g (zeroIn _) (zeroIn _) := by
  refine ⟨MonoidMap.ext fun _ => rfl, fun T a b same => ?_⟩
  have zero (t : T.carrier) : a.val t = 1 ∧ b.val t = 1 :=
    both_zero _ _ (congrArg (fun k : MonoidMap T.carrier (Multiplicative ℤ) => k.val t) same)
  refine ⟨(⟨fun _ => .unit, fun _ _ => rfl, rfl⟩ : MonoidMap T.carrier PUnit.{1}),
    ⟨MonoidMap.ext fun t => (zero t).1.symm, MonoidMap.ext fun t => (zero t).2.symm⟩,
    fun _ _ => MonoidMap.ext fun _ => rfl⟩

/-- Step 2. The inclusion of `X` and the homomorphism to `0` agree at `0`, and they are different. -/
theorem not_epic : ¬ Epi (zeroIn (Mon.mk below)) := by
  intro h
  let z : Mon.mk below ⟶ Mon.mk (Multiplicative ℤ) :=
    (⟨fun _ => 1, fun _ _ => rfl, rfl⟩ : MonoidMap below (Multiplicative ℤ))
  have same : f = z := h.left_cancellation f z (MonoidMap.ext fun _ => rfl)
  have mem : (ofAdd (-1) : Multiplicative ℤ) ∈ below := by
    change (-1 : ℤ) ≤ 0
    decide
  have value : (ofAdd (-1) : Multiplicative ℤ) = 1 :=
    congrArg (fun k : MonoidMap below (Multiplicative ℤ) =>
      k.val ⟨_, mem⟩) same
  exact absurd (congrArg toAdd value) (by decide)

/-- **cat.match.false-epic.witness.** In the category of monoids `g : ℕ → ℤ` is epic, `{0}` is a pullback
of `f` and `g`, and its arrow to `X` is not epic. So the claim is false. -/
theorem witness :
    (Epi g ∧ Pullback f g (zeroIn _) (zeroIn _) ∧ ¬ Epi (zeroIn (Mon.mk below))) ∧
    ¬ ∀ (C : Type 1) [Category.{0} C] {X Y Z P : C} (f : X ⟶ Z) (g : Y ⟶ Z) (p : P ⟶ X) (q : P ⟶ Y),
      Epi g → Pullback f g p q → Epi p := by
  have epic : Epi g := natInt.{0}.2.2.2.2.1
  exact ⟨⟨epic, pullback, not_epic⟩, fun claim => not_epic (claim _ f g _ _ epic pullback)⟩

end Arche.Lessons.Next.N6Match.FalseEpic
