import Arche.Lessons.First.W1Types.OnePoint
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.logic.objects.constructors.a-world-of-points`, stated in the
section "A world of points". It uses the certificate of `logic.typed.one-point`: `Der False` is the
system with the rules for functions, pairs, equations, numbers and the empty type, without a type of
types, and `Full A` says that the type `A` is a point in the world of the page.
-/

namespace Arche.Developments.AWorldOfPoints.Claim1
open Arche.Lessons.TypesAndTruth.DependentTypes Arche.Lessons.First.W1Types.OnePoint
open Tm Judg

universe u

/-- On a clock with `k + 1` hours one comes from `0` to every hour by going on. -/
theorem clock_induction (k : ℕ) (C : ZMod (k + 1) → Type u) (c : Nonempty (C 0))
    (e : ∀ n, Nonempty (C n) → Nonempty (C (n + 1))) (n : ZMod (k + 1)) : Nonempty (C n) := by
  have h : ∀ m : ℕ, Nonempty (C (m : ZMod (k + 1))) := fun m => by
    induction m with
    | zero => rwa [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ]; exact e _ ih
  rw [← ZMod.natCast_zmod_val n]
  exact h _

/-- The claim `m1`. -/
theorem certificate :
    -- the world: `0` is empty, `N` is a point, pairs, functions, and every equation is a point
    (¬ Full .bot ∧ Full .nat ∧ (∀ A B, Full (.sig A B) ↔ Full A ∧ Full B) ∧
      (∀ A B, ¬ Full (.pi A B) ↔ Full A ∧ ¬ Full B) ∧ ∀ A a a', Full (.eq A a a')) ∧
    -- a type that depends on variables is the same whatever is put for them
    (∀ Γ A, Der False (ty Γ A) → ∀ σ, Full (A.sub σ) ↔ Full A) ∧
    -- so `C(n)` is the same for all `n`, and `C(a, a', q)` is the same as `C(x, x, refl_x)`
    (∀ Γ C, Der False (ty (.nat :: Γ) C) → ∀ n, Full (C.at1 n) ↔ Full (C.at1 .zero)) ∧
    (∀ Γ A C, Der False (ty (eqCtx Γ A) C) → ∀ a a' q, Full (C.at3 a a' q) ↔ Full C.diag) ∧
    -- the rules hold: what has an element is a point if the assumptions are, and types that are
    -- equal by computation are both points or both empty
    (∀ Γ a A, Der False (tm Γ a A) → (∀ B ∈ Γ, Full B) → Full A) ∧
    (∀ Γ A A', Der False (tyEq Γ A A') → (Full A ↔ Full A')) ∧
    -- `0 = 1` is a point, `(0 = 1) → 0` is empty, and nobody can write down an element of it
    (Full (.eq .nat .zero (.succ .zero)) ∧ ¬ Full (arr (.eq .nat .zero (.succ .zero)) .bot) ∧
      ¬ ∃ t, Der False (tm [] t (arr (.eq .nat .zero (.succ .zero)) .bot))) ∧
    -- a clock with three hours: induction holds, and `s(2) = 0`
    ((∀ C : ZMod 3 → Type u, Nonempty (C 0) → (∀ n, Nonempty (C n) → Nonempty (C (n + 1))) →
        ∀ n, Nonempty (C n)) ∧ (2 : ZMod 3) + 1 = 0) ∧
    -- a clock with a single hour: there is one number, and `s(0) = 0`
    ((∀ n : ZMod 1, n = 0) ∧ (0 : ZMod 1) + 1 = 0) := by
  have same : ∀ {Γ A}, Der False (ty Γ A) → ∀ σ, Full (A.sub σ) ↔ Full A :=
    fun h σ => (sub_value (sound h) σ).2
  refine ⟨⟨id, trivial, fun _ _ => Iff.rfl, fun _ _ => Classical.not_imp, fun _ _ _ => trivial⟩,
    fun _ _ h => same h, fun _ _ h _ => (same h _).trans (same h _).symm,
    fun _ _ _ h _ _ _ => (same h _).trans (same h _).symm, one_point.2.1,
    fun _ _ _ h => (sound h).2.2, ⟨trivial, value_of_the_type, one_point.1⟩,
    ⟨clock_induction 2, by decide⟩, by decide, by decide⟩

end Arche.Developments.AWorldOfPoints.Claim1
