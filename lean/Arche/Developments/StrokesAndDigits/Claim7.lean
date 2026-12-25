import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Common
import Arche.Developments.StrokesAndDigits.Claim1

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.logic.objects.univalence.strokes-and-digits`, the problem
"What becomes of if?". The type `𝟐` is `Bool`, and the exchange `n` is `not`.
-/

namespace Arche.Developments.StrokesAndDigits.Claim7
open Claim1

universe u v

/-- The operation `m'` with `m' (a, b) = n (m (n a, n b))` -/
def swapped (m : Bool → Bool → Bool) : Bool → Bool → Bool := fun a b => !(m (!a) (!b))

/-- `if a, then b` -/
def ifThen (a b : Bool) : Bool := !a || b

/-- `a` is equal to `b` -/
def equal (a b : Bool) : Bool := a == b

/-- `swapped m` is the operation that is carried along the exchange. -/
theorem swapped_carried (m : Bool → Bool → Bool) : Carried not m (swapped m) := fun a b => by
  simp only [swapped, Bool.not_not]

/-- A distributive law is carried along each dictionary, if both operations are carried along the
same one. -/
theorem carry_distrib {A : Type u} {B : Type v} {f : A → B} {h : B → A} (fh : ∀ b, f (h b) = b)
    {m k : A → A → A} {m' k' : B → B → B} (cm : Carried f m m') (ck : Carried f k k')
    (hm : ∀ a b c, m a (k b c) = k (m a b) (m a c)) (a b c : B) :
    m' a (k' b c) = k' (m' a b) (m' a c) := by
  rw [← fh a, ← fh b, ← fh c, ck, cm, hm, ← ck, cm, cm]

theorem and_swapped : swapped and = or := by funext a b; cases a <;> cases b <;> rfl
theorem or_swapped : swapped or = and := by funext a b; cases a <;> cases b <;> rfl

/-- The claim `m7`. -/
theorem certificate :
    -- `swapped m` is the only operation that is carried from `m` along the exchange
    (∀ m m' : Bool → Bool → Bool, (∀ a b, m' (!a) (!b) = !(m a b)) ↔ m' = swapped m) ∧
    -- "or" becomes "and"
    swapped or = and ∧
    -- "if `a`, then `b`" is false only for `a` true, `b` false; it becomes "`b` and not `a`"
    ((∀ a b, ifThen a b = false ↔ a = true ∧ b = false) ∧
      (∀ a b, swapped ifThen a b = true ↔ a = false ∧ b = true) ∧
      ∀ a b, swapped ifThen a b = (b && !a)) ∧
    -- "equal" becomes "either `a` or `b`"
    ((∀ a b, swapped equal a b = true ↔ a ≠ b) ∧ swapped equal = xor) ∧
    -- if the first distributive law holds for `m` and `k`, it holds for the carried operations; from
    -- the law for "and" and "or" one gets the one for "or" and "and"
    ((∀ m k : Bool → Bool → Bool, (∀ a b c, m a (k b c) = k (m a b) (m a c)) →
        ∀ a b c, swapped m a (swapped k b c) = swapped k (swapped m a b) (swapped m a c)) ∧
      (∀ a b c : Bool, (a && (b || c)) = ((a && b) || (a && c))) ∧
      swapped and = or ∧ swapped or = and ∧
      ∀ a b c : Bool, (a || (b && c)) = ((a || b) && (a || c))) ∧
    -- the operations that stay as they are: the condition, the two free values, and the four
    ((∀ m : Bool → Bool → Bool, swapped m = m ↔ ∀ a b, m (!a) (!b) = !(m a b)) ∧
      (∀ x y : Bool, ∃! m : Bool → Bool → Bool, swapped m = m ∧ m true true = x ∧ m true false = y) ∧
      (∀ m : Bool → Bool → Bool, swapped m = m ↔
        m = (fun a _ => a) ∨ m = (fun _ b => b) ∨ m = (fun a _ => !a) ∨ m = fun _ b => !b) ∧
      (Finset.univ.filter fun m : Bool → Bool → Bool => swapped m = m).card = 4) := by
  have dist : ∀ m k : Bool → Bool → Bool, (∀ a b c, m a (k b c) = k (m a b) (m a c)) →
      ∀ a b c, swapped m a (swapped k b c) = swapped k (swapped m a b) (swapped m a c) :=
    fun m k => carry_distrib Bool.not_not (swapped_carried m) (swapped_carried k)
  refine ⟨fun m m' => carried_iff Bool.not_not Bool.not_not m m', or_swapped,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨dist, Bool.and_or_distrib_left, and_swapped, or_swapped, ?_⟩, ⟨by decide, ?_, by decide,
      by decide⟩⟩
  · have := dist and or Bool.and_or_distrib_left
    rwa [and_swapped, or_swapped] at this
  · intro x y
    refine ⟨fun a b => if a then (if b then x else y) else (if b then !y else !x), ?_, ?_⟩
    · revert x y; decide
    · revert x y; decide

end Arche.Developments.StrokesAndDigits.Claim7
