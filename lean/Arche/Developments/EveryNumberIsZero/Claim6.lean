import Mathlib.Data.List.Count
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.logic.sentences.rules.every-number-is-zero`, stated in the problem
"Four rules for three letters".
-/

namespace Arche.Developments.EveryNumberIsZero.Claim6

/-- The three letters. -/
inductive Letter
  | M | I | U
  deriving DecidableEq

open Letter

/-- The four rules. In the second one the word begins with its first `M`; that this is no restriction is a
part of the certificate. -/
inductive Step : List Letter → List Letter → Prop
  | addU (w : List Letter) : Step (w ++ [I]) (w ++ [I, U])
  | double (w : List Letter) : Step (M :: w) (M :: (w ++ w))
  | replace (v w : List Letter) : Step (v ++ [I, I, I] ++ w) (v ++ [U] ++ w)
  | strike (v w : List Letter) : Step (v ++ [U, U] ++ w) (v ++ w)

/-- The words that can be obtained from a given one in finitely many steps. -/
def From : List Letter → List Letter → Prop := Relation.ReflTransGen Step

/-- What the rules do to the number of the letters `I`. -/
theorem count_step {v w : List Letter} (h : Step v w) :
    w.count I = v.count I ∨ w.count I = 2 * v.count I ∨ w.count I + 3 = v.count I := by
  cases h with
  | addU w => left; simp
  | double w => right; left; simp; omega
  | replace v w => right; right; simp; omega
  | strike v w => left; simp

/-- The property that every step respects. -/
theorem step_respects {v w : List Letter} (h : Step v w) (hv : ¬ 3 ∣ v.count I) : ¬ 3 ∣ w.count I := by
  have := count_step h
  omega

theorem not_dvd {w : List Letter} (h : From [M, I] w) : ¬ 3 ∣ w.count I := by
  induction h with
  | refl => decide
  | tail _ s ih => exact step_respects s ih

/-- The number of the letters `M` and the first letter do not change. -/
theorem form {w : List Letter} (h : From [M, I] w) : ∃ t, w = M :: t ∧ M ∉ t := by
  have key : w.head? = some M ∧ w.count M = 1 := by
    induction h with
    | refl => decide
    | tail _ s ih =>
      obtain ⟨h1, h2⟩ := ih
      cases s with
      | addU w => cases w <;> simp_all
      | double w => simp_all
      | replace v w => cases v <;> simp_all
      | strike v w => cases v <;> simp_all
  obtain ⟨h1, h2⟩ := key
  cases w with
  | nil => simp at h1
  | cons c t =>
    obtain rfl : c = M := by simpa using h1
    exact ⟨t, rfl, by simpa [List.count_eq_zero] using h2⟩

/-- The claim `m6`. -/
theorem certificate :
    -- part 1: MI, MII, MIIII, MUI
    (Step [M, I] [M, I, I] ∧ Step [M, I, I] [M, I, I, I, I] ∧ Step [M, I, I, I, I] [M, U, I] ∧
      From [M, I] [M, U, I]) ∧
    -- the example of the second rule
    Step [M, I, U] [M, I, U, I, U] ∧
    -- a word that can be obtained has one `M`, at its beginning
    (∀ w, From [M, I] w → ∃ t, w = M :: t ∧ M ∉ t) ∧
    -- what the four rules do to the number of the `I`
    ((∀ w, (w ++ [I, U]).count I = (w ++ [I]).count I) ∧
      (∀ w, (M :: (w ++ w)).count I = 2 * (M :: w).count I) ∧
      (∀ v w, (v ++ [U] ++ w).count I + 3 = (v ++ [I, I, I] ++ w).count I) ∧
      ∀ v w, (v ++ w).count I = (v ++ [U, U] ++ w).count I) ∧
    -- every step respects "the number of the `I` is not divisible by 3"
    (∀ v w, Step v w → ¬ 3 ∣ v.count I → ¬ 3 ∣ w.count I) ∧
    -- so it holds for every word that can be obtained
    (∀ w, From [M, I] w → ¬ 3 ∣ w.count I) ∧
    -- part 2: MU cannot be obtained
    ¬ From [M, I] [M, U] := by
  have s1 : Step [M, I] [M, I, I] := .double [I]
  have s2 : Step [M, I, I] [M, I, I, I, I] := .double [I, I]
  have s3 : Step [M, I, I, I, I] [M, U, I] := .replace [M] [I]
  refine ⟨⟨s1, s2, s3, .tail (.tail (.single s1) s2) s3⟩, .double [I, U], fun _ => form,
    ⟨by simp, fun w => ?_, fun v w => ?_, by simp⟩, fun _ _ => step_respects, fun _ => not_dvd,
    fun h => not_dvd h (by decide)⟩
  · simp; omega
  · simp; omega

end Arche.Developments.EveryNumberIsZero.Claim6
