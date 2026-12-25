import Arche.Developments.SquareIsTwo.Claim4

set_option autoImplicit false

namespace Arche.Developments.SquareIsTwo.Claim5

open Arche.Lessons.First.W1Sentences Syntax Claim4

/-!
Certificate for the claim `m5` of `dev.logic.sentences.truth.square-is-two`, stated in the problem
"Which laws hold where?".

The language of groups, its four sentences and the structure `groupWorld u m`, in which `e` means `u`
and `·` means `m`, are those of the claim `m4`. The set `{1, 2}` is `Fin 2`, with `0` and `1` in the
place of `1` and `2`.
-/

/-- The sentence is true in the structure. -/
def IsTrue {M : Type} (S : Str groupLang M) (φ : Formula groupLang) : Prop := ∀ a, φ.Holds S a

/-- The sentence is false in the structure. -/
def IsFalse {M : Type} (S : Str groupLang M) (φ : Formula groupLang) : Prop := ∀ a, ¬ φ.Holds S a

/-- The natural numbers with `0` and `+`. -/
def naturals : Str groupLang ℕ := groupWorld 0 (· + ·)

/-- The integers with `0` and the difference. -/
def differences : Str groupLang ℤ := groupWorld 0 (· - ·)

/-- The maps of a set with two elements to itself, with the identity and composition. -/
def maps : Str groupLang (Fin 2 → Fin 2) := groupWorld id (· ∘ ·)

/-- The answers `0` and `1`, with `0` and "one of the two, but not both". -/
def exclusive : Str groupLang Bool := groupWorld false xor

/-- The claim `m5`. -/
theorem certificate :
    -- the natural numbers: true, true, false, true
    (IsTrue naturals assoc ∧ IsTrue naturals neutral ∧ IsFalse naturals inverse ∧
      IsTrue naturals comm) ∧
    -- the integers with the difference: false, false, true, false
    (IsFalse differences assoc ∧ IsFalse differences neutral ∧ IsTrue differences inverse ∧
      IsFalse differences comm) ∧
    -- the maps of two things: true, true, false, false
    (IsTrue maps assoc ∧ IsTrue maps neutral ∧ IsFalse maps inverse ∧ IsFalse maps comm) ∧
    -- exclusive or: all true
    (IsTrue exclusive assoc ∧ IsTrue exclusive neutral ∧ IsTrue exclusive inverse ∧
      IsTrue exclusive comm) := by
  refine ⟨⟨fun _ => (Nat.add_assoc : ∀ x y z : ℕ, _), fun _ (n : ℕ) => ⟨n.add_zero, n.zero_add⟩,
      fun _ h => ?_, fun _ => (Nat.add_comm : ∀ x y : ℕ, _)⟩,
    ⟨fun _ h => ?_, fun _ h => ?_, fun _ (n : ℤ) => ⟨n, sub_self n, sub_self n⟩, fun _ h => ?_⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ h => ?_, fun _ h => ?_⟩,
    ⟨fun a => (holds_assoc _ _ a).2 (by decide), fun a => (holds_neutral _ _ a).2 (by decide),
      fun a => (holds_inverse _ _ a).2 (by decide), fun a => (holds_comm _ _ a).2 (by decide)⟩⟩
  · -- for `x = 1` there is no `y` with `1 + y = 0`
    obtain ⟨n, h1, -⟩ := (holds_inverse _ _ _).1 h 1
    exact absurd h1 (by omega)
  · exact absurd ((holds_assoc _ _ _).1 h 0 0 1) (by decide)
  · exact absurd ((holds_neutral _ _ _).1 h 1).2 (by decide)
  · exact absurd ((holds_comm _ _ _).1 h 1 0) (by decide)
  · -- the map that sends both to the first element
    obtain ⟨g, h1, -⟩ := (holds_inverse _ _ _).1 h fun _ => 0
    exact absurd (congrFun h1 1) (by simp)
  · -- the two constant maps
    exact absurd (congrFun ((holds_comm _ _ _).1 h (fun _ => 0) fun _ => 1) 0) (by simp)

end Arche.Developments.SquareIsTwo.Claim5
