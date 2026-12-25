import Arche.Lessons.First.W1Sentences.Semantics
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.SquareIsTwo.Claim1

open Arche.Lessons.First.W1Sentences.Syntax Function

/-!
Certificate for the claim `m1` of `dev.logic.sentences.truth.square-is-two`, stated in the opening and
in the section "A world for the marks".

Languages, formulas, structures and truth are those of the certificates of `logic.sentences.language`
and `logic.sentences.truth`. The variable `y` of the reading is the variable number `1`, and `x` is
the variable number `0`.
-/

/-- The function symbols of the language of calculating: the constants `0` and `1`, and `+` and `·`
with two places. -/
inductive CalcFn : ℕ → Type
  | zero : CalcFn 0
  | one : CalcFn 0
  | add : CalcFn 2
  | mul : CalcFn 2

/-- A language with the function symbols `0`, `1`, `+`, `·` and the relation symbols `R`. -/
def Calc (R : ℕ → Type) : Language.{0, 0} := ⟨CalcFn, R⟩

/-- The language of calculating, without relation symbols. -/
abbrev calcLang : Language.{0, 0} := Calc fun _ => Empty

section
variable {R : ℕ → Type}

/-- The term `0`. -/
def zero : Term (Calc R) := .app (k := 0) CalcFn.zero ![]

/-- The term `1`. -/
def one : Term (Calc R) := .app (k := 0) CalcFn.one ![]

/-- The term `s + t`. -/
def add (s t : Term (Calc R)) : Term (Calc R) := .app (k := 2) CalcFn.add ![s, t]

/-- The term `s · t`. -/
def mul (s t : Term (Calc R)) : Term (Calc R) := .app (k := 2) CalcFn.mul ![s, t]

/-- The meaning of the four function symbols in a set with `0`, `1`, `+` and `·`. -/
def calcFn (M : Type) [Zero M] [One M] [Add M] [Mul M] :
    {k : ℕ} → CalcFn k → (Fin k → M) → M
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .add, v => v 0 + v 1
  | _, .mul, v => v 0 * v 1

/-- The formula `y · y = 1 + 1`. -/
def equation : Formula (Calc R) := .eq (mul (.var 1) (.var 1)) (add one one)

/-- The sentence `∃ y, y · y = 1 + 1`. -/
def squareIsTwo : Formula (Calc R) := .ex 1 equation

theorem squareIsTwo_free : (squareIsTwo : Formula (Calc R)).free = ∅ := by
  ext x
  simp [squareIsTwo, equation, mul, add, one, Formula.free, Term.vars]

end

/-- The structure for the language of calculating given by the `0`, `1`, `+` and `·` of `M`. -/
def world (M : Type) [Zero M] [One M] [Add M] [Mul M] : Str calcLang M where
  fn := calcFn M
  rel := fun r => nomatch r

/-- What the sentence says in such a structure. -/
theorem holds_iff (M : Type) [Zero M] [One M] [Add M] [Mul M] (a : ℕ → M) :
    squareIsTwo.Holds (world M) a ↔ ∃ y : M, y * y = 1 + 1 := Iff.rfl

/-- No fraction has the square 2. -/
theorem rat_ne (y : ℚ) : y * y ≠ 1 + 1 := by
  intro h
  refine (irrational_iff_ne_rational √2).1 irrational_sqrt_two |y|.num |y|.den ?_ ?_
  · exact_mod_cast |y|.den_nz
  have h1 : √2 = ((|y| : ℚ) : ℝ) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by exact_mod_cast abs_nonneg y)]
    have h2 : |y| * |y| = 2 := by rw [abs_mul_abs_self, h]; norm_num
    exact_mod_cast h2.symm
  rw [h1]
  exact_mod_cast (Rat.num_div_den |y|).symm

theorem real_iff (y : ℝ) : y * y = 1 + 1 ↔ y = √2 ∨ y = -√2 := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_self_eq_mul_self_iff, h]
  norm_num

/-- The claim `m1`. -/
theorem certificate :
    -- one fixed row of signs, and it is a sentence
    ((squareIsTwo : Formula calcLang) = .ex 1 (.eq (mul (.var 1) (.var 1)) (add one one)) ∧
      (squareIsTwo : Formula calcLang).free = ∅) ∧
    -- it is false in `ℚ`: no element given to `y` makes the equation true
    ((∀ a, ¬ squareIsTwo.Holds (world ℚ) a) ∧
      ∀ a, {y : ℚ | equation.Holds (world ℚ) (update a 1 y)} = ∅) ∧
    -- it is true in `ℝ`, for exactly two `y`
    ((∀ a, squareIsTwo.Holds (world ℝ) a) ∧
      ∀ a, {y : ℝ | equation.Holds (world ℝ) (update a 1 y)} = {√2, -√2} ∧
        {y : ℝ | equation.Holds (world ℝ) (update a 1 y)}.ncard = 2) ∧
    -- it is true on the clock with seven hours, exactly for `3` and `4`
    ((∀ a, squareIsTwo.Holds (world (ZMod 7)) a) ∧
      ∀ a, {y : ZMod 7 | equation.Holds (world (ZMod 7)) (update a 1 y)} = {3, 4}) ∧
    -- it is false on the clock with five hours, and true on the clock with two hours
    (∀ a, ¬ squareIsTwo.Holds (world (ZMod 5)) a) ∧
    (∀ a, squareIsTwo.Holds (world (ZMod 2)) a) ∧
    -- the squares on the clocks with seven and with five hours; `1 + 1` with two hours
    ([0, 1, 2, 3, 4, 5, 6].map fun y : ZMod 7 => y * y) = [0, 1, 4, 2, 2, 4, 1] ∧
    ([0, 1, 2, 3, 4].map fun y : ZMod 5 => y * y) = [0, 1, 4, 4, 1] ∧
    ((1 : ZMod 2) + 1 = 0 ∧ (0 : ZMod 2) * 0 = 0) := by
  have hR : ∀ a, {y : ℝ | equation.Holds (world ℝ) (update a 1 y)} = {√2, -√2} :=
    fun a => Set.ext real_iff
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨⟨rfl, squareIsTwo_free⟩, ⟨fun a ⟨y, h⟩ => rat_ne y h, fun a => ?_⟩,
    ⟨fun a => ⟨√2, (real_iff _).2 (Or.inl rfl)⟩, fun a => ⟨hR a, ?_⟩⟩,
    ⟨fun a => (holds_iff _ a).2 (by decide), fun a => ?_⟩,
    fun a => mt (holds_iff _ a).1 (by decide), fun a => (holds_iff _ a).2 (by decide),
    by decide, by decide, by decide⟩
  · exact Set.eq_empty_of_forall_notMem rat_ne
  · rw [hR, Set.ncard_pair (by linarith)]
  · have h : ∀ y : ZMod 7, y * y = 1 + 1 ↔ y = 3 ∨ y = 4 := by decide
    exact Set.ext h

end Arche.Developments.SquareIsTwo.Claim1
