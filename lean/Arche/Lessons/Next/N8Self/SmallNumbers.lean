import Arche.Lessons.TypesAndTruth.SecondIncompleteness

/-!
# What arithmetic knows about small numbers

In `PA` the relation `x < y` is written as the equation `S x ∸ y = 0`. By completeness a sentence is
provable in `PA` if it holds in every model. So "argue in `PA`" becomes "argue in a model `I`",
where induction is allowed for formulas only.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.SmallNumbers
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.TypesAndTruth.SecondIncompleteness

variable {k : ℕ} {I : Mod}

/-- The formula `s < t`, which is `S s ∸ t = 0`. The symbol `sub` takes the arguments `(y, x)` for
`x ∸ y`. -/
def lt (s t : Tm (Empty ⊕ Fin k)) : Fm Empty k := .eq (a2 sub t s.succ) .zero

/-- `x < y` for elements of a model. -/
def Lt (x y : I.M) : Prop := I.fn sub ![y, I.S x] = I.z

lemma sat_lt (e : Empty ⊕ Fin k → I.M) (s t : Tm (Empty ⊕ Fin k)) :
    I.Sat e (lt s t) ↔ Lt (I.tm e s) (I.tm e t) := by
  simp only [lt, Interp.Sat, tm_a2, tm_S, tm_z, Lt]

/-! ### Step 1 -/

/-- `S x ∸ S y = x ∸ y`, by induction on `y`. -/
lemma take_one (x y : I.M) : I.fn sub ![I.S y, I.S x] = I.fn sub ![y, x] :=
  Mod.ind_eq (f := fun y => I.fn sub ![I.S y, I.S x]) (g := fun y => I.fn sub ![y, x])
    (by tm) (by tm)
    -- `p(S x) = x`
    (by rw [sub_S, sub_z, sub_z, pred_S])
    -- `S x ∸ S S y = p(S x ∸ S y) = p(x ∸ y) = x ∸ S y`
    (fun y h => by rw [sub_S _ (I.S y), h, sub_S]) y

/-- `0 ∸ y = 0`, by induction on `y`. -/
lemma none_left (y : I.M) : I.fn sub ![y, I.z] = I.z :=
  Mod.ind_eq (f := fun y => I.fn sub ![y, I.z]) (g := fun _ => I.z) (by tm) (by tm) (sub_z _)
    (fun y h => by rw [sub_S, h, pred_z]) y

lemma not_lt_zero (x : I.M) : ¬ Lt x I.z := by
  rw [Lt, sub_z]; exact Mod.S_ne x
lemma zero_lt (y : I.M) : Lt I.z (I.S y) := by rw [Lt, take_one, none_left]
lemma lt_succ (x y : I.M) : Lt (I.S x) (I.S y) ↔ Lt x y := by rw [Lt, take_one, Lt]

/-! ### Step 2 and Step 3 -/

/-- Step 2: what lies below the numeral of `n` is one of the numerals `0, …, n - 1`. -/
lemma below : ∀ (n : ℕ) (x : I.M), Lt x (I.num n) → ∃ i < n, x = I.num i
  | 0, x, h => absurd h (not_lt_zero x)
  | n + 1, x, h => by
    rcases Mod.cases x with rfl | ⟨y, rfl⟩
    · exact ⟨0, n.succ_pos, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := below n y ((lt_succ _ _).1 h)
      exact ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩

/-- Step 3: an element is below the numeral of `n`, equal to it, or above it. -/
lemma compare : ∀ (n : ℕ) (x : I.M), Lt x (I.num n) ∨ x = I.num n ∨ Lt (I.num n) x
  | 0, x => by
    rcases Mod.cases x with rfl | ⟨y, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (zero_lt y))
  | n + 1, x => by
    rcases Mod.cases x with rfl | ⟨y, rfl⟩
    · exact .inl (zero_lt _)
    · rcases compare n y with h | rfl | h
      · exact .inl ((lt_succ _ _).2 h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr ((lt_succ _ _).2 h))

/-! ### The sentences -/

/-- The formula `x = 0 ∨ x = 1 ∨ ⋯ ∨ x = n`. -/
def upto : ℕ → Fm Empty 1
  | 0 => .eq (x_ 0) (.num 0)
  | n + 1 => .or (upto n) (.eq (x_ 0) (.num (n + 1)))
/-- The sentence (a) for `n`. -/
def sentA : ℕ → Fm Empty 0
  | 0 => .all (lt (x_ 0) (.num 0)).neg
  | n + 1 => .all (.imp (lt (x_ 0) (.num (n + 1))) (upto n))
/-- The sentence (b) for `n`. -/
def sentB (n : ℕ) : Fm Empty 0 :=
  .all (.or (lt (x_ 0) (.num n)) (.or (.eq (x_ 0) (.num n)) (lt (.num n) (x_ 0))))

lemma sat_upto (e : Empty ⊕ Fin 1 → I.M) : ∀ n, I.Sat e (upto n) ↔ ∃ i < n + 1, e (.inr 0) = I.num i
  | 0 => by
    simp only [upto, Interp.Sat, tm_num]
    exact ⟨fun h => ⟨0, Nat.one_pos, h⟩, fun ⟨i, hi, h⟩ => by
      obtain rfl : i = 0 := by omega
      exact h⟩
  | n + 1 => by
    simp only [upto, Interp.Sat, tm_num, sat_upto e n]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n + 1, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact .inl ⟨i, h', h⟩
      · exact .inr h

/-- `logic.self.small-numbers.proof`. The first five lines say that the symbols are those of the
atom: `PA` proves `p(0) = 0`, `p(S x) = x`, `x ∸ 0 = x` and `x ∸ S y = p(x ∸ y)`, and in `ℕ` the
symbol `∸` means the difference that is `0` instead of negative. For every `n` the theory `PA` proves
(a) `∀x (x < n → x = 0 ∨ ⋯ ∨ x = n - 1)`, which for `n = 0` is `∀x ¬ x < 0`, and
(b) `∀x (x < n ∨ x = n ∨ n < x)`. -/
theorem small_numbers :
    (PA (.eq (a1 pred .zero) .zero) ∧
      PA (.all (.eq (a1 pred (x_ 0).succ) (x_ 0))) ∧
      PA (.all (.eq (a2 sub .zero (x_ 0)) (x_ 0))) ∧
      PA (.all (.all (.eq (a2 sub (x_ 1).succ (x_ 0)) (a1 pred (a2 sub (x_ 1) (x_ 0)))))) ∧
      ∀ x y : ℕ, sub.ev ![y, x] = x - y) ∧
    ∀ n, PA (sentA n) ∧ PA (sentB n) := by
  refine ⟨⟨(pa_iff _).2 fun I => ?_, (pa_iff _).2 fun I a => ?_, (pa_iff _).2 fun I a => ?_,
    (pa_iff _).2 fun I a b => ?_, ev_sub⟩, fun n => ⟨(pa_iff _).2 fun I => ?_,
    (pa_iff _).2 fun I a => ?_⟩⟩
  · simp only [Interp.Holds, Interp.Sat, tm_a1, tm_z]; exact pred_z
  · simp only [Interp.Sat, tm_a1, tm_S]; exact pred_S _
  · simp only [Interp.Sat, tm_a2, tm_z]; exact sub_z _
  · simp only [Interp.Sat, tm_a2, tm_a1, tm_S]; exact sub_S _ _
  · cases n with
    | zero =>
      intro a
      rw [I.sat_neg, sat_lt, tm_num]; exact not_lt_zero _
    | succ n =>
      intro a
      rw [I.sat_imp, sat_lt, tm_num, sat_upto]; exact below (n + 1) _
  · simp only [Interp.Sat, sat_lt, tm_num]; exact compare n _

end Arche.Lessons.Next.N8Self.SmallNumbers
