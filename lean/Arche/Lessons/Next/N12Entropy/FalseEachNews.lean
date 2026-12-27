import Arche.Lessons.Next.N12Entropy.NineTenths

/-!
# A test for a rare disease

Ten persons are equally likely. Person `0` is ill; the test is positive for the persons `0` and `1`,
that is for every ill person and for one of the nine healthy ones.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.FalseEachNews
open Finset Real
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open Arche.Lessons.Next.N12Entropy.NineTenths (H_values decimal)
open scoped Classical

/-- The refuted claim: `H(X | Y = y) ≤ H(X)` for every value `y` with a positive chance. -/
def Claim : Prop := ∀ (Ω α β : Type) [Fintype Ω] [Fintype α] [Fintype β] (p : Law Ω)
  (X : Ω → α) (Y : Ω → β) (y : β), 0 < mass p Y y → H (given p Y y) X ≤ H p X

/-- A person, chosen among ten. -/
def person : Law (Fin 10) := uniform (Fin 10)
/-- Whether the person is ill. -/
def ill (i : Fin 10) : Bool := decide (i = 0)
/-- Whether the test is positive. -/
def positive (i : Fin 10) : Bool := decide (i = 0 ∨ i = 1)

lemma chance {α : Type} [DecidableEq α] (Z : Fin 10 → α) (a : α) :
    mass person Z a = #(univ.filter fun i => Z i = a) / 10 := by
  simp [mass, person, uniform, ← sum_filter, div_eq_mul_inv]

lemma ill_true : mass person ill true = 1 / 10 := by
  rw [chance, (by decide : #(univ.filter fun i => ill i = true) = 1)]; norm_num

lemma ill_false : mass person ill false = 9 / 10 := by
  rw [chance, (by decide : #(univ.filter fun i => ill i = false) = 9)]; norm_num

/-- The test is positive with the chance `1/10 + 9/10 * 1/9 = 1/5`. -/
lemma positive_true : mass person positive true = 1 / 10 + 9 / 10 * (1 / 9) := by
  rw [chance, (by decide : #(univ.filter fun i => positive i = true) = 2)]; norm_num

lemma positive_false : mass person positive false = 4 / 5 := by
  rw [chance, (by decide : #(univ.filter fun i => positive i = false) = 8)]; norm_num

/-- The conditional chances. -/
lemma after_test (y x : Bool) (h : 0 < mass person positive y) :
    mass (given person positive y) ill x =
      mass person (pair ill positive) (x, y) / mass person positive y := by
  rw [given, dite_eq_left h]
  simp only [mass, pair, Prod.mk.injEq, sum_div]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

lemma pairs (x y : Bool) : mass person (pair ill positive) (x, y) =
    if x then (if y then 1 / 10 else 0) else (if y then 1 / 10 else 4 / 5) := by
  rw [chance]
  have c : #(univ.filter fun i => pair ill positive i = (x, y)) =
      if x then (if y then 1 else 0) else (if y then 1 else 8) := by
    revert x y; decide
  rw [c]
  cases x <;> cases y <;> norm_num

/-- A person with a positive test is ill with the chance `1/2`. -/
lemma after_positive (x : Bool) : mass (given person positive true) ill x = 1 / 2 := by
  rw [after_test _ _ (by rw [positive_true]; norm_num), pairs, positive_true]
  cases x <;> norm_num

/-- A person with a negative test is surely healthy. -/
lemma after_negative (x : Bool) :
    mass (given person positive false) ill x = if x then 0 else 1 := by
  rw [after_test _ _ (by rw [positive_false]; norm_num), pairs, positive_false]
  cases x <;> norm_num

lemma H_positive : H (given person positive true) ill = 1 := by
  rw [H_values, after_positive, after_positive]
  simp only [info, one_div, log_inv, neg_neg, div_self two.ne']
  norm_num

lemma H_negative : H (given person positive false) ill = 0 := by
  rw [H_values, after_negative, after_negative]; simp [info]

/-- `H(X) < 1`, because the two values of `X` are not equally likely. -/
lemma H_ill : H person ill < 1 := by
  have b := (bounds person ill).2
  rw [Fintype.card_bool, Nat.cast_ofNat, div_self two.ne'] at b
  refine b.1.lt_of_ne fun e => ?_
  have := congrFun (b.2.mp e) true
  rw [ill_true] at this
  norm_num [uniform] at this

lemma H_ill_decimal : |H person ill - 0.469| < 0.0005 := by
  rw [H_values, ill_true, ill_false]; exact decimal

/-- The average uncertainty after the test. -/
lemma average : C person ill positive = 1 / 5 := by
  have : (univ : Finset Bool) = {true, false} := rfl
  rw [splitH, this, sum_pair (by decide), H_positive, H_negative, positive_true, positive_false]
  norm_num

/-- prob.entropy.false-each-news.witness. The chances of the test, `H(X | Y = positive) = 1` and
`H(X) < 1`, so the claim is false. The decimal value of `H(X)`. What is true: a negative test makes
sure that the person is healthy, and the average uncertainty `H(X | Y) = 1/5` is at most `H(X)`. -/
theorem witness :
    (mass person ill true = 1 / 10 ∧ mass person positive true = 1 / 5 ∧
      mass (given person positive true) ill true = 1 / 2) ∧
    H (given person positive true) ill = 1 ∧ H person ill < 1 ∧ ¬ Claim ∧
    |H person ill - 0.469| < 0.0005 ∧
    (mass (given person positive false) ill false = 1 ∧
      H (given person positive false) ill = 0 ∧ C person ill positive = 1 / 5 ∧
      C person ill positive ≤ H person ill) := by
  have pos : mass person positive true = 1 / 5 := by rw [positive_true]; norm_num
  refine ⟨⟨ill_true, pos, after_positive true⟩, H_positive, H_ill, fun c => ?_, H_ill_decimal,
    by simpa using after_negative false, H_negative, average, (joint person ill positive).2.1⟩
  have := c _ _ _ person ill positive true (by rw [pos]; norm_num)
  rw [H_positive] at this
  exact this.not_gt H_ill

end Arche.Lessons.Next.N12Entropy.FalseEachNews
