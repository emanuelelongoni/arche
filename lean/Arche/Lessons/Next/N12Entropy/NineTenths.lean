import Arche.Lessons.Entropy.Product
import Arche.Lessons.FiniteChance.SourceCoding

/-!
# A coin that shows heads nine times out of ten

`true` is heads. In a code word `false` is the letter `0` and `true` is the letter `1`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.NineTenths
open Finset Real
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open Arche.Lessons.FiniteChance.SourceCoding (Word code)
open Arche.Lessons.Entropy.Product (prod)
open scoped Classical

/-- One toss. -/
def toss : Law Bool where
  w b := if b then 9 / 10 else 1 / 10
  pos b := by split_ifs <;> norm_num
  total := by rw [Fintype.sum_bool]; norm_num

lemma toss_pos (b : Bool) : 0 < toss.w b := by simp only [toss]; split_ifs <;> norm_num

/-- The entropy of a variable with two values. -/
lemma H_values {Ω : Type} [Fintype Ω] (p : Law Ω) (X : Ω → Bool) :
    H p X = info (mass p X true) * mass p X true + info (mass p X false) * mass p X false :=
  (group p X fun x => info (mass p X x)).symm.trans (Fintype.sum_bool _)

/-- About `0.469`. -/
lemma decimal :
    |info (1 / 10) * (1 / 10) + info (9 / 10) * (9 / 10) - 0.469| < (0.0005 : ℝ) := by
  have ten : log (10 : ℝ) = log 2 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have nine : log (9 : ℝ) = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  have e : info (1 / 10) * (1 / 10) + info (9 / 10) * (9 / 10) =
      (log 2 + log 5 - 9 / 10 * (2 * log 3)) / log 2 := by
    rw [info, info, one_div, log_inv, log_div (by norm_num) (by norm_num), ten, nine]
    field_simp [two.ne']
    ring
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have c := log_three_gt_d9
  have d := log_three_lt_d9
  have f := log_five_gt_d9
  have g := log_five_lt_d9
  rw [e, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ two, div_lt_iff₀ two]
  constructor <;> linarith

lemma toss_mass (b : Bool) : mass toss id b = toss.w b := by
  cases b <;> simp [mass]

/-- `H = 9/10 log₂ (10/9) + 1/10 log₂ 10`. -/
lemma entropy : H toss id = 9 / 10 * (log (10 / 9) / log 2) + 1 / 10 * (log 10 / log 2) := by
  rw [H_values, toss_mass, toss_mass]
  have : (10 / 9 : ℝ) = (9 / 10)⁻¹ := by norm_num
  simp only [toss, info, this, log_inv, one_div]
  simp
  ring

lemma entropy_decimal : |H toss id - 0.469| < 0.0005 := by
  have := decimal
  rw [H_values, toss_mass, toss_mass, add_comm]
  simpa only [toss, ite_true, Bool.false_eq_true, ite_false] using this

/-- In a prefix code for the two results each word has at least one letter. -/
lemma one_toss {l : Bool → ℕ} {w : Bool → Word} (h : code univ l w) :
    (∀ b, 1 ≤ l b) ∧ 1 ≤ E toss fun b => l b := by
  have a (b : Bool) : 1 ≤ l b := by
    by_contra! z
    have e : w b = [] := List.length_eq_zero_iff.mp (by rw [h.1 b (mem_univ b)]; omega)
    have := h.2 b (mem_univ b) (!b) (mem_univ _) (by rw [e]; exact List.nil_prefix)
    cases b <;> simp at this
  refine ⟨a, ?_⟩
  rw [← const toss 1]
  exact mono toss fun b => by exact_mod_cast a b

/-- `HH, HT, TH, TT` become `0, 10, 110, 111`. -/
def code2 (x : Fin 2 → Bool) : Word :=
  match x 0, x 1 with
  | true, true => [false]
  | true, false => [true, false]
  | false, true => [true, true, false]
  | false, false => [true, true, true]

/-- `HHH` becomes `0`, the rows with one tail `100, 101, 110`, the rows with two tails
`11100, 11101, 11110`, and `TTT` becomes `11111`. -/
def code3 (x : Fin 3 → Bool) : Word :=
  match x 0, x 1, x 2 with
  | true, true, true => [false]
  | true, true, false => [true, false, false]
  | true, false, true => [true, false, true]
  | false, true, true => [true, true, false]
  | true, false, false => [true, true, true, false, false]
  | false, true, false => [true, true, true, false, true]
  | false, false, true => [true, true, true, true, false]
  | false, false, false => [true, true, true, true, true]

lemma prefix2 : ∀ x y, code2 x <+: code2 y → x = y := by decide
lemma prefix3 : ∀ x y, code3 x <+: code3 y → x = y := by decide

/-- A sum over the rows of `n + 1` tosses, by the first toss. -/
lemma split {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, f x = ∑ x : Fin n → Bool, f (Matrix.vecCons true x) +
      ∑ x : Fin n → Bool, f (Matrix.vecCons false x) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

lemma last (f : (Fin 0 → Bool) → ℝ) : ∑ x, f x = f ![] := by
  rw [univ_unique, sum_singleton]; exact congrArg f (Subsingleton.elim _ _)

/-- prob.entropy.eg-nine-tenths. The entropy of one toss and its decimal value.
One toss: each word of a prefix code has a letter, so the average is at least `1`.
Two and three tosses: the chances of the rows, the codes are prefix codes, and their averages. -/
theorem nine_tenths :
    (H toss id = 9 / 10 * (log (10 / 9) / log 2) + 1 / 10 * (log 10 / log 2) ∧
      |H toss id - 0.469| < 0.0005) ∧
    (∀ l w, code univ l w → (∀ b, 1 ≤ l b) ∧ 1 ≤ E toss fun b => l b) ∧
    ((prod toss 2).w ![true, true] = 81 / 100 ∧ (prod toss 2).w ![true, false] = 9 / 100 ∧
      (prod toss 2).w ![false, true] = 9 / 100 ∧ (prod toss 2).w ![false, false] = 1 / 100 ∧
      code univ (fun x => (code2 x).length) code2 ∧
      E (prod toss 2) (fun x => (code2 x).length) = 1.29 ∧
      E (prod toss 2) (fun x => (code2 x).length) / 2 = 0.645) ∧
    (code univ (fun x => (code3 x).length) code3 ∧
      E (prod toss 3) (fun x => (code3 x).length) = 1.598 ∧
      |E (prod toss 3) (fun x => (code3 x).length) / 3 - 0.533| < 0.0005) := by
  have e2 : E (prod toss 2) (fun x => (code2 x).length) = 1.29 := by
    simp only [E, prod, split, last, Fin.prod_univ_two]
    simp [code2, toss]
    norm_num
  have e3 : E (prod toss 3) (fun x => (code3 x).length) = 1.598 := by
    simp only [E, prod, split, last, Fin.prod_univ_three]
    simp [code3, toss]
    norm_num
  refine ⟨⟨entropy, entropy_decimal⟩, fun l w h => one_toss h, ⟨?_, ?_, ?_, ?_,
    ⟨fun _ _ => rfl, fun x _ y _ => prefix2 x y⟩, e2, by rw [e2]; norm_num⟩,
    ⟨fun _ _ => rfl, fun x _ y _ => prefix3 x y⟩, e3, by rw [e3, abs_lt]; norm_num⟩ <;>
    simp [prod, toss, Fin.prod_univ_two] <;> norm_num

end Arche.Lessons.Next.N12Entropy.NineTenths
