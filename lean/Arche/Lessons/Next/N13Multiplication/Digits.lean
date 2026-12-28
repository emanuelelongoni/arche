import Arche.Lessons.Algorithms.Karatsuba

/-! Multiplication of whole numbers given by digits, with every step on digits counted.

A digit is an element of `Fin B`, and a number is a list of digits, the lowest digit first.
`Counted` is the type of results with numbers of steps from the file on Karatsuba's method for
polynomials; here `mults` counts the multiplications of digits and `adds` counts all the other
steps (additions, subtractions and comparisons of digits). -/

namespace Arche.Lessons.Next.N13Multiplication.Digits

open Arche.Lessons.Algorithms.Karatsuba (Counted choice pow_bound log_bound
  pure_val pure_mults pure_adds bind_val bind_mults bind_adds)

variable {B : ℕ}

/-! ### The steps: the only operations that look at digits -/

/-- Multiply two digits: the low digit and the high digit of the product. -/
def mulDigit (x y : Fin B) : Counted (Fin B × Fin B) :=
  ⟨(⟨x * y % B, Nat.mod_lt _ x.pos⟩,
    ⟨x * y / B, Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' x.2 y.2)⟩), 1, 0⟩

/-- Add two digits and a carry: a digit and the new carry. -/
def addDigit (x y : Fin B) (c : Bool) : Counted (Fin B × Bool) :=
  ⟨(⟨(x + y + c.toNat) % B, Nat.mod_lt _ x.pos⟩, decide (B ≤ x + y + c.toNat)), 0, 1⟩

/-- Subtract a digit and a carry from a digit: a digit and the new carry. -/
def subDigit (x y : Fin B) (c : Bool) : Counted (Fin B × Bool) :=
  ⟨(⟨(x + B - (y + c.toNat)) % B, Nat.mod_lt _ x.pos⟩, decide ((x : ℕ) < y + c.toNat)), 0, 1⟩

/-- Compare two digits. -/
def cmpDigit (x y : Fin B) : Counted Ordering := ⟨compare (x : ℕ) y, 0, 1⟩

lemma mulDigit_val (x y : Fin B) :
    ((mulDigit x y).val.1 : ℕ) + B * (mulDigit x y).val.2 = x * y := Nat.mod_add_div _ _

lemma addDigit_val (x y : Fin B) (c : Bool) :
    ((addDigit x y c).val.1 : ℕ) + B * (addDigit x y c).val.2.toNat = x + y + c.toNat := by
  have hx := x.2
  have hy := y.2
  have hc := c.toNat_le
  by_cases h : B ≤ x + y + c.toNat
  · simp only [addDigit, h, decide_true, Bool.toNat_true]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [addDigit, h, decide_false, Bool.toNat_false]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma subDigit_val (x y : Fin B) (c : Bool) :
    (x : ℕ) + B * (subDigit x y c).val.2.toNat = (subDigit x y c).val.1 + y + c.toNat := by
  have hx := x.2
  have hy := y.2
  have hc := c.toNat_le
  by_cases h : (x : ℕ) < y + c.toNat
  · simp only [subDigit, h, decide_true, Bool.toNat_true]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [subDigit, h, decide_false, Bool.toNat_false]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-! ### Numbers and their digits -/

/-- The number with the given digits, lowest digit first. -/
def num : List (Fin B) → ℕ
  | [] => 0
  | x :: l => x + B * num l

lemma num_append (l m : List (Fin B)) : num (l ++ m) = num l + B ^ l.length * num m := by
  induction l with
  | nil => simp [num]
  | cons x l ih => simp only [List.cons_append, num, ih, List.length_cons]; ring

lemma num_split (l : List (Fin B)) (h : ℕ) (hl : h ≤ l.length) :
    num l = num (l.take h) + B ^ h * num (l.drop h) := by
  conv_lhs => rw [← List.take_append_drop h l, num_append, List.length_take_of_le hl]

lemma num_lt (l : List (Fin B)) : num l < B ^ l.length := by
  induction l with
  | nil => simp [num]
  | cons x l ih =>
    have h1 : B * (num l + 1) ≤ B * B ^ l.length := Nat.mul_le_mul_left B ih
    have := x.2
    simp only [num, List.length_cons, pow_succ']
    linarith

lemma num_lt' {l : List (Fin B)} {n : ℕ} (h : l.length = n) : num l < B ^ n := h ▸ num_lt l

/-- A last carry is zero if the true value `v` has room in the `n` places. -/
lemma no_carry {r v n : ℕ} {c : Bool} (h : r + B ^ n * c.toNat = v) (hv : v < B ^ n) : r = v := by
  cases c
  · simpa using h
  · simp at h; omega

section
variable [B.AtLeastTwo]

lemma two_le : 2 ≤ B := Nat.AtLeastTwo.prop

/-- The `n` lowest digits of `a` in base `B`: all digits, with zeros in front, if `a < B^n`. -/
def digits (B : ℕ) [B.AtLeastTwo] : ℕ → ℕ → List (Fin B)
  | 0, _ => []
  | n + 1, a => ⟨a % B, Nat.mod_lt _ (by have := two_le (B := B); omega)⟩ :: digits B n (a / B)

lemma length_digits (n a : ℕ) : (digits B n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [digits, ih]

lemma num_digits {n a : ℕ} (h : a < B ^ n) : num (digits B n a) = a := by
  induction n generalizing a with
  | zero => simp at h; simp [digits, num, h]
  | succ n ih =>
    simp only [digits, num]
    rw [ih (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])), Nat.mod_add_div]

lemma eq_digits (l : List (Fin B)) : l = digits B l.length (num l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hB := two_le (B := B)
    simp only [List.length_cons, digits, num]
    congr 1
    · ext; simp [Nat.mod_eq_of_lt x.2]
    · rwa [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt x.2, zero_add]

lemma digits_take {m n : ℕ} (h : m ≤ n) (a : ℕ) : (digits B n a).take m = digits B m a := by
  induction m generalizing n a with
  | zero => simp [digits]
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp [digits, ih (by omega : m ≤ n)]

lemma num_zeros (m : ℕ) : num (List.replicate m (0 : Fin B)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, num, ih]

/-- A carry written as a digit; this is a copy and costs nothing. -/
def carryDigit (c : Bool) : Fin B := ⟨c.toNat, by have := two_le (B := B); have := c.toNat_le; omega⟩

end

/-! ### Addition, subtraction and comparison, digit by digit -/

/-- Add two numbers with equally many digits, beginning with the carry `c`. -/
def addNum : Bool → List (Fin B) → List (Fin B) → Counted (List (Fin B) × Bool)
  | c, x :: l, y :: m => do
    let s ← addDigit x y c
    let r ← addNum s.2 l m
    pure (s.1 :: r.1, r.2)
  | c, _, _ => pure ([], c)

/-- Subtract two numbers with equally many digits, beginning with the carry `c`. -/
def subNum : Bool → List (Fin B) → List (Fin B) → Counted (List (Fin B) × Bool)
  | c, x :: l, y :: m => do
    let s ← subDigit x y c
    let r ← subNum s.2 l m
    pure (s.1 :: r.1, r.2)
  | c, _, _ => pure ([], c)

/-- Compare two numbers with equally many digits, from the highest place down to the first
place where they differ. -/
def cmpNum : List (Fin B) → List (Fin B) → Counted Ordering
  | x :: l, y :: m => do
    let r ← cmpNum l m
    if r = .eq then cmpDigit x y else pure r
  | _, _ => pure .eq

lemma addNum_spec (c : Bool) (l m : List (Fin B)) (h : l.length = m.length) :
    num (addNum c l m).val.1 + B ^ l.length * (addNum c l m).val.2.toNat = num l + num m + c.toNat ∧
    (addNum c l m).val.1.length = l.length ∧
    (addNum c l m).mults = 0 ∧ (addNum c l m).adds = l.length := by
  induction l generalizing m c with
  | nil => cases m <;> simp_all [addNum, num]
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (addDigit x y c).val.2 m (by simpa using h)
      have h5 := addDigit_val x y c
      refine ⟨?_, by simp [addNum, h2], by simp [addNum, h3, show (addDigit x y c).mults = 0 from rfl],
        by simp [addNum, h4, show (addDigit x y c).adds = 1 from rfl, add_comm]⟩
      simp only [addNum, bind_val, pure_val, num, List.length_cons, pow_succ']
      linear_combination h5 + B * h1

lemma subNum_spec (c : Bool) (l m : List (Fin B)) (h : l.length = m.length) :
    num l + B ^ l.length * (subNum c l m).val.2.toNat = num (subNum c l m).val.1 + num m + c.toNat ∧
    (subNum c l m).val.1.length = l.length ∧
    (subNum c l m).mults = 0 ∧ (subNum c l m).adds = l.length := by
  induction l generalizing m c with
  | nil => cases m <;> simp_all [subNum, num]
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (subDigit x y c).val.2 m (by simpa using h)
      have h5 := subDigit_val x y c
      refine ⟨?_, by simp [subNum, h2], by simp [subNum, h3, show (subDigit x y c).mults = 0 from rfl],
        by simp [subNum, h4, show (subDigit x y c).adds = 1 from rfl, add_comm]⟩
      simp only [subNum, bind_val, pure_val, num, List.length_cons, pow_succ']
      linear_combination h5 + B * h1

lemma cmpNum_spec (l m : List (Fin B)) (h : l.length = m.length) :
    (cmpNum l m).val = compare (num l) (num m) ∧
    (cmpNum l m).mults = 0 ∧ (cmpNum l m).adds ≤ l.length := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [cmpNum, num]
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      obtain ⟨h1, h2, h3⟩ := ih m (by simpa using h)
      have hx := x.2
      have hy := y.2
      simp only [cmpNum, bind_val, bind_mults, bind_adds, num, List.length_cons]
      rw [h1, h2]
      rcases lt_trichotomy (num l) (num m) with e | e | e
      · have h6 : B * (num l + 1) ≤ B * num m := Nat.mul_le_mul_left B e
        rw [compare_lt_iff_lt.2 e]
        refine ⟨(compare_lt_iff_lt.2 (by linarith)).symm, by simp, by simp; omega⟩
      · rw [e, compare_eq_iff_eq.2 rfl]
        refine ⟨?_, by simp [cmpDigit], by simp [cmpDigit]; omega⟩
        simp only [ite_true, cmpDigit]
        rcases lt_trichotomy (x : ℕ) y with f | f | f
        · rw [compare_lt_iff_lt.2 f, compare_lt_iff_lt.2 (by omega)]
        · rw [f, compare_eq_iff_eq.2 rfl, compare_eq_iff_eq.2 rfl]
        · rw [compare_gt_iff_gt.2 f, compare_gt_iff_gt.2 (by omega)]
      · have h6 : B * (num m + 1) ≤ B * num l := Nat.mul_le_mul_left B e
        rw [compare_gt_iff_gt.2 e]
        refine ⟨(compare_gt_iff_gt.2 (by linarith)).symm, by simp, by simp; omega⟩

end Arche.Lessons.Next.N13Multiplication.Digits
