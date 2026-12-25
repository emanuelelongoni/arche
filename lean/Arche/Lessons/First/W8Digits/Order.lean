import Arche.Lessons.ContinuedFractions.EverySequence
import Arche.Lessons.ContinuedFractions.Pairs

/-!
Comparing irrational numbers by their partial quotients, for the atoms `nt.digits.order.proof` and
`nt.digits.false-order.witness`.

`t x k` is the number `α_k` in the definition of the continued fraction of `x`, and `a x k` is its
integer part, the partial quotient, as in the certificates of the infinite continued fractions.
-/

namespace Arche.Lessons.First.W8Digits.Order

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions (EverySequence.unique EverySequence.t_shift Pairs.t_step)

noncomputable section

section
variable {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
include hx hy

/-- Step 1: there is a smallest `k` at which the partial quotients differ. -/
theorem first_difference (hne : x ≠ y) : ∃ k, a x k ≠ a y k ∧ ∀ j < k, a x j = a y j := by
  classical
  have ex : ∃ k, a x k ≠ a y k := by
    by_contra h
    push Not at h
    exact hne (EverySequence.unique hx hy h)
  exact ⟨Nat.find ex, Nat.find_spec ex, fun j hj => not_not.mp (Nat.find_min ex hj)⟩

/-- Step 2: one step reverses the order. -/
theorem reverses {j : ℕ} (h : a x j = a y j) : t x j < t y j ↔ t y (j + 1) < t x (j + 1) := by
  rw [Pairs.t_step x j, Pairs.t_step y j, h, add_lt_add_iff_left]
  exact one_div_lt_one_div (one_pos.trans (large hx j)) (one_pos.trans (large hy j))

/-- Step 3, for the numbers `α_k`, `β_k` after `k` equal digits. -/
theorem steps (k : ℕ) (h : ∀ j < k, a x j = a y j) :
    (Even k → (x < y ↔ t x k < t y k)) ∧ (Odd k → (x < y ↔ t y k < t x k)) := by
  induction k with
  | zero => exact ⟨fun _ => Iff.rfl, fun h => absurd h (by decide)⟩
  | succ k ih =>
    obtain ⟨e, o⟩ := ih fun j hj => h j (by omega)
    have hk := h k (by omega)
    constructor
    · intro hk1
      have : Odd k := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hk1
      exact (o this).trans (reverses hy hx hk.symm)
    · intro hk1
      have : Even k := by rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at hk1
      exact (e this).trans (reverses hx hy hk)

end

/-- Step 3: if the integer parts are different, the larger number has the larger one. -/
lemma floor_lt {u v : ℝ} (h : ⌊u⌋ ≠ ⌊v⌋) : u < v ↔ ⌊u⌋ < ⌊v⌋ :=
  ⟨fun l => lt_of_le_of_ne (Int.floor_le_floor l.le) h, fun l => by
    by_contra hc
    exact absurd (Int.floor_le_floor (not_lt.mp hc)) (not_le.mpr l)⟩

/-- nt.digits.order.proof. There is a smallest `k` with `a_k ≠ b_k`, and for this `k` the parts (a)
and (b) hold. -/
theorem order {x y : ℝ} (hx : Irrational x) (hy : Irrational y) (hne : x ≠ y) :
    ∃ k, (a x k ≠ a y k ∧ ∀ j < k, a x j = a y j) ∧
      (Even k → (x < y ↔ a x k < a y k)) ∧ (Odd k → (x < y ↔ a y k < a x k)) := by
  obtain ⟨k, hk, h⟩ := first_difference hx hy hne
  obtain ⟨e, o⟩ := steps hx hy k h
  exact ⟨k, ⟨hk, h⟩, fun hk2 => (e hk2).trans (floor_lt hk),
    fun hk2 => (o hk2).trans (floor_lt hk.symm)⟩

/-! ### Larger digits need not make a larger number -/

/-- The golden number. -/
def golden : ℝ := (1 + √5) / 2

lemma golden_facts : golden ^ 2 = golden + 1 ∧ golden = 1 + 1 / golden ∧ 1 < golden ∧
    golden < 2 ∧ 1.5 < golden := by
  have S := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have L : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have U : √5 < 3 := by nlinarith
  have E : golden ^ 2 = golden + 1 := by unfold golden; nlinarith
  have P : 1.5 < golden := by unfold golden; norm_num; linarith
  have P0 : 0 < golden := by linarith
  refine ⟨E, ?_, by linarith, by unfold golden; linarith, P⟩
  field_simp
  linarith

/-- All partial quotients of the golden number are `1`, since `β = 1 + 1/β` and `1 < β < 2`. -/
lemma golden_digits (k : ℕ) : a golden k = 1 := by
  obtain ⟨-, E, l, u, -⟩ := golden_facts
  have fl : ⌊golden⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have T : t golden k = golden := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [t, ih, fl, Int.cast_one, show golden - 1 = 1 / golden by linarith, one_div_one_div]
  rw [a, T, fl]

lemma golden_irrational : Irrational golden := by
  have h : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  have := (h.ratCast_add 1).div_ratCast (show (2 : ℚ) ≠ 0 by norm_num)
  simpa [golden] using this

/-- The number `[2; 1, 2, 1, …]`. -/
def big : ℝ := 1 + √3

lemma big_facts : big ^ 2 - 2 * big - 2 = 0 ∧ 2 < big ∧ big < 3 ∧
    big = 2 + 1 / (1 + 1 / big) ∧ 1 + 1 / big = big / 2 := by
  have S := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have L : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have U : √3 < 2 := by nlinarith
  have E : big ^ 2 - 2 * big - 2 = 0 := by unfold big; nlinarith
  have P : 2 < big := by unfold big; linarith
  have P0 : 0 < big := by linarith
  have H : 1 + 1 / big = big / 2 := by field_simp; linarith
  refine ⟨E, P, by unfold big; linarith, ?_, H⟩
  rw [H]
  field_simp
  linarith

lemma big_step : ⌊big⌋ = 2 ∧ ⌊big / 2⌋ = 1 ∧ 1 / (big - 2) = big / 2 ∧ 1 / (big / 2 - 1) = big := by
  obtain ⟨E, l, u, h, h'⟩ := big_facts
  refine ⟨Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩,
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_, ?_⟩
  · rw [show big - 2 = 1 / (1 + 1 / big) by linarith, one_div_one_div, h']
  · rw [show big / 2 - 1 = 1 / big by linarith, one_div_one_div]

/-- The numbers `α_k` of `1 + √3` repeat with period two. -/
lemma big_digits (n : ℕ) : (t big (2 * n) = big ∧ a big (2 * n) = 2) ∧
    (t big (2 * n + 1) = big / 2 ∧ a big (2 * n + 1) = 1) := by
  obtain ⟨f, f', s, s'⟩ := big_step
  have next {k : ℕ} (h : t big k = big) : t big (k + 1) = big / 2 := by
    rw [t, h, f]; push_cast; exact s
  have T : t big (2 * n) = big := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, t, next ih, f']; push_cast; exact s'
  exact ⟨⟨T, by rw [a, T, f]⟩, next T, by rw [a, next T, f']⟩

/-- Half of it has the same digits from the second on. -/
lemma half_digits (n : ℕ) : a (big / 2) (2 * n) = 1 ∧ a (big / 2) (2 * n + 1) = 2 := by
  have T (k : ℕ) : a (big / 2) k = a big (k + 1) := by
    unfold a
    rw [EverySequence.t_shift big k, (big_digits 0).2.1]
  exact ⟨(T _).trans (big_digits n).2.2, (T _).trans (big_digits (n + 1)).1.2⟩

lemma big_irrational : Irrational big ∧ Irrational (big / 2) := by
  have h : Irrational √3 := by simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 3 by norm_num)
  have h1 : Irrational big := by simpa [big] using h.ratCast_add 1
  exact ⟨h1, by simpa using h1.div_ratCast (show (2 : ℚ) ≠ 0 by norm_num)⟩

/-- The digits at even places work upwards and those at odd places downwards. -/
lemma compare {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    (e : ∀ n, a x (2 * n) ≤ a y (2 * n)) (o : ∀ n, a y (2 * n + 1) ≤ a x (2 * n + 1)) : x ≤ y := by
  by_cases hne : x = y
  · exact hne.le
  obtain ⟨k, ⟨hk, -⟩, he, ho⟩ := order hx hy hne
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact ((he (even_two_mul n)).mpr (lt_of_le_of_ne (e n) hk)).le
  · exact ((ho (odd_two_mul_add_one n)).mpr (lt_of_le_of_ne (o n) hk.symm)).le

/-- nt.digits.false-order.witness. The claim is false, by `√2` and the golden number. What is true:
digits that are larger at even places and smaller at odd ones make the number larger, and among the
irrational numbers with the partial quotients `1` and `2` only, `1 + √3` is the largest and
`(1 + √3)/2` the smallest. -/
theorem false_order :
    (¬ ∀ x y : ℝ, Irrational x → Irrational y → (∀ k, a y k ≤ a x k) → y ≤ x) ∧
    (Irrational √2 ∧ a √2 0 = 1 ∧ ∀ k, a √2 (k + 1) = 2) ∧
    (Irrational golden ∧ golden ^ 2 = golden + 1 ∧ golden = 1 + 1 / golden ∧ 1 < golden ∧
      golden < 2 ∧ ∀ k, a golden k = 1) ∧
    ((∀ k, a golden k ≤ a √2 k) ∧ 2 < √5 ∧ √2 < 1.5 ∧ 1.5 < golden) ∧
    (∀ x y : ℝ, Irrational x → Irrational y → (∀ n, a x (2 * n) ≤ a y (2 * n)) →
      (∀ n, a y (2 * n + 1) ≤ a x (2 * n + 1)) → x ≤ y) ∧
    (IsGreatest {x : ℝ | Irrational x ∧ ∀ k, a x k = 1 ∨ a x k = 2} (1 + √3) ∧
      ∀ n, a (1 + √3) (2 * n) = 2 ∧ a (1 + √3) (2 * n + 1) = 1) ∧
    (IsLeast {x : ℝ | Irrational x ∧ ∀ k, a x k = 1 ∨ a x k = 2} ((1 + √3) / 2) ∧
      ∀ n, a ((1 + √3) / 2) (2 * n) = 1 ∧ a ((1 + √3) / 2) (2 * n + 1) = 2) ∧
    ((1 + √3) = 2 + 1 / (1 + 1 / (1 + √3)) ∧ (1 + √3) ^ 2 - 2 * (1 + √3) - 2 = 0 ∧
      1 + 1 / (1 + √3) = (1 + √3) / 2) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := golden_facts
  obtain ⟨b1, -, -, b4, b5⟩ := big_facts
  obtain ⟨i1, i2⟩ := big_irrational
  have r2 : √2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have le (k : ℕ) : a golden k ≤ a √2 k := by
    rw [golden_digits]
    rcases k with _ | k
    · exact digits.1.ge
    · rw [(digits.2 k).2]; norm_num
  refine ⟨fun H => ?_, ⟨irrational_sqrt_two, digits.1, fun k => (digits.2 k).2⟩,
    ⟨golden_irrational, g1, g2, g3, g4, golden_digits⟩,
    ⟨le, Real.lt_sqrt_of_sq_lt (by norm_num), r2, g5⟩, fun x y hx hy => compare hx hy,
    ⟨⟨⟨i1, fun k => ?_⟩, fun x hx => ?_⟩, fun n => ⟨(big_digits n).1.2, (big_digits n).2.2⟩⟩,
    ⟨⟨⟨i2, fun k => ?_⟩, fun x hx => ?_⟩, half_digits⟩, b4, b1, b5⟩
  · exact absurd (H _ _ irrational_sqrt_two golden_irrational le) (not_le.mpr (r2.trans g5))
  · obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact Or.inr (big_digits n).1.2
    · exact Or.inl (big_digits n).2.2
  · refine compare hx.1 i1 (fun n => ?_) fun n => ?_
    · rw [show a (1 + √3) (2 * n) = 2 from (big_digits n).1.2]; rcases hx.2 (2 * n) with h | h <;> omega
    · rw [show a (1 + √3) (2 * n + 1) = 1 from (big_digits n).2.2]; rcases hx.2 (2 * n + 1) with h | h <;> omega
  · obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact Or.inl (half_digits n).1
    · exact Or.inr (half_digits n).2
  · refine compare i2 hx.1 (fun n => ?_) fun n => ?_
    · rw [show a ((1 + √3) / 2) (2 * n) = 1 from (half_digits n).1]; rcases hx.2 (2 * n) with h | h <;> omega
    · rw [show a ((1 + √3) / 2) (2 * n + 1) = 2 from (half_digits n).2]; rcases hx.2 (2 * n + 1) with h | h <;> omega

end
end Arche.Lessons.First.W8Digits.Order
