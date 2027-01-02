import Arche.Lessons.Next.N12Entropy.Rows

/-!
# The same mistake in both directions

The fair and the loaded coin are those of `Arche.Lessons.Next.N12Entropy.Rows`; heads is `true`. The
relative entropy `D` is in natural logarithms, and `D₂` is in bits.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.Symmetric
open FiniteChance.Space FiniteChance.SourceCoding Finset Excess Rows
open Arche.Lessons.Entropy.Product (prod)
open CodesAndInformation.Divergence (D)
open scoped Classical

/-- A comparison of powers bounds a logarithm. -/
lemma bracket (a b : ℕ) {x : ℝ} (_ : 0 < x) (h : (2 : ℝ) ^ a < x ^ b) :
    a * Real.log 2 < b * Real.log x := by
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_lt_log (by positivity) h

lemma bracket' (a b : ℕ) {x : ℝ} (hx : 0 < x) (h : x ^ b < (2 : ℝ) ^ a) :
    b * Real.log x < a * Real.log 2 := by
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_lt_log (by positivity) h

lemma D_fair_loaded : D univ fair.w loaded.w = Real.log (5 / 3) := by
  have : 2 * D univ fair.w loaded.w = 2 * Real.log (5 / 3) := by
    simp only [D, Fintype.sum_bool, fair, loaded, coin, ite_true, Bool.false_eq_true, ite_false]
    norm_num
    rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num),
      show (5 / 9 * 5 : ℝ) = (5 / 3) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

lemma D_loaded_fair : D univ loaded.w fair.w = 9 / 5 * Real.log 3 - Real.log 5 := by
  simp only [D, Fintype.sum_bool, fair, loaded, coin, ite_true, Bool.false_eq_true, ite_false]
  have a : Real.log (9 / 10 / (1 / 2)) = 2 * Real.log 3 - Real.log 5 := by
    rw [show (9 / 10 / (1 / 2) : ℝ) = 3 ^ 2 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have b : Real.log ((1 - 9 / 10) / (1 - 1 / 2)) = -Real.log 5 := by
    rw [← Real.log_inv]; norm_num
  rw [a, b]
  ring

/-- Certifies `prob.codes.false-symmetric.witness`: the two relative entropies, their decimal values
in natural logarithms and in bits, and the refutation. The last part is the remark on the cost: a
code made for `n` tosses of the loaded coin costs, for the fair coin, between `n d` and `n d + 1`
bits more than the entropy, where `d` is the first number in bits. -/
theorem false_symmetric :
    D univ fair.w loaded.w = 1 / 2 * Real.log (5 / 9) + 1 / 2 * Real.log 5 ∧
    D univ fair.w loaded.w = Real.log (5 / 3) ∧
    D univ loaded.w fair.w = 9 / 10 * Real.log (9 / 5) + 1 / 10 * Real.log (1 / 5) ∧
    D univ loaded.w fair.w = 9 / 5 * Real.log 3 - Real.log 5 ∧
    |D univ fair.w loaded.w - 0.511| < 0.0005 ∧ |D univ loaded.w fair.w - 0.368| < 0.0005 ∧
    |D₂ fair.w loaded.w - 0.737| < 0.0005 ∧ |D₂ loaded.w fair.w - 0.531| < 0.0005 ∧
    (¬ ∀ (S : Type) [Fintype S] (p q : Law S), (∀ x, 0 < p.w x) → (∀ x, 0 < q.w x) →
      D univ p.w q.w = D univ q.w p.w) ∧
    ∀ (n : ℕ) (l : (Fin n → Bool) → ℤ), Rounded (prod loaded n).w l →
      ∃ k : (Fin n → Bool) → ℕ, (∀ x, (k x : ℤ) = l x) ∧ (∃ w, code univ k w) ∧
        n * D₂ fair.w loaded.w ≤ average (prod fair n) k - n * entropy fair ∧
        average (prod fair n) k - n * entropy fair < n * D₂ fair.w loaded.w + 1 := by
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have l3 := bracket 84 53 (x := 3) (by norm_num) (by norm_num)
  have u3 := bracket' 149 94 (x := 3) (by norm_num) (by norm_num)
  have l5 := bracket 202 87 (x := 5) (by norm_num) (by norm_num)
  have u5 := bracket' 137 59 (x := 5) (by norm_num) (by norm_num)
  have e53 : Real.log (5 / 3) = Real.log 5 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have a := D_fair_loaded
  have b := D_loaded_fair
  have l0 : 0 < Real.log 2 := by linarith
  norm_num at l3 u3 l5 u5
  have A : |D univ fair.w loaded.w - 0.511| < 0.0005 := by
    rw [a, e53, abs_lt]; constructor <;> linarith
  have B : |D univ loaded.w fair.w - 0.368| < 0.0005 := by
    rw [b, abs_lt]; constructor <;> linarith
  refine ⟨?_, a, ?_, b, A, B, ?_, ?_, fun h => ?_, fun n l hl => ?_⟩
  · simp only [D, Fintype.sum_bool, fair, loaded, coin, ite_true, Bool.false_eq_true, ite_false]
    norm_num
  · simp only [D, Fintype.sum_bool, fair, loaded, coin, ite_true, Bool.false_eq_true, ite_false]
    norm_num
  · rw [D₂_eq, a, e53, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ l0,
      div_lt_iff₀ l0]
    constructor <;> linarith
  · rw [D₂_eq, b, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ l0, div_lt_iff₀ l0]
    constructor <;> linarith
  · rw [abs_lt] at A B
    have := h Bool fair loaded fair_pos loaded_pos
    linarith [A.1, B.2]
  · obtain ⟨k, e, c, h, h'⟩ := (excess (prod fair n) (row_pos _ fair_pos n)).2.2 (prod loaded n)
      (row_pos _ loaded_pos n) l hl
    rw [entropy_row _ fair_pos, D₂_row _ _ fair_pos loaded_pos] at h h'
    exact ⟨k, e, c, by linarith, by linarith⟩

end Arche.Lessons.Next.N12Entropy.Symmetric
