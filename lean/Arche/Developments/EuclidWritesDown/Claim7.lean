import Arche.Lessons.First.W8Digits.Matrix

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.digits.euclid.what-euclid-writes-down`.

`value a₀ [a₁, …, aₙ]` is the finite continued fraction `[a₀; a₁, …, aₙ]`. In the proof the numbers
of the box are `p_k = P a (k + 1)` and `q_k = Q a (k + 1)`.
-/

open Arche.Lessons.ContinuedFractions.EverySequence (P Q)
open Arche.Lessons.First.W8Digits.Finite (value cf)
open Arche.Lessons.First.W8Digits.Matrix (prod product transpose_prod column_value determinant
  coprime prod_right A u_pos u_entries)

/-- If the digits are positive, so are the numerators. -/
lemma P_pos {a : ℕ → ℤ} : ∀ m : ℕ, (∀ k < m, 1 ≤ a k) → 1 ≤ P a m
  | 0, _ => by simp [P]
  | 1, h => h 0 (by omega)
  | m + 2, h => by
    have h1 := P_pos (m + 1) fun k hk => h k (by omega)
    have h2 := P_pos m fun k hk => h k (by omega)
    have h3 := h (m + 1) (by omega)
    rw [P]
    nlinarith

/-- A product of matrices is cut into two. -/
lemma prod_add (s : ℕ → ℤ) (m k : ℕ) : prod s 0 (m + k) = prod s 0 m * prod s m k := by
  induction k with
  | zero => simp [prod]
  | succ k ih => rw [← Nat.add_assoc, prod_right, ih, prod_right, Matrix.mul_assoc, zero_add]

/-- The product of the matrices of `s m, s (m + 1), …` as a product that begins at `0`. -/
lemma prod_shift (s : ℕ → ℤ) (m k : ℕ) : prod (fun j => s (m + j)) 0 k = prod s m k := by
  induction k with
  | zero => simp [prod]
  | succ k ih => rw [prod_right, ih, prod_right, zero_add]

/-- The claim `m7`. -/
theorem certificate :
    (∀ (n : ℕ) (a : ℕ → ℤ), (∀ k ≤ n, 1 ≤ a k) → (∀ k ≤ n, a k = a (n - k)) → Even (n + 1) →
      -- p/q = [a 0; a 1, …, a n] in lowest terms with q > 0
      ∀ p q : ℤ, 0 < q → IsCoprime p q → (p / q : ℝ) = value (a 0) ((List.range' 1 n).map a) →
        p ∣ q ^ 2 + 1 ∧ ∃ r s : ℤ, 1 ≤ r ∧ 1 ≤ s ∧ p = r ^ 2 + s ^ 2) ∧
    -- the example
    (value 2 [1, 1, 2] = 13 / 5 ∧ (13 : ℤ) ∣ 5 ^ 2 + 1 ∧ (13 : ℤ) = 3 ^ 2 + 2 ^ 2) := by
  refine ⟨fun n a pos sym ev p q hq hpq hv => ?_, by norm_num [value, cf], by norm_num,
    by norm_num⟩
  have T := transpose_prod a a (n + 1) 0 fun j hj => by
    rw [sym j (by omega)]
    congr 1
    omega
  -- the fraction is `P / Q`
  have V : (P a (n + 1) / Q a (n + 1) : ℝ) = value (a 0) ((List.range' 1 n).map a) := by
    have := column_value (s := a) (i := 0) (m := n) fun j _ hj => pos j (by omega)
    rw [product] at this
    exact this
  -- the product is symmetric
  have S : Q a (n + 1) = P a n := by
    rw [product] at T
    exact congrFun (congrFun T 0) 1
  have Pn : 1 ≤ P a n := P_pos n fun k hk => pos k (by omega)
  have Qn : 0 < Q a (n + 1) := by omega
  -- two fractions in lowest terms with the same value
  have E : p * Q a (n + 1) = P a (n + 1) * q := by
    have := hv.trans V.symm
    rw [div_eq_div_iff (by exact_mod_cast hq.ne') (by exact_mod_cast Qn.ne')] at this
    exact_mod_cast this
  have eq : q = Q a (n + 1) := by
    refine Int.dvd_antisymm hq.le Qn.le ?_ ?_
    · exact hpq.symm.dvd_of_dvd_mul_left ⟨P a (n + 1), by rw [E]; ring⟩
    · exact (coprime a n).symm.dvd_of_dvd_mul_left ⟨p, by rw [← E]; ring⟩
  have ep : p = P a (n + 1) := by
    rw [← eq] at E
    exact mul_right_cancel₀ hq.ne' E
  constructor
  · have D := determinant a n
    rw [ev.neg_one_pow, ← S, ← ep, ← eq] at D
    exact ⟨Q a n, by linear_combination -D⟩
  · obtain ⟨h, hh⟩ := ev
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
    -- the product is a matrix times its mirror image
    have M := prod_add a (m + 1) (m + 1)
    have R := transpose_prod a (fun j => a (m + 1 + j)) (m + 1) 0 fun j hj => by
      rw [sym _ (by omega)]
      congr 1
      omega
    rw [prod_shift] at R
    rw [← hh, ← R, product, product] at M
    have M0 := congrFun (congrFun M 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at M0
    exact ⟨P a (m + 1), P a m, P_pos _ fun k hk => pos k (by omega),
      P_pos _ fun k hk => pos k (by omega), by rw [ep, M0]; ring⟩

end Arche.Developments.EuclidWritesDown.Claim7
