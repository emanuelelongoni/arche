import Arche.Lessons.First.W8Digits.Finite
import Arche.Lessons.ContinuedFractions.EverySequence
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
A continued fraction as a product of matrices, for the atoms `nt.digits.matrix.proof` and
`nt.digits.eg-euclid`.

The numerators and denominators `P s`, `Q s` are those of the certificates for irrational numbers:
`p_k = P s (k+1)` and `q_k = Q s (k+1)`, and index zero stores the terms at `-1`.
-/

namespace Arche.Lessons.First.W8Digits.Matrix

open Arche.Lessons.First.W8Digits.Finite
open Arche.Lessons.ContinuedFractions.EverySequence (P Q)
open _root_.Matrix

noncomputable section

/-- The matrix of one digit. -/
def A (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![d, 1; 1, 0]

/-- The product `A (s i) * A (s (i+1)) * ⋯` with `m` factors. -/
def prod (s : ℕ → ℤ) (i m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((List.range' i m).map fun k => A (s k)).prod

lemma prod_left (s : ℕ → ℤ) (i m : ℕ) : prod s i (m + 1) = A (s i) * prod s (i + 1) m := by
  simp [prod, List.range'_succ]

lemma prod_right (s : ℕ → ℤ) (i m : ℕ) : prod s i (m + 1) = prod s i m * A (s (i + m)) := by
  simp [prod, List.range'_concat]

/-- Step 1: multiplying by one more matrix on the right is the recursion. -/
theorem product (s : ℕ → ℤ) (n : ℕ) :
    prod s 0 (n + 1) = !![P s (n + 1), P s n; Q s (n + 1), Q s n] := by
  induction n with
  | zero => simp [prod, A, P, Q]
  | succ n ih =>
    rw [prod_right, ih, zero_add, A]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, P, Q, mul_comm]

/-- The pair `(u_i, u_{i+1})` of Step 2 when `m` digits `s i, …, s (i+m-1)` are left, that is, for
`n = i + m - 1`. It starts at the end with `(u_{n+1}, u_{n+2}) = (1, 0)`. -/
def u (s : ℕ → ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (1, 0)
  | m + 1, i => (s i * (u s m (i + 1)).1 + (u s m (i + 1)).2, (u s m (i + 1)).1)

/-- Step 2: `u_k` is positive if the digits from `k` on are. -/
lemma u_pos (s : ℕ → ℤ) (m : ℕ) : ∀ i, (∀ j, i ≤ j → j < i + m → 1 ≤ s j) →
    1 ≤ (u s m i).1 ∧ 0 ≤ (u s m i).2 := by
  induction m with
  | zero => intro i _; simp [u]
  | succ m ih =>
    intro i hs
    obtain ⟨p, z⟩ := ih (i + 1) fun j h1 h2 => hs j (by omega) (by omega)
    have := hs i le_rfl (by omega)
    simp only [u]
    exact ⟨by nlinarith, by omega⟩

/-- Step 2: the column `u_k, u_{k+1}` is the product of the matrices times the column `1, 0`. -/
lemma u_column (s : ℕ → ℤ) (m : ℕ) : ∀ i, ![(u s m i).1, (u s m i).2] = prod s i m *ᵥ ![1, 0] := by
  induction m with
  | zero => intro i; simp [u, prod]
  | succ m ih =>
    intro i
    rw [prod_left, ← mulVec_mulVec, ← ih (i + 1)]
    ext j
    fin_cases j <;> simp [u, A, mulVec, dotProduct, Fin.sum_univ_two]

/-- So `u_k` and `u_{k+1}` are the entries of the first column. -/
lemma u_entries (s : ℕ → ℤ) (i m : ℕ) : (u s m i).1 = prod s i m 0 0 ∧
    (u s m i).2 = prod s i m 1 0 := by
  have h := u_column s m i
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  simpa using And.intro h0 h1

/-- Step 2, induction from the last digit: `u_k / u_{k+1} = [a_k; a_{k+1}, …, a_n]`. -/
lemma u_value (s : ℕ → ℤ) (m : ℕ) : ∀ i, (∀ j, i < j → j ≤ i + m → 1 ≤ s j) →
    ((u s (m + 1) i).1 / (u s (m + 1) i).2 : ℝ) = seg s i m := by
  induction m with
  | zero => intro i _; simp [u, seg_zero]
  | succ m ih =>
    intro i hs
    have p := (u_pos s (m + 1) (i + 1) fun j h1 h2 => hs j (by omega) (by omega)).1
    have p' : (0 : ℝ) < (u s (m + 1) (i + 1)).1 := Int.cast_pos.mpr (by omega)
    rw [seg_succ, ← ih (i + 1) fun j h1 h2 => hs j (by omega) (by omega), one_div_div]
    change ((s i * (u s (m + 1) (i + 1)).1 + (u s (m + 1) (i + 1)).2 : ℤ) : ℝ) /
      (u s (m + 1) (i + 1)).1 = _
    push_cast
    field_simp

/-- Step 2, for every product: the quotient of the first column is the continued fraction. -/
lemma column_value {s : ℕ → ℤ} {i m : ℕ} (hs : ∀ j, i < j → j ≤ i + m → 1 ≤ s j) :
    (prod s i (m + 1) 0 0 / prod s i (m + 1) 1 0 : ℝ) = seg s i m := by
  rw [← u_value s m i hs, (u_entries s i (m + 1)).1, (u_entries s i (m + 1)).2]

/-- Step 2, which is part (b). -/
theorem fraction {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k + 1)) (n : ℕ) :
    seg s 0 n = P s (n + 1) / Q s (n + 1) ∧ 1 ≤ Q s (n + 1) := by
  have H : ∀ j, 0 < j → 1 ≤ s j := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; exact hs k
  constructor
  · rw [← column_value fun j hj _ => H j hj, product]; simp
  · have e := (u_entries s 0 (n + 1)).2
    rw [product] at e
    have p := (u_pos s n 1 fun j hj _ => H j hj).1
    change (u s n 1).1 = _ at e
    simpa [e] using p

/-- Step 3: the determinant is the product of the determinants `-1`. -/
theorem determinant (s : ℕ → ℤ) (n : ℕ) :
    P s (n + 1) * Q s n - P s n * Q s (n + 1) = (-1) ^ (n + 1) := by
  have D : ∀ m, (prod s 0 m).det = (-1) ^ m := by
    intro m
    induction m with
    | zero => simp [prod]
    | succ m ih => rw [prod_right, det_mul, ih, A, det_fin_two_of]; ring
  have := D (n + 1)
  rwa [product, det_fin_two_of] at this

/-- Step 3: a common divisor of `p_n` and `q_n` divides `±1`. -/
theorem coprime (s : ℕ → ℤ) (n : ℕ) : IsCoprime (P s (n + 1)) (Q s (n + 1)) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have h := determinant s n
  have d : (Int.gcd (P s (n + 1)) (Q s (n + 1)) : ℤ) ∣ (-1) ^ (n + 1) := by
    rw [← h]
    exact dvd_sub ((Int.gcd_dvd_left ..).mul_right _) ((Int.gcd_dvd_right ..).mul_left _)
  have : IsUnit (Int.gcd (P s (n + 1)) (Q s (n + 1)) : ℤ) :=
    isUnit_of_dvd_unit d (isUnit_one.neg.pow _)
  simpa using Int.isUnit_iff_natAbs_eq.mp this

/-- Step 4: the matrices are symmetric, so the transposed product is the product for the digits
`t j = s (i + m - 1 - j)`, read backwards. -/
lemma transpose_prod (s t : ℕ → ℤ) (m : ℕ) : ∀ i, (∀ j < m, t j = s (i + (m - 1 - j))) →
    (prod s i m)ᵀ = prod t 0 m := by
  induction m with
  | zero => intro i _; simp [prod]
  | succ m ih =>
    intro i ht
    have sym (d : ℤ) : (A d)ᵀ = A d := by ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [prod_left, transpose_mul, sym, prod_right, zero_add, ht m (by omega),
      ih (i + 1) fun j hj => by rw [ht j (by omega)]; congr 1; omega]
    simp

/-- Step 4, the first equation: transpose `A₀ ⋯ A_n`. -/
theorem backwards_p {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k + 1)) (h0 : 1 ≤ s 0) (n : ℕ) :
    (P s (n + 1) / P s n : ℝ) = seg (fun j => s (n - j)) 0 n := by
  have T := transpose_prod s (fun j => s (n - j)) (n + 1) 0 fun j _ => by
    simp
  rw [← column_value fun j _ _ => ?_, ← T, product]
  · simp
  · rcases h : n - j with _ | k
    · simpa [h] using h0
    · simpa [h] using hs k

/-- Step 4, the second equation: the first row of `A₁ ⋯ A_n` is the second row of `A₀ ⋯ A_n`;
transpose `A₁ ⋯ A_n`. -/
theorem backwards_q {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k + 1)) (n : ℕ) :
    (Q s (n + 2) / Q s (n + 1) : ℝ) = seg (fun j => s (n + 1 - j)) 0 n := by
  have T := transpose_prod s (fun j => s (n + 1 - j)) (n + 1) 1 fun j hj => by
    congr 1; omega
  have row (j : Fin 2) : prod s 1 (n + 1) 0 j = prod s 0 (n + 2) 1 j := by
    rw [prod_left s 0 (n + 1)]
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← column_value fun j _ _ => ?_, ← T, transpose_apply, transpose_apply, row, row, product]
  · simp
  · have : n + 1 - j = (n - j) + 1 := by omega
    simpa [this] using hs (n - j)

/-- nt.digits.matrix.proof. The four parts, with `p_n = P s (n+1)`, `q_n = Q s (n+1)`; the number
`n ≥ 1` of (d) is written `n + 1`. `seg s 0 n` is `[s 0; s 1, …, s n]`, and
`seg (fun j => s (n - j)) 0 n` is `[s n; s (n-1), …, s 0]`. -/
theorem matrix {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k + 1)) :
    (P s 0 = 1 ∧ Q s 0 = 0 ∧ P s 1 = s 0 ∧ Q s 1 = 1 ∧
      ∀ k, P s (k + 2) = s (k + 1) * P s (k + 1) + P s k ∧
        Q s (k + 2) = s (k + 1) * Q s (k + 1) + Q s k) ∧
    (∀ n, ((List.range (n + 1)).map fun k => !![s k, 1; 1, 0]).prod =
      !![P s (n + 1), P s n; Q s (n + 1), Q s n]) ∧
    (∀ n, value (s 0) ((List.range' 1 n).map s) = P s (n + 1) / Q s (n + 1) ∧ 1 ≤ Q s (n + 1)) ∧
    (∀ n, P s (n + 1) * Q s n - P s n * Q s (n + 1) = (-1) ^ (n + 1) ∧
      IsCoprime (P s (n + 1)) (Q s (n + 1))) ∧
    (∀ n, (Q s (n + 2) / Q s (n + 1) : ℝ) =
      value (s (n + 1)) ((List.range' 1 n).map fun j => s (n + 1 - j))) ∧
    (1 ≤ s 0 → ∀ n, (P s (n + 2) / P s (n + 1) : ℝ) =
      value (s (n + 1)) ((List.range' 1 (n + 1)).map fun j => s (n + 1 - j))) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, fun n => ?_, fraction hs,
    fun n => ⟨determinant s n, coprime s n⟩, backwards_q hs, fun h0 n => backwards_p hs h0 (n + 1)⟩
  rw [List.range_eq_range']
  exact product s n

/-! ### The example 1071 and 462 -/

open Arche.Lessons.First.W8Division.Euclid (exQ example_run example_first_zero)

/-- The digits `2, 3, 7`, followed by ones, which are not used. -/
def exS : ℕ → ℤ
  | 0 => 2 | 1 => 3 | 2 => 7 | _ => 1

lemma exS_pos : ∀ k, 1 ≤ exS (k + 1)
  | 0 => by simp [exS]
  | 1 => by simp [exS]
  | k + 2 => by simp [exS]

/-- nt.digits.eg-euclid. The digits by Euclid's algorithm, the recursion, the lowest terms, the
linear equation from the determinant, and the digits read backwards. -/
theorem eg_euclid :
    ((1071 : ℤ) = 2 * 462 + 147 ∧ (462 : ℤ) = 3 * 147 + 21 ∧ (147 : ℤ) = 7 * 21) ∧
    ((1071 / 462 : ℝ) = value 2 [3, 7] ∧ (1071 / 462 : ℝ) = value 2 [3, 6, 1]) ∧
    ((P exS 1, Q exS 1) = (2, 1) ∧ (P exS 2, Q exS 2) = (7, 3) ∧ (P exS 3, Q exS 3) = (51, 22) ∧
      (7 : ℤ) * 7 + 2 = 51 ∧ (7 : ℤ) * 3 + 1 = 22) ∧
    ((1071 / 462 : ℝ) = 51 / 22 ∧ IsCoprime (51 : ℤ) 22 ∧ Int.gcd 1071 462 = 21 ∧
      (1071 : ℤ) = 21 * 51 ∧ (462 : ℤ) = 21 * 22) ∧
    ((51 : ℤ) * 3 - 7 * 22 = -1 ∧ (462 : ℤ) * 7 - 1071 * 3 = 21) ∧
    (value 7 [3, 2] = 7 + 1 / (3 + 1 / 2) ∧ value 7 [3, 2] = 51 / 7) := by
  have E := euclid.1 1071 462 _ _ 3 (by norm_num) example_run example_first_zero (by norm_num)
  have V : (1071 / 462 : ℝ) = value 2 [3, 7] := by
    have := E.1.1; push_cast at this; exact this
  have W : (1071 / 462 : ℝ) = value 2 [3, 6, 1] := by
    rw [V]; exact (other_value 2 [3, 7]).symm
  have M := matrix exS_pos
  have p1 : P exS 2 = 7 := by norm_num [P, exS]
  have p2 : P exS 3 = 51 := by norm_num [P, exS]
  have q1 : Q exS 2 = 3 := by norm_num [Q, exS]
  have q2 : Q exS 3 = 22 := by norm_num [Q, exS]
  have F := (M.2.2.1 2).1
  have D := M.2.2.2.1 2
  have B := M.2.2.2.2.2 (by simp [exS]) 1
  simp only [Nat.reduceAdd] at F D B
  rw [p2, q2] at F D
  rw [p1, q1] at D
  rw [p2, p1] at B
  have F' : value 2 [3, 7] = 51 / 22 := by push_cast at F; exact F
  have D1 : (51 : ℤ) * 3 - 7 * 22 = -1 := by have := D.1; norm_num at this ⊢
  refine ⟨by norm_num, ⟨V, W⟩, ⟨rfl, by rw [p1, q1], by rw [p2, q2], by norm_num, by norm_num⟩,
    ⟨V.trans F', D.2, by norm_num, by norm_num, by norm_num⟩,
    ⟨D1, by linear_combination (-21) * D1⟩, by norm_num [value, cf], ?_⟩
  exact (show value 7 [3, 2] = _ from B.symm).trans (by norm_num)

end
end Arche.Lessons.First.W8Digits.Matrix
