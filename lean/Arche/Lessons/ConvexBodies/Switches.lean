import Arche.Lessons.ConvexBodies.Khinchin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Arche.Lessons.ConvexBodies.Switches
open Finset Khinchin Matrix

variable {n : ℕ}

/-- A state of the board: `1` for on, `-1` for off. -/
def IsState (a : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, a i j = 1 ∨ a i j = -1

/-- The surplus after the row switches `x` and the column switches `y`. -/
def surplus (a : Matrix (Fin n) (Fin n) ℝ) (x y : Signs n) : ℝ :=
  ∑ i, ∑ j, a i j * sgn (x i) * sgn (y j)

/-- The rows are perpendicular to each other. -/
def Perpendicular (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i k, i ≠ k → ∑ j, a i j * a k j = 0

lemma sgn_cases (e : ℤˣ) : sgn e = 1 ∨ sgn e = -1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [sgn]

/-- The surplus is the number of lamps that are on minus the number of those that are off. -/
lemma surplus_count {a : Matrix (Fin n) (Fin n) ℝ} (ha : IsState a) (x y : Signs n) :
    surplus a x y = (#{p : Fin n × Fin n | a p.1 p.2 * sgn (x p.1) * sgn (y p.2) = 1} : ℝ) -
      #{p : Fin n × Fin n | a p.1 p.2 * sgn (x p.1) * sgn (y p.2) = -1} := by
  rw [surplus, ← Fintype.sum_prod_type', card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rcases ha p.1 p.2 with h | h <;> rcases sgn_cases (x p.1) with h' | h' <;>
    rcases sgn_cases (y p.2) with h'' | h'' <;> rw [h, h', h''] <;> norm_num

lemma state_sq {a : Matrix (Fin n) (Fin n) ℝ} (ha : IsState a) (i j) : a i j * a i j = 1 := by
  rcases ha i j with h | h <;> rw [h] <;> norm_num

/-- Some choice of signs is at least as good as the mean. -/
lemma exists_mean_le (f : Signs n → ℝ) : ∃ y, mean f ≤ f y := by
  by_contra! h
  have s : ∑ y, f y < ∑ _y : Signs n, mean f :=
    sum_lt_sum_of_nonempty univ_nonempty fun y _ => h y
  rw [sum_const, card_signs, nsmul_eq_mul, mean] at s
  push_cast at s
  rw [mul_div_cancel₀ _ (by positivity)] at s
  exact s.false

lemma power (n : ℕ) : (n:ℝ) ^ ((3:ℝ)/2) = n * √n := by
  rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with z | p
  · rw [← z]; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' p.le (by norm_num)]; norm_num

/-- Step 1. Random switches for the columns, then the rows by hand. -/
lemma reach {a : Matrix (Fin n) (Fin n) ℝ} (ha : IsState a) :
    ∃ x y, (n:ℝ) ^ ((3:ℝ)/2) / √3 ≤ surplus a x y := by
  have row (i : Fin n) : 1 / √3 * √n ≤ mean (fun y => |S (a i) y|) := by
    have h := (khinchin i.pos (a i)).2.1
    have l : len (a i) = √n := by
      rw [len]; congr 1
      simp [sq, state_sq ha]
    rwa [l] at h
  have total : (n:ℝ) ^ ((3:ℝ)/2) / √3 ≤ mean (fun y => ∑ i, |S (a i) y|) := by
    rw [mean_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => row i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, power]
    ring
  obtain ⟨y, hy⟩ := exists_mean_le (fun y => ∑ i, |S (a i) y|)
  refine ⟨fun i => if 0 ≤ S (a i) y then 1 else -1, y, total.trans (hy.trans_eq ?_)⟩
  apply sum_congr rfl
  intro i _
  have e (t : ℝ) : ∑ j, a i j * t * sgn (y j) = t * S (a i) y := by
    rw [S, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  dsimp only
  split_ifs with h
  · simp [sgn, abs_of_nonneg h]
  · simp [sgn, abs_of_neg (not_le.mp h)]

/-- Step 2. Perpendicular rows bound the surplus. -/
lemma bound {a : Matrix (Fin n) (Fin n) ℝ} (ha : IsState a) (hp : Perpendicular a)
    (x y : Signs n) : surplus a x y ≤ (n:ℝ) ^ ((3:ℝ)/2) := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp [surplus]
  have n0 : (0:ℝ) < n := by exact_mod_cast pos
  let v : Fin n → ℝ := fun j => sgn (y j)
  let w : Fin n → ℝ := fun i => sgn (x i)
  have gram : a * aᵀ = (n:ℝ) • 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; simp [transpose_apply, state_sq ha]
    · simpa using hp i k h
  -- `a / √n` is an orthogonal matrix
  have orth : ((√n)⁻¹ • a)ᵀ * ((√n)⁻¹ • a) = 1 := by
    apply mul_eq_one_comm.mp
    rw [transpose_smul, smul_mul_smul_comm, gram, smul_smul, ← mul_inv,
      Real.mul_self_sqrt n0.le, inv_mul_cancel₀ n0.ne', one_smul]
  have gram' : aᵀ * a = (n:ℝ) • 1 := by
    rw [transpose_smul, smul_mul_smul_comm, ← mul_inv, Real.mul_self_sqrt n0.le] at orth
    rw [← orth, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have unit (z : Signs n) : ∑ j, sgn (z j) ^ 2 = (n:ℝ) := by simp [sgn_sq]
  have length : ∑ i, (a *ᵥ v) i ^ 2 = (n:ℝ) ^ 2 := by
    calc ∑ i, (a *ᵥ v) i ^ 2 = (a *ᵥ v) ⬝ᵥ (a *ᵥ v) := by simp [dotProduct, sq]
      _ = v ⬝ᵥ ((aᵀ * a) *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
      _ = n * ∑ j, sgn (y j) ^ 2 := by
        rw [gram', smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        simp [dotProduct, sq, v]
      _ = (n:ℝ) ^ 2 := by rw [unit]; ring
  have s : surplus a x y = ∑ i, w i * (a *ᵥ v) i := by
    apply sum_congr rfl
    intro i _
    rw [mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun j _ => by simp only [w, v]; ring
  have cs := sum_mul_sq_le_sq_mul_sq univ w (a *ᵥ v)
  rw [← s, length, unit x] at cs
  rw [power]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt n0.le]
  linarith

/-- The matrix of order four. -/
def four : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- Switch the last one only. -/
def last : Signs 4 := ![1, 1, 1, -1]

/-- Step 3. The matrix of order four. -/
lemma four_works : IsState four ∧ Perpendicular four ∧ surplus four last last = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [four]
  · intro i k h
    fin_cases i <;> fin_cases k <;> first | exact absurd rfl h | norm_num [four, Fin.sum_univ_four]
  · norm_num [surplus, four, last, sgn, Fin.sum_univ_four]

/-- x.geo.convex-bodies.switches.solution. Parts (a) and (b), with the matrix of order four. -/
theorem solution :
    (∀ n : ℕ, 1 ≤ n → ∀ a : Matrix (Fin n) (Fin n) ℝ, IsState a →
      (∀ x y, surplus a x y =
        (#{p : Fin n × Fin n | a p.1 p.2 * sgn (x p.1) * sgn (y p.2) = 1} : ℝ) -
          #{p : Fin n × Fin n | a p.1 p.2 * sgn (x p.1) * sgn (y p.2) = -1}) ∧
      (∃ x y, (n:ℝ) ^ ((3:ℝ)/2) / √3 ≤ surplus a x y) ∧
      (Perpendicular a → ∀ x y, surplus a x y ≤ (n:ℝ) ^ ((3:ℝ)/2))) ∧
    IsState four ∧ Perpendicular four ∧ surplus four last last = 8 ∧
      ∀ x y, surplus four x y ≤ 8 := by
  refine ⟨fun n _ a ha => ⟨surplus_count ha, reach ha, bound ha⟩,
    four_works.1, four_works.2.1, four_works.2.2, fun x y => ?_⟩
  refine (bound four_works.1 four_works.2.1 x y).trans_eq ?_
  rw [power, show ((4:ℕ):ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end Arche.Lessons.ConvexBodies.Switches
