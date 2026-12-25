import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RootsThatAdd.Claim3

open Matrix Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.tensors.side.roots-that-add`, the problem "Walks on a
cube". A corner of the cube of dimension `d` is a list `Fin d → Fin 2` of zeros and ones.
-/

/-- The matrix `Q_d`: the entry is 1 where two corners differ in exactly one place, else 0. -/
def Q (d : ℕ) : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℝ := fun a b =>
  if (Finset.univ.filter fun i => a i ≠ b i).card = 1 then 1 else 0

/-- The corner that differs from `a` in the place `i` only. -/
def flip {d : ℕ} (a : Fin d → Fin 2) (i : Fin d) : Fin d → Fin 2 :=
  Function.update a i (1 - a i)

/-- The sign that belongs to two digits: -1 if both are 1, else 1. -/
def sgn (s x : Fin 2) : ℝ := if s = 1 ∧ x = 1 then -1 else 1

/-- The products of the vectors `(1, 1)` and `(1, -1)`: the row `s` has the factor `(1, -1)` in the
places where `s` is 1. -/
def H (d : ℕ) : Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℝ := fun s a => ∏ i, sgn (s i) (a i)

/-- The number of ones in a list. -/
def ones {d : ℕ} (s : Fin d → Fin 2) : ℕ := (Finset.univ.filter fun i => s i = 1).card

theorem flip_injective {d : ℕ} (a : Fin d → Fin 2) : Function.Injective (flip a) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp only [flip, Function.update_self, Function.update_of_ne hij] at this
  revert this
  generalize a i = x
  revert x
  decide

/-- Two corners are joined exactly if one is a flip of the other. -/
theorem joined_iff {d : ℕ} (a b : Fin d → Fin 2) :
    (Finset.univ.filter fun i => a i ≠ b i).card = 1 ↔ ∃ i, flip a i = b := by
  have two : ∀ x y : Fin 2, x ≠ y → 1 - x = y := by decide
  have two' : ∀ x : Fin 2, x ≠ 1 - x := by decide
  rw [Finset.card_eq_one]
  refine exists_congr fun i => ⟨fun h => ?_, ?_⟩
  · have h' (j : Fin d) : a j ≠ b j ↔ j = i := by
      simpa using Finset.ext_iff.1 h j
    ext1 j
    by_cases hj : j = i
    · subst hj
      simpa [flip] using two _ _ ((h' j).2 rfl)
    · rw [flip, Function.update_of_ne hj]
      exact not_not.1 fun hn => hj ((h' j).1 hn)
  · rintro rfl
    ext j
    rw [Finset.mem_filter_univ, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj
      simpa [flip] using two' (a j)
    · simp [flip, hj]

/-- A row of `Q_d` times a list is the sum over the neighbours of the corner. -/
theorem sum_Q {d : ℕ} (a : Fin d → Fin 2) (f : (Fin d → Fin 2) → ℝ) :
    ∑ b, Q d a b * f b = ∑ i, f (flip a i) := by
  rw [← Finset.sum_image (s := Finset.univ) (g := flip a) (f := f)
    fun i _ j _ h => flip_injective a h]
  simp only [Q, joined_iff, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  simp

/-- A flip in the place `i` multiplies the product by the sign of `s i`. -/
theorem H_flip {d : ℕ} (s a : Fin d → Fin 2) (i : Fin d) :
    H d s (flip a i) = sgn (s i) 1 * H d s a := by
  have two : ∀ x y : Fin 2, sgn x (1 - y) = sgn x 1 * sgn x y := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [sgn]
  rw [H, H, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => sgn (s j) (a j)) (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp [flip, two]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [flip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The sum of the signs is the number of zeros minus the number of ones. -/
theorem sum_sgn {d : ℕ} (s : Fin d → Fin 2) : ∑ i, sgn (s i) 1 = (d : ℝ) - 2 * ones s := by
  have h (i : Fin d) : sgn (s i) 1 = 1 - 2 * if s i = 1 then 1 else 0 := by
    by_cases hs : s i = 1 <;> simp [sgn, hs]
    norm_num
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, ones]
  simp

theorem H_symm {d : ℕ} (s a : Fin d → Fin 2) : H d s a = H d a s := by
  simp [H, sgn, and_comm]

/-- The products are eigenvectors: `Q_d H = H D` with the diagonal matrix of the `d - 2k`. -/
theorem Q_mul_H (d : ℕ) :
    Q d * H d = H d * diagonal fun s => (d : ℝ) - 2 * ones s := by
  ext a s
  rw [Matrix.mul_apply, mul_diagonal, sum_Q a fun b => H d b s]
  simp only [H_symm _ s, H_flip]
  rw [← Finset.sum_mul, sum_sgn, mul_comm]

/-- The products are orthogonal, and each has the square length `2 ^ d`. -/
theorem H_mul_H (d : ℕ) : H d * H d = (2 : ℝ) ^ d • (1 : Matrix _ _ ℝ) := by
  have two : ∀ x y : Fin 2, ∑ z, sgn x z * sgn z y = if x = y then 2 else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [sgn, Fin.sum_univ_two]
    norm_num
  ext s t
  simp only [Matrix.mul_apply, H, ← Finset.prod_mul_distrib, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [← Fintype.prod_sum fun i z => sgn (s i) z * sgn z (t i)]
  simp only [two]
  by_cases h : s = t
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- `H` as an invertible matrix. -/
noncomputable def U (d : ℕ) : (Matrix (Fin d → Fin 2) (Fin d → Fin 2) ℝ)ˣ where
  val := H d
  inv := ((2 : ℝ) ^ d)⁻¹ • H d
  val_inv := by rw [mul_smul_comm, H_mul_H, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  inv_val := by rw [smul_mul_assoc, H_mul_H, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem Q_eq (d : ℕ) : Q d = (U d).val * (diagonal fun s => (d : ℝ) - 2 * ones s) *
    (U d)⁻¹.val := by
  rw [Units.eq_mul_inv_iff_mul_eq]
  exact Q_mul_H d

/-- The lists of zeros and ones as the subsets of the `d` places. -/
def places (d : ℕ) : (Fin d → Fin 2) ≃ Finset (Fin d) where
  toFun s := Finset.univ.filter fun i => s i = 1
  invFun t i := if i ∈ t then 1 else 0
  left_inv s := by
    ext1 i
    have : ∀ x : Fin 2, (if x = 1 then 1 else 0) = x := by decide
    simpa using this (s i)
  right_inv t := by ext i; simp

/-- Exactly `d choose k` lists have `k` ones, written for sums. -/
theorem sum_ones {α : Type*} [AddCommMonoid α] (d : ℕ) (f : ℕ → α) :
    ∑ s : Fin d → Fin 2, f (ones s) = ∑ k ∈ Finset.range (d + 1), d.choose k • f k := by
  have h := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin d)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  exact Fintype.sum_equiv (places d) _ _ fun _ => rfl

/-- The same for products. -/
theorem prod_ones {α : Type*} [CommMonoid α] (d : ℕ) (f : ℕ → α) :
    ∏ s : Fin d → Fin 2, f (ones s) = ∏ k ∈ Finset.range (d + 1), f k ^ d.choose k :=
  sum_ones (α := Additive α) d f

/-- The characteristic polynomial of `Q_d`. -/
theorem charpoly_Q (d : ℕ) :
    (Q d).charpoly = ∏ k ∈ Finset.range (d + 1), (X - C ((d : ℝ) - 2 * k)) ^ d.choose k := by
  rw [Q_eq, coe_units_inv, charpoly_units_conj, charpoly_diagonal]
  exact prod_ones d fun k => X - C ((d : ℝ) - 2 * k)

/-- The diagonal entries of the powers. -/
theorem pow_Q_diag (d l : ℕ) (a : Fin d → Fin 2) : (Q d ^ l) a a =
    1 / 2 ^ d * ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * ((d : ℝ) - 2 * k) ^ l := by
  have hs (s : Fin d → Fin 2) : H d a s * H d s a = 1 := by
    rw [H_symm s a, H, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [sgn]
    split_ifs <;> norm_num
  have h := sum_ones d fun k => ((d : ℝ) - 2 * k) ^ l
  simp only [nsmul_eq_mul] at h
  rw [Q_eq, Units.conj_pow, diagonal_pow, ← h, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_diagonal]
  change H d a s * _ * (((2 : ℝ) ^ d)⁻¹ * H d s a) = _
  rw [Pi.pow_apply]
  linear_combination ((2 : ℝ) ^ d)⁻¹ * ((d : ℝ) - 2 * ones s) ^ l * hs s

/-- The claim `m3`. -/
theorem certificate :
    -- the characteristic polynomial: `d - 2k` occurs `d choose k` times
    (∀ d : ℕ, 1 ≤ d → (Q d).charpoly =
      ∏ k ∈ Finset.range (d + 1), (X - C ((d : ℝ) - 2 * k)) ^ d.choose k) ∧
    -- the diagonal entries of the powers
    (∀ d l : ℕ, 1 ≤ d → ∀ a : Fin d → Fin 2, (Q d ^ l) a a =
      1 / 2 ^ d * ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * ((d : ℝ) - 2 * k) ^ l) ∧
    -- the case `d = 3`, `l = 4`
    (∀ a : Fin 3 → Fin 2, (Q 3 ^ 4) a a = 21) := by
  refine ⟨fun d _ => charpoly_Q d, fun d l _ => pow_Q_diag d l, fun a => ?_⟩
  rw [pow_Q_diag]
  norm_num [Finset.sum_range_succ, Nat.choose]

end Arche.Developments.RootsThatAdd.Claim3
