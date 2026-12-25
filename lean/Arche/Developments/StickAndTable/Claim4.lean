import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.StickAndTable.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.nearest.shadow.stick-and-table`, stated in the problem
"The nearest symmetric matrix".
-/

open Matrix

variable {n : ℕ}

/-- The product of the problem: the sum of all products of entries at equal places. -/
def prod (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- The distance that belongs to this product. -/
noncomputable def distance (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ := √(prod (A - B) (A - B))

/-- `S` is a symmetric matrix with the least distance from `A`. -/
def IsNearest (A S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.IsSymm ∧ ∀ T : Matrix (Fin n) (Fin n) ℝ, T.IsSymm → distance A S ≤ distance A T

theorem prod_self_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ prod A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem eq_zero_of_prod_self (A : Matrix (Fin n) (Fin n) ℝ) (h : prod A A = 0) : A = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h1 j
    (Finset.mem_univ j)
  exact mul_self_eq_zero.1 h2

/-- A symmetric matrix and a matrix that changes its sign under transposition are
perpendicular. -/
theorem prod_eq_zero {S B : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (hB : Bᵀ = -B) :
    prod B S = 0 := by
  have h : prod B S = -prod B S := by
    conv_lhs => rw [prod, Finset.sum_comm]
    simp only [prod, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : B j i = -B i j := congrFun (congrFun hB i) j
    rw [h1, hS.apply i j, neg_mul]
  linarith

/-- The theorem of Pythagoras for the symmetric part of `A`. -/
theorem prod_sub (A T : Matrix (Fin n) (Fin n) ℝ) (hT : T.IsSymm) :
    prod (A - T) (A - T) =
      prod (A - (1 / 2 : ℝ) • (A + Aᵀ)) (A - (1 / 2 : ℝ) • (A + Aᵀ)) +
      prod ((1 / 2 : ℝ) • (A + Aᵀ) - T) ((1 / 2 : ℝ) • (A + Aᵀ) - T) := by
  have hS : ((1 / 2 : ℝ) • (A + Aᵀ) - T).IsSymm :=
    ((isSymm_add_transpose_self A).smul _).sub hT
  have hB : (A - (1 / 2 : ℝ) • (A + Aᵀ))ᵀ = -(A - (1 / 2 : ℝ) • (A + Aᵀ)) := by
    ext i j
    simp
    ring
  have h := prod_eq_zero hS hB
  have h2 : prod (A - T) (A - T) =
      prod (A - (1 / 2 : ℝ) • (A + Aᵀ)) (A - (1 / 2 : ℝ) • (A + Aᵀ)) +
      prod ((1 / 2 : ℝ) • (A + Aᵀ) - T) ((1 / 2 : ℝ) • (A + Aᵀ) - T) +
      2 * prod (A - (1 / 2 : ℝ) • (A + Aᵀ)) ((1 / 2 : ℝ) • (A + Aᵀ) - T) := by
    simp only [prod, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply]
    ring
  rw [h2, h, mul_zero, add_zero]

/-- The first part of the claim `m4`. -/
theorem isNearest_iff (A S : Matrix (Fin n) (Fin n) ℝ) :
    IsNearest A S ↔ S = (1 / 2 : ℝ) • (A + Aᵀ) := by
  have hsym : ((1 / 2 : ℝ) • (A + Aᵀ)).IsSymm := (isSymm_add_transpose_self A).smul _
  constructor
  · rintro ⟨hS, hmin⟩
    have h1 := (Real.sqrt_le_sqrt_iff (prod_self_nonneg _)).1 (hmin _ hsym)
    rw [prod_sub A S hS] at h1
    have h2 := prod_self_nonneg ((1 / 2 : ℝ) • (A + Aᵀ) - S)
    exact (sub_eq_zero.1 (eq_zero_of_prod_self _ (le_antisymm (by linarith) h2))).symm
  · rintro rfl
    refine ⟨hsym, fun T hT => Real.sqrt_le_sqrt ?_⟩
    rw [prod_sub A T hT]
    exact le_add_of_nonneg_right (prod_self_nonneg _)

/-- The claim `m4`. -/
theorem certificate :
    -- the symmetric part, and only it, is a nearest symmetric matrix
    (∀ (n : ℕ) (A S : Matrix (Fin n) (Fin n) ℝ),
      IsNearest A S ↔ S = (1 / 2 : ℝ) • (A + Aᵀ)) ∧
    -- the example
    (1 / 2 : ℝ) • (!![1, 2; 6, 5] + !![1, 2; 6, 5]ᵀ) = (!![1, 4; 4, 5] : Matrix _ _ ℝ) ∧
    distance !![1, 2; 6, 5] !![1, 4; 4, 5] ^ 2 = 8 := by
  refine ⟨fun n => isNearest_iff, ?_, ?_⟩
  · have h : (!![1, 2; 6, 5] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 6; 2, 5] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [distance, Real.sq_sqrt (prod_self_nonneg _)]
    norm_num [prod, Fin.sum_univ_two]

end Arche.Developments.StickAndTable.Claim4
