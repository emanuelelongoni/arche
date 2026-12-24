import Mathlib
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-! `ring.lie-structure.weyl-character.proof`, step 7: the identity
`s_λ det(x_i^(n-j)) = det(x_i^(λ_j+n-j))`. The formula of Jacobi and Trudi, which the text cites
(`comb.tableaux.jacobi-trudi`), is taken from TauCeti; the quotient of determinants is derived from it
as in the text. The indices run from 0. -/
namespace Arche.Lessons.LieStructure.SchurQuotient
open MvPolynomial Finset
variable {n : ℕ}

local notation "R" => MvPolynomial (Fin n) ℂ

/-- The product `∏ (1 - x_l t)` over the variables other than `x_i`; its coefficients are
`(-1)^k e_k^(i)`. -/
noncomputable def others (i : Fin n) : Polynomial R :=
  ∏ l ∈ univ.erase i, (1 - Polynomial.C (X l) * Polynomial.X)

lemma others_degree (i : Fin n) : (others i).natDegree ≤ n - 1 := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun l _ => ?_).trans (by simp)
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  simp only [Polynomial.natDegree_one, zero_le, sup_of_le_right]
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

/-- `∑ h_k t^k ∏_(l ≠ i) (1 - x_l t) = 1 / (1 - x_i t)`. -/
lemma generating (i : Fin n) : PowerSeries.mk (fun k => hsymm (Fin n) ℂ k) * (others i : PowerSeries R) =
    PowerSeries.mk fun k => (X i : R) ^ k := by
  have e : (others i : PowerSeries R) =
      ∏ l ∈ univ.erase i, (1 - PowerSeries.C (X l : R) * PowerSeries.X) := by
    rw [others, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp
  rw [TauCeti.mk_hsymm_eq_prod_mk_pow, e, ← mul_prod_erase univ _ (mem_univ i), mul_assoc,
    ← prod_mul_distrib, prod_eq_one fun l _ =>
      TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (X l : R), mul_one]

/-- `x_i^p = ∑_k h_(p-n+k) (-1)^(n-k) e_(n-k)^(i)`. -/
lemma power (i : Fin n) (p : ℕ) : (X i : R) ^ p =
    ∑ k : Fin n, (others i).coeff (n - 1 - k) *
      TauCeti.hsymmInt (Fin n) ℂ ((p : ℤ) - (n - 1) + k) := by
  have h := congrArg (PowerSeries.coeff p) (generating i)
  rw [PowerSeries.coeff_mk, mul_comm, PowerSeries.coeff_mul] at h
  rw [← h]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  have n0 : 0 < n := i.pos
  -- both sides are the sum over the pairs `(b, c)` with `b < n` and `b + c = p`
  let F : ℕ → R := fun b => (others i).coeff b * TauCeti.hsymmInt (Fin n) ℂ ((p : ℤ) - b)
  have right : ∑ k : Fin n, (others i).coeff (n - 1 - k) *
      TauCeti.hsymmInt (Fin n) ℂ ((p : ℤ) - (n - 1) + k) = ∑ b ∈ range n, F b := by
    rw [← sum_range_reflect, ← Fin.sum_univ_eq_sum_range (fun k => F (n - 1 - k)) n]
    refine sum_congr rfl fun k _ => ?_
    simp only [F]
    congr 2
    have := k.2
    omega
  rw [right, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have left : ∑ b ∈ range (p + 1), (others i).coeff b * hsymm (Fin n) ℂ (p - b) =
      ∑ b ∈ range (p + 1), F b := sum_congr rfl fun b hb => by
    have := mem_range.mp hb
    simp only [F]
    rw [show (p : ℤ) - b = ((p - b : ℕ) : ℤ) by omega, TauCeti.hsymmInt_natCast]
  refine left.trans ?_
  have big1 : ∑ b ∈ range (p + 1), F b = ∑ b ∈ range (p + 1 + n), F b :=
    sum_subset (range_mono (by omega)) fun b _ hb => by
      rw [mem_range] at hb
      simp only [F]
      rw [TauCeti.hsymmInt_of_neg (by omega), mul_zero]
  have big2 : ∑ b ∈ range n, F b = ∑ b ∈ range (p + 1 + n), F b :=
    sum_subset (range_mono (by omega)) fun b _ hb => by
      rw [mem_range] at hb
      simp only [F]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := others_degree i; omega), zero_mul]
  rw [big1, big2]

/-- The matrix `((-1)^(n-k) e_(n-k)^(i))`. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  .of fun i k => (others i).coeff (n - 1 - k)

/-- The matrix of the powers is a product. By the formula of Jacobi and Trudi the second factor has
the determinant `s_λ`. -/
lemma powers_det (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    (Matrix.of fun i j : Fin n => (X i : R) ^ (μ.rowLen j + (n - 1 - j))).det =
      (M n).det * TauCeti.diagramSchurPoly n ℂ μ := by
  rw [TauCeti.diagramSchurPoly_eq_det_hsymmInt n μ hμ, ← Matrix.det_transpose (Matrix.of _),
    ← Matrix.det_transpose (Matrix.of fun i j : Fin n => TauCeti.hsymmInt _ _ _),
    ← Matrix.det_transpose (Matrix.transpose _), Matrix.transpose_transpose, ← Matrix.det_mul]
  congr 1
  ext1 i j
  rw [Matrix.of_apply, power, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [M, Matrix.of_apply, Matrix.transpose_apply, Matrix.of_apply]
  congr 2
  have := j.2
  omega

/-- `s_λ det(x_i^(n-j)) = det(x_i^(λ_j+n-j))`. -/
theorem bialternant (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    TauCeti.diagramSchurPoly n ℂ μ * (Matrix.of fun i j : Fin n => (X i : R) ^ (n - 1 - j : ℕ)).det =
      (Matrix.of fun i j : Fin n => (X i : R) ^ (μ.rowLen j + (n - 1 - j))).det := by
  have z (j : ℕ) : (⊥ : YoungDiagram).rowLen j = 0 := by
    by_contra h
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))
  have c : (⊥ : YoungDiagram).colLen 0 = 0 := by
    by_contra h
    exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h))
  have h := powers_det (n := n) ⊥ (by omega)
  simp only [z, zero_add] at h
  rw [show TauCeti.diagramSchurPoly n ℂ ⊥ = 1 from TauCeti.diagramSchurPoly_bot, mul_one] at h
  rw [h, powers_det μ hμ, mul_comm]

end Arche.Lessons.LieStructure.SchurQuotient
