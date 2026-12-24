import Arche.Lessons.LinearOde.SplitExponential
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.LinearAlgebra.Lagrange

/-!
Every invertible complex matrix is an exponential: part (a) of ana.ode.logarithm. The identity
`exp (log (1 + z)) = 1 + z` between formal power series is Mathlib's; here it is carried over to a
nilpotent matrix, where both series end.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.LinearOde.MatrixLogarithm
open Exponential SplitExponential
variable {n : ℕ}

section Series
open PowerSeries

/-- The logarithm series up to the power `m - 1`. -/
def L (m : ℕ) : Polynomial ℂ := trunc m (log ℂ)

/-- The exponential series up to the power `m - 1`. -/
def E (m : ℕ) : Polynomial ℂ := trunc m (PowerSeries.exp ℂ)

lemma trunc_dvd (m : ℕ) (f : ℂ⟦X⟧) : X ^ m ∣ f - (trunc m f : ℂ⟦X⟧) := by
  refine ⟨mk fun i => coeff (i + m) f, ?_⟩
  rw [sub_eq_iff_eq_add]
  exact eq_X_pow_mul_shift_add_trunc m f

/-- The identity of the power series, up to the power `m - 1`. -/
lemma comp_dvd (m : ℕ) : Polynomial.X ^ m ∣ (E m).comp (L m) - (1 + Polynomial.X) := by
  have hs : HasSubst (log ℂ) := HasSubst.log
  -- replace `exp` by its beginning
  have one : X ^ m ∣ (1 + X : ℂ⟦X⟧) - Polynomial.aeval (log ℂ) (E m) := by
    obtain ⟨g, hg⟩ := trunc_dvd m (PowerSeries.exp ℂ)
    have e := congrArg (PowerSeries.subst (log ℂ)) hg
    have hX : (X : ℂ⟦X⟧) ∣ log ℂ := X_dvd_iff.mpr constantCoeff_log
    rw [subst_sub hs, subst_exp_log, subst_coe hs, subst_mul hs, subst_pow hs, subst_X hs] at e
    exact e ▸ (pow_dvd_pow_of_dvd hX m).mul_right _
  -- replace `log` by its beginning
  have two : X ^ m ∣ Polynomial.aeval (log ℂ) (E m) -
      Polynomial.aeval ((L m : Polynomial ℂ) : ℂ⟦X⟧) (E m) := by
    refine (trunc_dvd m (log ℂ)).trans ?_
    rw [Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have cast : ((((E m).comp (L m) - (1 + Polynomial.X) : Polynomial ℂ)) : ℂ⟦X⟧) =
      Polynomial.aeval ((L m : Polynomial ℂ) : ℂ⟦X⟧) (E m) - (1 + X) := by
    have h := Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom (R := ℂ) ℂ) (L m)
      (E m)
    rw [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.comp_eq_aeval]
    simp only [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
      PowerSeries.map_id] at h
    exact congrArg (· - (1 + X)) h.symm
  have all : X ^ m ∣ (((E m).comp (L m) - (1 + Polynomial.X) : Polynomial ℂ) : ℂ⟦X⟧) := by
    rw [cast, ← dvd_neg]
    have := dvd_add one two
    rw [sub_add_sub_cancel] at this
    rwa [neg_sub]
  rw [Polynomial.X_pow_dvd_iff]
  rw [PowerSeries.X_pow_dvd_iff] at all
  intro d hd
  simpa only [Polynomial.coeff_coe] using all d hd

end Series

/-- `R' = R - R²/2 + R³/3 - ⋯`, up to the power `m - 1`; the term for `k = 0` is zero. -/
def logSum (R : M n) (m : ℕ) : M n := ∑ k ∈ Finset.range m, ((-1 : ℂ) ^ (k + 1) / k) • R ^ k

lemma logSum_eq (R : M n) (m : ℕ) : logSum R m = Polynomial.aeval R (L m) := by
  rw [L, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_log, ← Algebra.smul_def]
  by_cases h : k = 0
  · simp [h]
  · simp [h]

/-- `exp (R') = 1 + R` for a nilpotent matrix `R`. -/
theorem exp_logSum {R : M n} {m : ℕ} (h : R ^ m = 0) : exp (logSum R m) = 1 + R := by
  have nil : logSum R m ^ m = 0 := by
    have d : Polynomial.X ∣ L m := by
      rw [Polynomial.X_dvd_iff, L, PowerSeries.coeff_trunc]
      simp
    obtain ⟨u, hu⟩ := d
    rw [logSum_eq, ← map_pow, hu, mul_pow, map_mul, map_pow, Polynomial.aeval_X, h, zero_mul]
  have e : exp (logSum R m) = Polynomial.aeval (logSum R m) (E m) := by
    rw [exp_nilpotent nil, E, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_exp, ← Algebra.smul_def, ← Complex.coe_smul]
    simp
  obtain ⟨g, hg⟩ := comp_dvd m
  have z := congrArg (Polynomial.aeval R) hg
  rw [map_mul, map_pow, Polynomial.aeval_X, h, zero_mul, map_sub, Polynomial.aeval_comp,
    ← logSum_eq, ← e, sub_eq_zero] at z
  simpa using z

/-- A polynomial of `S diag(d) S⁻¹`. -/
lemma aeval_diagonalisable (S : (M n)ˣ) (d : Fin n → ℂ) (q : Polynomial ℂ) :
    Polynomial.aeval (S.val * diagonal d * S.inv) q =
      S.val * diagonal (fun i => q.eval (d i)) * S.inv := by
  have pow : ∀ k : ℕ, (S.val * diagonal d * S.inv) ^ k =
      S.val * diagonal (fun i => d i ^ k) * S.inv := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [mul_assoc]
      rw [← mul_assoc S.inv S.val, S.inv_val, one_mul, ← mul_assoc (diagonal _) (diagonal _),
        diagonal_mul_diagonal]
      simp only [pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← add_mul, ← mul_add, diagonal_add]
    simp only [Polynomial.eval_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, pow, ← smul_mul_assoc, ← mul_smul_comm,
      ← diagonal_smul]
    simp only [Polynomial.eval_monomial]
    rfl

/-- ana.ode.logarithm.proof, step 1. Part (a): every invertible complex matrix is an exponential. -/
theorem matrix_logarithm {A : M n} (hA : IsUnit A) : ∃ B : M n, exp B = A := by
  classical
  obtain ⟨S, d, N, h⟩ := exists_split A
  -- the eigenvalues of `D` are not zero, so `D` is invertible
  have d0 : ∀ i, d i ≠ 0 := by
    intro i z
    obtain ⟨v, v0, hv⟩ := h.eigenvalue i
    rw [z, zero_smul] at hv
    obtain ⟨u, rfl⟩ := hA
    apply v0
    rw [← one_mulVec v, ← u.inv_val, ← mulVec_mulVec, hv, mulVec_zero]
  have cancel : ∀ a b : Fin n → ℂ, (∀ i, a i * b i = 1) →
      (S.val * diagonal a * S.inv) * (S.val * diagonal b * S.inv) = 1 := by
    intro a b ab
    simp only [mul_assoc]
    rw [← mul_assoc S.inv S.val, S.inv_val, one_mul, ← mul_assoc (diagonal _) (diagonal _),
      diagonal_mul_diagonal]
    simp only [ab, diagonal_one, one_mul, S.val_inv]
  let D : (M n)ˣ := ⟨S.val * diagonal d * S.inv, S.val * diagonal (fun i => (d i)⁻¹) * S.inv,
    cancel _ _ fun i => mul_inv_cancel₀ (d0 i), cancel _ _ fun i => inv_mul_cancel₀ (d0 i)⟩
  have comm : Commute D.val N := h.comm
  -- `A = D (1 + R)` with a nilpotent `R` that commutes with `D`
  let R : M n := D⁻¹.val * N
  have cR : Commute D.val R := ((Commute.refl D.val).units_inv_right).mul_right comm
  obtain ⟨m, hm⟩ := h.nil
  have nR : R ^ m = 0 := by
    rw [(comm.units_inv_left).mul_pow, hm, mul_zero]
  have prod : A = D.val * (1 + R) := by
    rw [mul_add, mul_one, ← mul_assoc, D.mul_inv, one_mul]
    exact h.sum
  -- `q (D)` is a logarithm of `D`
  let q : Polynomial ℂ := Lagrange.interpolate (Finset.univ.image d) _root_.id Complex.log
  have hq : ∀ i, q.eval (d i) = Complex.log (d i) := fun i =>
    Lagrange.eval_interpolate_at_node Complex.log Function.injective_id.injOn
      (Finset.mem_image_of_mem d (Finset.mem_univ i))
  have eD : exp (Polynomial.aeval D.val q) = D.val := by
    have := exp_diagonalisable S (fun i => q.eval (d i)) 1
    rw [one_smul] at this
    refine (congrArg exp (aeval_diagonalisable S d q)).trans (this.trans ?_)
    simp only [Complex.ofReal_one, one_mul, hq, Complex.exp_log (d0 _)]
    rfl
  have cB : Commute (Polynomial.aeval D.val q) (logSum R m) := by
    rw [Polynomial.aeval_eq_sum_range]
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ =>
      ((cR.pow_pow i k).smul_right _).smul_left _
  refine ⟨Polynomial.aeval D.val q + logSum R m, ?_⟩
  exact (addition _ _ cB).trans ((congrArg₂ (· * ·) eD (exp_logSum nR)).trans prod.symm)

end Arche.Lessons.LinearOde.MatrixLogarithm
