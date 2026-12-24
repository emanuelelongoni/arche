import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
import Arche.Lessons.Differentials.KaehlerSymbols

/-!
# A differential on the cusp that is almost zero

Certificate of `x.ring.differentials.cusp.solution`.
-/

namespace Arche.Lessons.Differentials.Cusp

open Arche.Lessons.Differentials KaehlerSymbols KaehlerDifferential MvPolynomial

universe u

variable (K : Type u) [Field K]

/-- The equation `y² - x³`, as a family with one member. -/
noncomputable def equation : Unit → MvPolynomial (Fin 2) K := fun _ => X 1 ^ 2 - X 0 ^ 3

/-- The coordinate ring `A = K[x, y]/(y² - x³)`. -/
abbrev Curve : Type u := PolyQuot (equation K)

/-- The class of a polynomial in `A`. -/
noncomputable def cl : MvPolynomial (Fin 2) K →ₐ[K] Curve K := Ideal.Quotient.mkₐ K _

/-- The coordinate functions `x` and `y`. -/
noncomputable def x : Curve K := cl K (X 0)
/-- The coordinate function `y`. -/
noncomputable def y : Curve K := cl K (X 1)

/-- `ω = 2x dy - 3y dx`. -/
noncomputable def omega : Ω[Curve K⁄K] :=
  (2 * x K) • D K (Curve K) (y K) - (3 * y K) • D K (Curve K) (x K)

theorem relation : y K ^ 2 - x K ^ 3 = 0 := by
  have h : cl K (equation K ()) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self ()))
  rwa [equation, map_sub, map_pow, map_pow] at h

/-- The derivative of the equation: `2y dy = 3x² dx`. -/
theorem derivative_relation :
    (2 * y K) • D K (Curve K) (y K) = (3 * x K ^ 2) • D K (Curve K) (x K) := by
  have h := congrArg (D K (Curve K)) (relation K)
  rw [map_sub, map_zero, Derivation.leibniz_pow, Derivation.leibniz_pow, sub_eq_zero] at h
  simpa only [← Nat.cast_smul_eq_nsmul (Curve K), ← mul_smul, Nat.cast_ofNat, smul_eq_mul,
    Nat.add_one_sub_one, pow_one, Nat.reduceSub] using h

/-- `y ω = 2xy dy - 3y² dx = 3x³ dx - 3x³ dx = 0` in any module over a commutative ring. -/
theorem computation {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M] (x y : S) (dx dy : M)
    (h : (2 * y) • dy = (3 * x ^ 2) • dx) (he : y ^ 2 - x ^ 3 = 0) :
    y • ((2 * x) • dy - (3 * y) • dx) = 0 := by
  calc y • ((2 * x) • dy - (3 * y) • dx) = x • ((2 * y) • dy) - (3 * y ^ 2) • dx := by module
    _ = (3 * x ^ 3) • dx - (3 * y ^ 2) • dx := by rw [h]; module
    _ = (-(3 * (y ^ 2 - x ^ 3))) • dx := by module
    _ = 0 := by rw [he, mul_zero, neg_zero, zero_smul]

/-- Step 1. -/
theorem y_smul_omega : y K • omega K = 0 :=
  computation (S := Curve K) (x K) (y K) _ _ (derivative_relation K) (relation K)

/-- The map `x ↦ t²`, `y ↦ t³` from `A` to `K[t]`. -/
theorem exists_parametrisation : ∃ φ : Curve K →ₐ[K] Polynomial K,
    φ (x K) = Polynomial.X ^ 2 ∧ φ (y K) = Polynomial.X ^ 3 := by
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]
  have h0 : ψ (X 0) = Polynomial.X ^ 2 := aeval_X _ _
  have h1 : ψ (X 1) = Polynomial.X ^ 3 := aeval_X _ _
  have h (g : MvPolynomial (Fin 2) K) (hg : g ∈ Ideal.span (Set.range (equation K))) :
      ψ g = 0 := by
    have hle : Ideal.span (Set.range (equation K)) ≤ RingHom.ker ψ.toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      change ψ (X 1 ^ 2 - X 0 ^ 3) = 0
      rw [map_sub, map_pow, map_pow, h0, h1]; ring
    exact hle hg
  exact ⟨Ideal.Quotient.liftₐ _ ψ h, h0, h1⟩

/-- If `ω = 0`, it is a multiple of the relation: `2x = 2ya` and `3y = 3x²a`. -/
theorem multiple_of_relation (h : omega K = 0) :
    ∃ a : Curve K, 2 * x K = 2 * y K * a ∧ 3 * y K = 3 * x K ^ 2 * a := by
  obtain ⟨e, he⟩ := poly_equiv (equation K)
  have h0 : grad (equation K) (X 0) = ![1, 0] := by
    funext i; fin_cases i
    · exact (congrArg (cl K) (pderiv_X_self 0)).trans (map_one _)
    · exact (congrArg (cl K) (pderiv_X_of_ne (by decide))).trans (map_zero _)
  have h1 : grad (equation K) (X 1) = ![0, 1] := by
    funext i; fin_cases i
    · exact (congrArg (cl K) (pderiv_X_of_ne (by decide))).trans (map_zero _)
    · exact (congrArg (cl K) (pderiv_X_self 1)).trans (map_one _)
  have hrel : grad (equation K) (equation K ()) = ![-(3 * x K ^ 2), 2 * y K] := by
    funext i
    change cl K (pderiv i (X 1 ^ 2 - X 0 ^ 3)) = _
    rw [map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    have h3 : cl K 3 = 3 := map_ofNat (cl K) 3
    have h2 : cl K 2 = 2 := map_ofNat (cl K) 2
    fin_cases i
    · simp [x, h3]
    · simp [y, h2]
  have h2 : e (omega K) = (jacobi (equation K)).mkQ
      ((2 * x K) • ![0, 1] - (3 * y K) • ![1, 0]) := by
    rw [omega, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, ← h0, ← h1, ← he, ← he]
    rfl
  rw [h, map_zero, eq_comm] at h2
  have h3 := (Submodule.Quotient.mk_eq_zero _).1 h2
  have hr : Set.range (fun j => grad (equation K) (equation K j)) =
      {grad (equation K) (equation K ())} := Set.range_unique
  rw [jacobi, hr, hrel, Submodule.mem_span_singleton] at h3
  obtain ⟨a, ha⟩ := h3
  have e0 := congrFun ha 0
  have e1 := congrFun ha 1
  simp only [Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    mul_zero, mul_one, zero_sub, sub_zero] at e0 e1
  exact ⟨a, by linear_combination -e1, by linear_combination e0⟩

/-- Step 2: `ω ≠ 0` for every field: compare the terms of lowest degree in `K[t]`. -/
theorem omega_ne_zero : omega K ≠ 0 := by
  intro h
  obtain ⟨a, h1, h2⟩ := multiple_of_relation K h
  obtain ⟨φ, hx, hy⟩ := exists_parametrisation K
  have e1 := congrArg φ h1
  have e2 := congrArg φ h2
  simp only [map_mul, map_pow, map_ofNat, hx, hy] at e1 e2
  -- the equations `2t² = 2t³a(t)` and `3t³ = 3t⁴a(t)`
  have c1 : (2 : K) = 0 := by
    have e : Polynomial.C (2 : K) * Polynomial.X ^ 2 =
        (Polynomial.C 2 * φ a) * Polynomial.X ^ 3 := by
      rw [Polynomial.C_ofNat]; linear_combination e1
    have := congrArg (fun p : Polynomial K => p.coeff 2) e
    simpa [Polynomial.coeff_mul_X_pow'] using this
  have c2 : (3 : K) = 0 := by
    have e : Polynomial.C (3 : K) * Polynomial.X ^ 3 =
        (Polynomial.C 3 * φ a) * Polynomial.X ^ 4 := by
      rw [Polynomial.C_ofNat]; linear_combination e2
    have := congrArg (fun p : Polynomial K => p.coeff 3) e
    simpa [Polynomial.coeff_mul_X_pow'] using this
  exact one_ne_zero (α := K) (by linear_combination c2 - c1)

/-- The certificate of `x.ring.differentials.cusp.solution`: for every field `K`, `y ω = 0` and
`ω ≠ 0`. -/
theorem certificate : ∀ (K : Type u) [Field K],
    y K • ((2 * x K) • D K (Curve K) (y K) - (3 * y K) • D K (Curve K) (x K)) = 0 ∧
    (2 * x K) • D K (Curve K) (y K) - (3 * y K) • D K (Curve K) (x K) ≠ 0 :=
  fun K _ => ⟨y_smul_omega K, omega_ne_zero K⟩

end Arche.Lessons.Differentials.Cusp
