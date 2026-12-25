import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.MakeItZero.Claim8

/-!
Certificate for the claim `m8` of `dev.lin.spaces.quotient.make-it-zero`:
the complex numbers as a quotient of the real polynomials.

`C a + C b * X` is the polynomial `a + b x`.
-/

open Polynomial

/-- The set of the multiples of `x^2 + 1`, as a subspace of the real polynomials. -/
def W : Submodule ℝ ℝ[X] where
  carrier := {p | ∃ q : ℝ[X], p = (X ^ 2 + 1) * q}
  add_mem' := by
    rintro p p' ⟨q, rfl⟩ ⟨q', rfl⟩
    exact ⟨q + q', by ring⟩
  zero_mem' := ⟨0, by ring⟩
  smul_mem' := by
    rintro r p ⟨q, rfl⟩
    exact ⟨r • q, by rw [mul_smul_comm]⟩

/-- The value of a real polynomial at `i`. -/
noncomputable def atI : ℝ[X] →ₗ[ℝ] ℂ := (aeval Complex.I).toLinearMap

theorem atI_mul (p q : ℝ[X]) : atI (p * q) = atI p * atI q := map_mul (aeval Complex.I) p q

theorem atI_linear (a b : ℝ) : atI (C a + C b * X) = a + b * Complex.I := by
  simp [atI]

theorem atI_multiple (q : ℝ[X]) : atI ((X ^ 2 + 1) * q) = 0 := by
  rw [atI_mul, show atI (X ^ 2 + 1) = 0 by simp [atI], zero_mul]

/-- Division with remainder: every polynomial is `(x^2 + 1) q + (a + b x)`. -/
theorem exists_remainder (p : ℝ[X]) :
    ∃ (q : ℝ[X]) (a b : ℝ), p = (X ^ 2 + 1) * q + (C a + C b * X) := by
  have hm : (X ^ 2 + 1 : ℝ[X]).Monic := by monicity!
  have hd : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hr : (p %ₘ (X ^ 2 + 1)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm (fun h => by rw [h] at hd; simp at hd)
    omega
  obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one hr
  refine ⟨p /ₘ (X ^ 2 + 1), a, b, ?_⟩
  rw [add_comm (C a), ← h, add_comm]
  exact (modByMonic_add_div p _).symm

theorem linear_eq_zero {a b : ℝ} (h : (a : ℂ) + b * Complex.I = 0) : a = 0 ∧ b = 0 := by
  constructor
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

/-- The polynomials with the value 0 at `i` are the multiples of `x^2 + 1`. -/
theorem ker_atI : LinearMap.ker atI = W := by
  ext p
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    obtain ⟨q, a, b, rfl⟩ := exists_remainder p
    rw [map_add, atI_multiple, zero_add, atI_linear] at h
    obtain ⟨rfl, rfl⟩ := linear_eq_zero h
    exact ⟨q, by simp⟩
  · rintro ⟨q, rfl⟩
    exact atI_multiple q

theorem atI_surjective : Function.Surjective atI := fun z =>
  ⟨C z.re + C z.im * X, by rw [atI_linear, Complex.re_add_im]⟩

/-- The isomorphism from the quotient to the complex numbers: the value at `i`. -/
noncomputable def toComplex : (ℝ[X] ⧸ W) ≃ₗ[ℝ] ℂ :=
  (Submodule.quotEquivOfEq _ _ ker_atI.symm).trans (atI.quotKerEquivOfSurjective atI_surjective)

theorem toComplex_mk (p : ℝ[X]) : toComplex (Submodule.Quotient.mk p) = atI p := rfl

/-- The map `(a, b) ↦ (a + b x) + W`. -/
noncomputable def fromPlane : (ℝ × ℝ) →ₗ[ℝ] (ℝ[X] ⧸ W) where
  toFun c := Submodule.Quotient.mk (C c.1 + C c.2 * X)
  map_add' c d := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, C_add]
    ring
  map_smul' r c := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, C_mul, smul_eq_C_mul]
    ring

theorem fromPlane_bijective : Function.Bijective fromPlane := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have h1 : toComplex (Submodule.Quotient.mk (C a + C b * X)) = 0 := by
      rw [show Submodule.Quotient.mk (C a + C b * X) = (0 : ℝ[X] ⧸ W) from h, map_zero]
    rw [toComplex_mk, atI_linear] at h1
    obtain ⟨rfl, rfl⟩ := linear_eq_zero h1
    rfl
  · intro u
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective W u
    obtain ⟨q, a, b, rfl⟩ := exists_remainder p
    refine ⟨(a, b), (Submodule.Quotient.eq W).2 ⟨-q, ?_⟩⟩
    ring

/-- The claim `m8`. -/
theorem certificate :
    -- the subspace `W` consists of the multiples of `x^2 + 1`
    (∀ p : ℝ[X], p ∈ W ↔ ∃ q : ℝ[X], p = (X ^ 2 + 1) * q) ∧
    -- every coset contains exactly one polynomial `a + b x`
    (∀ u : ℝ[X] ⧸ W, ∃! r : ℝ[X], (∃ a b : ℝ, r = C a + C b * X) ∧ Submodule.Quotient.mk r = u) ∧
    -- `(a, b) ↦ (a + b x) + W` is a linear isomorphism
    (∃ e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ[X] ⧸ W), ∀ a b : ℝ,
      e (a, b) = Submodule.Quotient.mk (C a + C b * X)) ∧
    -- the product of cosets is well defined
    ∃ m : (ℝ[X] ⧸ W) → (ℝ[X] ⧸ W) → (ℝ[X] ⧸ W),
      (∀ p q : ℝ[X], m (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
        Submodule.Quotient.mk (p * q)) ∧
      -- the square of the coset of `x` is the coset of `-1`
      m (Submodule.Quotient.mk X) (Submodule.Quotient.mk X) = Submodule.Quotient.mk (-1) ∧
      -- and the coset of `a + b x` corresponds to the complex number `a + b i`
      ∃ φ : (ℝ[X] ⧸ W) ≃ ℂ,
        (∀ a b : ℝ, φ (Submodule.Quotient.mk (C a + C b * X)) = a + b * Complex.I) ∧
        (∀ u v, φ (u + v) = φ u + φ v) ∧ (∀ u v, φ (m u v) = φ u * φ v) := by
  have hm : ∀ p q : ℝ[X], toComplex.symm (toComplex (Submodule.Quotient.mk p) *
      toComplex (Submodule.Quotient.mk q)) = Submodule.Quotient.mk (p * q) := fun p q => by
    rw [LinearEquiv.symm_apply_eq, toComplex_mk, toComplex_mk, toComplex_mk, atI_mul]
  refine ⟨fun p => Iff.rfl, fun u => ?_,
    ⟨LinearEquiv.ofBijective fromPlane fromPlane_bijective, fun a b => rfl⟩,
    fun u v => toComplex.symm (toComplex u * toComplex v), hm, (hm X X).trans ?_,
    toComplex.toEquiv, fun a b => atI_linear a b, fun u v => map_add toComplex u v,
    fun u v => toComplex.apply_symm_apply _⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := fromPlane_bijective.2 u
    refine ⟨C a + C b * X, ⟨⟨a, b, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨a', b', rfl⟩, h⟩
    have h1 : ((a', b') : ℝ × ℝ) = (a, b) := fromPlane_bijective.1 h
    rw [Prod.mk.injEq] at h1
    rw [h1.1, h1.2]
  · exact (Submodule.Quotient.eq W).2 ⟨1, by ring⟩

end Arche.Developments.MakeItZero.Claim8
