import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwiceIsNothing.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.invariant.diagonal.twice-is-nothing`, stated in the
section "An equation is enough".
-/

/-- The polynomial `(t - b)(t - c) / ((a - b)(a - c))`. -/
noncomputable def L {K : Type*} [Field K] (a b c : K) : K[X] :=
  C (((a - b) * (a - c))⁻¹) * ((X - C b) * (X - C c))

/-- The operator `(x, y) ↦ (x + y, y)`, the shear, over any field. -/
noncomputable def shear (K : Type*) [Field K] : Module.End K (Fin 2 → K) :=
  Matrix.mulVecLin !![1, 1; 0, 1]

/-- The three polynomials have the sum `1`. -/
theorem L_sum {K : Type*} [Field K] {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L a b c + L b a c + L c a b = 1 := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hac
  have h3 := sub_ne_zero.2 hbc
  have h1' := sub_ne_zero.2 hab.symm
  have h2' := sub_ne_zero.2 hac.symm
  have h3' := sub_ne_zero.2 hbc.symm
  have e1 : ((a - b) * (a - c))⁻¹ = (b - c) * ((a - b) * (a - c) * (b - c))⁻¹ := by
    field_simp
  have e2 : ((b - a) * (b - c))⁻¹ = -(a - c) * ((a - b) * (a - c) * (b - c))⁻¹ := by
    rw [← neg_sub a b]
    field_simp
  have e3 : ((c - a) * (c - b))⁻¹ = (a - b) * ((a - b) * (a - c) * (b - c))⁻¹ := by
    rw [← neg_sub a c, ← neg_sub b c]
    field_simp
  have e4 : C ((a - b) * (a - c) * (b - c)) * C ((a - b) * (a - c) * (b - c))⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero h1 h2) h3), C_1]
  rw [L, L, L, e1, e2, e3]
  simp only [C_mul, C_sub, C_neg] at e4 ⊢
  linear_combination e4

/-- If `(T - a)(T - b)(T - c) = 0`, then `T` multiplies `L a b c (T) v` by `a`. -/
theorem apply_L {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {a b c : K}
    {T : Module.End K V}
    (hT : aeval T ((X - C a) * (X - C b) * (X - C c)) = 0) (v : V) :
    T (aeval T (L a b c) v) = a • aeval T (L a b c) v := by
  have h : aeval T ((X - C a) * L a b c) = 0 := by
    rw [show (X - C a) * L a b c =
      C (((a - b) * (a - c))⁻¹) * ((X - C a) * (X - C b) * (X - C c)) by rw [L]; ring,
      map_mul, hT, mul_zero]
  have h' := LinearMap.congr_fun h v
  rw [map_mul, map_sub, aeval_X, aeval_C] at h'
  exact sub_eq_zero.1 h'

/-- The claim `m3`. -/
theorem certificate :
    -- three different numbers and an operator on a space of any dimension
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (a b c : K),
      a ≠ b → a ≠ c → b ≠ c → ∀ T : Module.End K V,
      (T - algebraMap K (Module.End K V) a) * (T - algebraMap K (Module.End K V) b) *
        (T - algebraMap K (Module.End K V) c) = 0 →
      L a b c + L b a c + L c a b = 1 ∧
      ∀ v : V, v = aeval T (L a b c) v + aeval T (L b a c) v + aeval T (L c a b) v ∧
        T (aeval T (L a b c) v) = a • aeval T (L a b c) v ∧
        T (aeval T (L b a c) v) = b • aeval T (L b a c) v ∧
        T (aeval T (L c a b) v) = c • aeval T (L c a b) v) ∧
    -- the shear, over every field
    (∀ (K : Type*) [Field K], (∀ x y : K, shear K ![x, y] = ![x + y, y]) ∧
      minpoly K (shear K) = (X - 1) ^ 2) := by
  constructor
  · intro K V _ _ _ a b c hab hac hbc T hT
    have hT' : aeval T ((X - C a) * (X - C b) * (X - C c)) = 0 := by
      simpa only [map_mul, map_sub, aeval_X, aeval_C] using hT
    refine ⟨L_sum hab hac hbc, fun v => ⟨?_, apply_L hT' v, apply_L ?_ v, apply_L ?_ v⟩⟩
    · rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add,
        L_sum hab hac hbc, map_one, one_apply_eq_self]
    · rw [← hT']
      congr 1
      ring
    · rw [← hT']
      congr 1
      ring
  · intro K _
    have hs : ∀ v : Fin 2 → K, shear K v = ![v 0 + v 1, v 1] := fun v => by
      ext i
      fin_cases i <;> simp [shear, dotProduct, Fin.sum_univ_two]
    refine ⟨fun x y => by simp [hs], ?_⟩
    have h0 : aeval (shear K) ((X - 1 : K[X]) ^ 2) = 0 := by
      refine LinearMap.ext fun v => ?_
      have h1 : aeval (shear K) ((X - 1 : K[X]) ^ 2) = (shear K - 1) * (shear K - 1) := by
        rw [map_pow, map_sub, aeval_X, map_one, pow_two]
      rw [h1, mul_apply_eq_comp]
      ext i
      fin_cases i <;> simp [hs, Matrix.vecHead, Matrix.vecTail]
    have hp : Prime (X - 1 : K[X]) := by simpa using prime_X_sub_C (1 : K)
    have hm : (X - 1 : K[X]).Monic := by simpa using monic_X_sub_C (1 : K)
    obtain ⟨i, hi, hass⟩ := (dvd_prime_pow hp 2).1 (minpoly.dvd K (shear K) h0)
    have hint : IsIntegral K (shear K) := ⟨_, hm.pow 2, by simpa [aeval_def] using h0⟩
    have heq := eq_of_monic_of_associated (minpoly.monic hint) (hm.pow i) hass
    have hz := minpoly.aeval K (shear K)
    rw [heq] at hz ⊢
    interval_cases i
    · exfalso
      have := congrFun (LinearMap.congr_fun hz ![0, 1]) 1
      simp at this
    · exfalso
      have := congrFun (LinearMap.congr_fun hz ![0, 1]) 0
      simp [hs] at this
    · rfl

end Arche.Developments.TwiceIsNothing.Claim3
