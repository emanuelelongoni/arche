import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Two integer matrices that are conjugate over `ℚ` and not over `ℤ` (lane n11-invertible). -/

namespace Arche.Lessons.Next.N11Invertible.OnlyWithFractions

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrix `A`, over any commutative ring. -/
def A (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, -5; 1, 0]

/-- The matrix `B`, over any commutative ring. -/
def B (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1, -3; 2, -1]

/-- The matrix with the columns `v` and `w`. -/
def cols (v w : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => ![v i, w i] j

/-- `f_g(v)` is the determinant of the matrix with the columns `v` and `gv`. -/
def f (g : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) : R := (cols v (g *ᵥ v)).det

/-! ### Part (a) -/

/-- The matrix that carries `e₁` to `e₁` and `Ae₁` to `Be₁`. -/
def P : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 2]

theorem P_e₁ : P *ᵥ ![1, 0] = ![1, 0] := by
  ext i; fin_cases i <;> simp [P]

theorem P_Ae₁ : P *ᵥ (A ℚ *ᵥ ![1, 0]) = B ℚ *ᵥ ![1, 0] := by
  ext i; fin_cases i <;> simp [P, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `PA` and `BP` agree on `e₁`, by the choice of `P`. -/
theorem on_e₁ : (P * A ℚ) *ᵥ ![1, 0] = (B ℚ * P) *ᵥ ![1, 0] := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, P_Ae₁, P_e₁]

/-- `PA` and `BP` both send `e₂` to `(-5, 0)`. -/
theorem on_e₂ : (P * A ℚ) *ᵥ ![0, 1] = ![-5, 0] ∧ (B ℚ * P) *ᵥ ![0, 1] = ![-5, 0] := by
  constructor <;> rw [← mulVec_mulVec] <;> ext i <;> fin_cases i <;> 
    norm_num [P, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem intertwines : P * A ℚ = B ℚ * P := by
  ext i j
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun on_e₁ i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (on_e₂.1.trans on_e₂.2.symm) i

theorem P_invertible : IsUnit P.det := by
  simp [P, det_fin_two]

theorem conjugate : P * A ℚ * P⁻¹ = B ℚ := by
  rw [intertwines, Matrix.mul_assoc, mul_nonsing_inv _ P_invertible, Matrix.mul_one]

/-! ### Part (b) -/

theorem f_A (x y : R) : f (A R) ![x, y] = x ^ 2 + 5 * y ^ 2 := by
  have h : A R *ᵥ ![x, y] = ![-5 * y, x] := by ext i; fin_cases i <;> simp [A, mul_comm]
  rw [f, h, det_fin_two]
  simp [cols]; ring

theorem f_B (x y : R) : f (B R) ![x, y] = 2 * x ^ 2 - 2 * x * y + 3 * y ^ 2 := by
  have h : B R *ᵥ ![x, y] = ![x - 3 * y, 2 * x - y] := by
    ext i; fin_cases i <;> simp [B] <;> ring
  rw [f, h, det_fin_two]
  simp [cols]; ring

/-- The matrix with the columns `Qv` and `Qw` is `Q` times the matrix with the columns `v`, `w`. -/
theorem cols_mul (Q : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
    cols (Q *ᵥ v) (Q *ᵥ w) = Q * cols v w := by
  ext i j
  fin_cases j <;> simp [cols, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem f_conj (Q g : Matrix (Fin 2) (Fin 2) R) (hQ : IsUnit Q.det) (v : Fin 2 → R) :
    f (Q * g * Q⁻¹) (Q *ᵥ v) = Q.det * f g v := by
  have h : (Q * g * Q⁻¹) *ᵥ (Q *ᵥ v) = Q *ᵥ (g *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  rw [f, h, cols_mul, det_mul, f]

/-! ### Part (c) -/

theorem twice_f_B (x y : ℤ) : 2 * f (B ℤ) ![x, y] = (2 * x - y) ^ 2 + 5 * y ^ 2 := by
  rw [f_B]; ring

/-- `f_B` takes neither the value `1` nor the value `-1` at an integer vector. -/
theorem f_B_ne (x y : ℤ) : f (B ℤ) ![x, y] ≠ 1 ∧ f (B ℤ) ![x, y] ≠ -1 := by
  have h := twice_f_B x y
  constructor <;> intro h1 <;> rw [h1] at h
  · by_cases hy : y = 0
    · subst hy
      have : 4 * (x * x) = 2 := by linarith [h, sq (2 * x - 0), sq x]
      omega
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * x - y)]
  · nlinarith [sq_nonneg (2 * x - y), sq_nonneg y]

theorem not_over_int : ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, IsUnit Q ∧ Q * A ℤ * Q⁻¹ = B ℤ := by
  rintro ⟨Q, hu, h⟩
  have hd : IsUnit Q.det := (isUnit_iff_isUnit_det Q).1 hu
  have key := f_conj Q (A ℤ) hd ![1, 0]
  rw [h, f_A] at key
  have hv : Q *ᵥ ![1, 0] = ![(Q *ᵥ ![1, 0]) 0, (Q *ᵥ ![1, 0]) 1] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at key
  obtain ⟨n1, n2⟩ := f_B_ne ((Q *ᵥ ![1, 0]) 0) ((Q *ᵥ ![1, 0]) 1)
  rcases Int.isUnit_iff.1 hd with d | d <;> rw [d] at key
  · exact n1 (by rw [key]; norm_num)
  · exact n2 (by rw [key]; norm_num)

/-- Part (c) in the words of the problem: no rational matrix `Q` that has integer entries, and whose
inverse has integer entries, conjugates `A` to `B`. -/
theorem not_with_integers : ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℚ, IsUnit Q ∧
    (∀ i j, ∃ z : ℤ, Q i j = z) ∧ (∀ i j, ∃ z : ℤ, Q⁻¹ i j = z) ∧ Q * A ℚ * Q⁻¹ = B ℚ := by
  rintro ⟨Q, hu, hQ, hQ', h⟩
  choose q hq using hQ
  choose r hr using hQ'
  let φ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ := (Int.castRingHom ℚ).mapMatrix
  have inj : Function.Injective φ := Matrix.map_injective Int.cast_injective
  have e1 : φ (Matrix.of q) = Q := by ext i j; exact (hq i j).symm
  have e2 : φ (Matrix.of r) = Q⁻¹ := by ext i j; exact (hr i j).symm
  have eA : φ (A ℤ) = A ℚ := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ, A]
  have eB : φ (B ℤ) = B ℚ := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ, B]
  have hqr : Matrix.of q * Matrix.of r = 1 := inj (by
    rw [map_mul, e1, e2, map_one, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).1 hu)])
  refine not_over_int ⟨Matrix.of q, IsUnit.of_mul_eq_one _ hqr, ?_⟩
  rw [inv_eq_right_inv hqr]
  exact inj (by rw [map_mul, map_mul, e1, e2, eA, eB, h])

/-- Certifies `x.grp.invertible.only-with-fractions.solution`: parts (a), (b) and (c). -/
theorem solution :
    (IsUnit P ∧ P * A ℚ * P⁻¹ = B ℚ) ∧
    ((∀ x y : R, f (A R) ![x, y] = x ^ 2 + 5 * y ^ 2) ∧
      (∀ x y : R, f (B R) ![x, y] = 2 * x ^ 2 - 2 * x * y + 3 * y ^ 2) ∧
      ∀ Q g : Matrix (Fin 2) (Fin 2) R, IsUnit Q → ∀ v,
        f (Q * g * Q⁻¹) (Q *ᵥ v) = Q.det * f g v) ∧
    ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℚ, IsUnit Q ∧
      (∀ i j, ∃ z : ℤ, Q i j = z) ∧ (∀ i j, ∃ z : ℤ, Q⁻¹ i j = z) ∧ Q * A ℚ * Q⁻¹ = B ℚ :=
  ⟨⟨(isUnit_iff_isUnit_det P).2 P_invertible, conjugate⟩,
    ⟨f_A, f_B, fun Q g hQ v => f_conj Q g ((isUnit_iff_isUnit_det Q).1 hQ) v⟩, not_with_integers⟩

end Arche.Lessons.Next.N11Invertible.OnlyWithFractions
