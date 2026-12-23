import Arche.Lessons.SimpleAlgebras.Brauer
import Arche.Lessons.NoncommutativeRings.Quaternions

/-! `ring.simple-algebras.false-division`: the tensor product of two division algebras with the centre `K`
need not be a division algebra, as `ℍ ⊗ ℍ ≅ M₄(ℝ)` shows; it is one if the dimensions are coprime. -/

namespace Arche.Lessons.SimpleAlgebras.FalseDivision
open TensorProduct Module MulOpposite
open Arche.Lessons.NoncommutativeRings Shared DivisionPart Arche.Lessons.SimpleAlgebras.Brauer
open scoped Quaternion

/-- The claim to be refuted. -/
def Claim : Prop := ∀ (K D E : Type) [Field K] [DivisionRing D] [DivisionRing E] [Algebra K D]
  [Algebra K E] [FiniteDimensional K D] [FiniteDimensional K E] [Algebra.IsCentral K D]
  [Algebra.IsCentral K E], IsDivision (D ⊗[K] E)

local instance : Algebra.IsCentral ℝ ℍ := Quaternions.realCenter

/-- `q ↦ q̄` is an isomorphism from `ℍ` to `ℍᵒᵖ`. -/
noncomputable def bar : ℍ ≃ₐ[ℝ] ℍᵐᵒᵖ :=
  .ofBijective Quaternions.bar (starRingEquiv : ℍ ≃+* ℍᵐᵒᵖ).bijective

/-- `ℍ ⊗ ℍ ≅ ℍ ⊗ ℍᵒᵖ ≅ M₄(ℝ)`. -/
theorem matrices : Nonempty (ℍ ⊗[ℝ] ℍ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ) := by
  obtain ⟨e⟩ := sandwichMatrix ℝ ℍ
  rw [Quaternion.finrank_eq_four] at e
  exact ⟨(Algebra.TensorProduct.congr .refl bar).trans e⟩

/-- The quaternion `i`. -/
def i : ℍ := ⟨0,1,0,0⟩

lemma i_sq : i*i = -1 := by ext <;> simp [i]

/-- `(i ⊗ i)² = 1`. -/
lemma square : (i ⊗ₜ[ℝ] i) * (i ⊗ₜ[ℝ] i) = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, i_sq, neg_tmul, tmul_neg, neg_neg]; rfl

/-- `(i ⊗ i - 1)(i ⊗ i + 1) = 0`, and both factors are not `0`: on `ℍ` the element `i ⊗ i` acts by
`x ↦ i x ī`, which fixes `1` and sends `j` to `-j`. -/
theorem zeroDivisors : (i ⊗ₜ[ℝ] i - 1) * (i ⊗ₜ[ℝ] i + 1) = 0 ∧
    i ⊗ₜ[ℝ] i - 1 ≠ 0 ∧ i ⊗ₜ[ℝ] i + 1 ≠ 0 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [sub_mul, mul_add, square, one_mul, mul_one]; abel
  · have e := LinearMap.congr_fun (congrArg Quaternions.action h) (⟨0,0,1,0⟩ : ℍ)
    rw [map_sub, map_one Quaternions.action, LinearMap.sub_apply, Quaternions.formula, map_zero] at e
    have := congrArg QuaternionAlgebra.imJ e
    norm_num [i] at this
  · have e := LinearMap.congr_fun (congrArg Quaternions.action h) (1 : ℍ)
    rw [map_add, map_one Quaternions.action, LinearMap.add_apply, Quaternions.formula, map_zero] at e
    have := congrArg QuaternionAlgebra.re e
    norm_num [i] at this

section Coprime
universe u
variable {K : Type u} {D E : Type u} [Field K] [Ring D] [Ring E] [Algebra K D] [Algebra K E]
  [FiniteDimensional K D] [FiniteDimensional K E] [Algebra.IsCentral K D] [Algebra.IsCentral K E]
  [IsSimpleRing D]

omit [Algebra.IsCentral K E] in
/-- If `D ⊗ E ≅ M_r(F)` with division algebras `E` and `F`, then `r` divides the dimension `d` of `D`:
from `Dᵒᵖ ⊗ F ≅ M_s(E')` follows `M_d(E) ≅ Dᵒᵖ ⊗ D ⊗ E ≅ M_{rs}(E')`, so `E ≅ E'` and `d = rs`. -/
lemma size_dvd (hE : IsDivision E) {F : Type u} [DivisionRing F] [Algebra K F] [FiniteDimensional K F]
    {r : ℕ} [NeZero r] (e : D ⊗[K] E ≃ₐ[K] Matrix (Fin r) (Fin r) F) : r ∣ finrank K D := by
  have := hE.1
  have : IsSimpleRing (Dᵐᵒᵖ ⊗[K] F) := CentralTensor.simple
  obtain ⟨s,_,E',_,_,_,_,⟨g⟩⟩ := exists_division (K := K) (A := Dᵐᵒᵖ ⊗[K] F)
  obtain ⟨w⟩ := sandwichMatrix K D
  have : NeZero (finrank K D) := ⟨(finrank_pos (R := K) (M := D)).ne'⟩
  let left : Matrix (Fin (finrank K D)) (Fin (finrank K D)) E ≃ₐ[K] Dᵐᵒᵖ ⊗[K] (D ⊗[K] E) :=
    (matrixEquivTensor (Fin (finrank K D)) K E).trans <| (Algebra.TensorProduct.comm K _ _).trans <|
      (Algebra.TensorProduct.congr (w.symm.trans (Algebra.TensorProduct.comm K _ _)) .refl).trans <|
      Algebra.TensorProduct.assoc K K K Dᵐᵒᵖ D E
  let right : Dᵐᵒᵖ ⊗[K] (D ⊗[K] E) ≃ₐ[K] Matrix (Fin r × Fin s) (Fin r × Fin s) E' :=
    (Algebra.TensorProduct.congr .refl (e.trans (matrixEquivTensor (Fin r) K F))).trans <|
      (Algebra.TensorProduct.assoc K K K Dᵐᵒᵖ F (Matrix (Fin r) (Fin r) K)).symm.trans <|
      (matrixEquivTensor (Fin r) K (Dᵐᵒᵖ ⊗[K] F)).symm.trans <| g.mapMatrix.trans <|
      Matrix.compAlgEquiv (Fin r) (Fin s) E' K
  let f := left.trans right
  obtain ⟨c⟩ := unique hE (.ofDivisionRing E') f
  have dim := f.toLinearEquiv.finrank_eq
  rw [finrank_matrix, finrank_matrix, c.toLinearEquiv.finrank_eq, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at dim
  have dim' := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := K) (M := E')) dim
  exact ⟨s, Nat.mul_self_inj.mp dim'⟩

/-- "What is true": if the dimensions of `D` and `E` have no common factor, `D ⊗ E` is a division
algebra. -/
theorem coprime (hD : IsDivision D) (hE : IsDivision E) (h : (finrank K D).Coprime (finrank K E)) :
    IsDivision (D ⊗[K] E) := by
  have := hE.simple
  have : IsSimpleRing (D ⊗[K] E) := CentralTensor.simple
  obtain ⟨r,_,F,_,_,_,_,⟨e⟩⟩ := exists_division (K := K) (A := D ⊗[K] E)
  have h1 := size_dvd hE e
  have h2 := size_dvd hD ((Algebra.TensorProduct.comm K E D).trans e)
  obtain rfl : r = 1 := Nat.dvd_one.mp (h ▸ Nat.dvd_gcd h1 h2)
  exact (IsDivision.ofDivisionRing F).equiv
    (e.trans (Matrix.uniqueAlgEquiv (m := Fin 1))).symm.toRingEquiv
end Coprime

/-- `ring.simple-algebras.false-division.witness`. -/
theorem witness : ¬ Claim ∧
    Nonempty (ℍ ⊗[ℝ] ℍ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ) ∧
    ((i ⊗ₜ[ℝ] i) * (i ⊗ₜ[ℝ] i) = 1 ∧ (i ⊗ₜ[ℝ] i - 1) * (i ⊗ₜ[ℝ] i + 1) = 0 ∧
      i ⊗ₜ[ℝ] i - 1 ≠ 0 ∧ i ⊗ₜ[ℝ] i + 1 ≠ 0) := by
  refine ⟨fun claim => ?_, matrices, square, zeroDivisors⟩
  have := ((claim ℝ ℍ ℍ).2 _ zeroDivisors.2.1).mul_right_eq_zero.mp zeroDivisors.1
  exact zeroDivisors.2.2 this

/-- "What is true": the tensor product is central simple, and a division algebra if the dimensions have no
common factor. -/
theorem whatIsTrue {K : Type u} {D E : Type u} [Field K] [DivisionRing D] [DivisionRing E] [Algebra K D]
    [Algebra K E] [FiniteDimensional K D] [FiniteDimensional K E] [Algebra.IsCentral K D]
    [Algebra.IsCentral K E] : IsSimpleRing (D ⊗[K] E) ∧ Algebra.IsCentral K (D ⊗[K] E) ∧
      ((finrank K D).Coprime (finrank K E) → IsDivision (D ⊗[K] E)) :=
  ⟨CentralTensor.simple, CentralTensor.central, coprime (.ofDivisionRing D) (.ofDivisionRing E)⟩

end Arche.Lessons.SimpleAlgebras.FalseDivision
