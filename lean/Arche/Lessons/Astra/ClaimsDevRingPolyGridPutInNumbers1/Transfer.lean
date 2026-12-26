import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Transfer

open MvPolynomial Matrix

private theorem transfer {σ : Type*} (p q : MvPolynomial σ ℤ)
    (h : ∀ x : σ → ℤ, eval x p = eval x q) (R : Type*) [CommRing R] (x : σ → R) :
    eval₂Hom (Int.castRingHom R) x p = eval₂Hom (Int.castRingHom R) x q :=
  congrArg (eval₂Hom (Int.castRingHom R) x) (MvPolynomial.funext h)

/-- The two matrices use disjoint families of indeterminates. -/
private theorem det_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ∀ A B : Matrix ι ι ℤ, (A * B).det = A.det * B.det)
    {R : Type*} [CommRing R] (A B : Matrix ι ι R) :
    (A * B).det = A.det * B.det := by
  let U : Matrix ι ι (MvPolynomial (Bool × ι × ι) ℤ) := of fun i j => X (false, i, j)
  let V : Matrix ι ι (MvPolynomial (Bool × ι × ι) ℤ) := of fun i j => X (true, i, j)
  have he (x : Bool × ι × ι → ℤ) : eval x (U * V).det = eval x (U.det * V.det) := by
    rw [RingHom.map_det, map_mul, map_mul, RingHom.map_det, RingHom.map_det]
    exact h _ _
  let x : Bool × ι × ι → R := fun (b, i, j) => if b then B i j else A i j
  let φ := eval₂Hom (Int.castRingHom R) x
  have hu : φ.mapMatrix U = A := by
    ext i j
    exact eval₂Hom_X' _ x (false, i, j)
  have hv : φ.mapMatrix V = B := by
    ext i j
    exact eval₂Hom_X' _ x (true, i, j)
  have ht : φ (U * V).det = φ (U.det * V.det) := transfer _ _ he R x
  rw [RingHom.map_det, map_mul, map_mul, RingHom.map_det, RingHom.map_det, hu, hv] at ht
  exact ht

theorem m5 :
    (∀ (σ : Type*) (p q : MvPolynomial σ ℤ), (∀ x, eval x p = eval x q) →
      p = q ∧ ∀ (R : Type*) [CommRing R] (x : σ → R),
        eval₂Hom (Int.castRingHom R) x p = eval₂Hom (Int.castRingHom R) x q) ∧
    (∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
      (∀ A B : Matrix ι ι ℤ, (A * B).det = A.det * B.det) →
      ∀ (R : Type*) [CommRing R] (A B : Matrix ι ι R), (A * B).det = A.det * B.det) ∧
    (∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R]
      (A B : Matrix ι ι R), (A * B).det = A.det * B.det) :=
  ⟨fun _ p q h => ⟨MvPolynomial.funext h, transfer p q h⟩,
   fun _ _ _ h _ _ A B => det_transfer h A B,
   fun _ _ _ _ _ A B => det_transfer Matrix.det_mul A B⟩

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers1.Transfer
