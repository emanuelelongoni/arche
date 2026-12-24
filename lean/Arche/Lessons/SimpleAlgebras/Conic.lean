import Arche.Lessons.Quaternions.General
import Arche.Lessons.QuadraticForms.Shared

/-! Quaternion algebras and conics (`ring.simple-algebras.conic`). `ℍ[K,a,b]` is Mathlib's algebra with
the basis `1, i, j, ij` and `i² = a`, `j² = b`, `ij = -ji`; `Solvable a b` says that `z² = ax² + by²` has a
solution other than `(0,0,0)`. -/

namespace Arche.Lessons.SimpleAlgebras.Conic
open Arche.Lessons.Quaternions.General Arche.Lessons.QuadraticForms.Shared
open scoped Quaternion
variable {K : Type*} [Field K] {a b : K}

/-- Step 1. A solution `(x,y,z)` gives the element `z + xi + yj` of norm zero. -/
lemma pointToMatrix (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (s : Solvable a b) :
    Nonempty (ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨x,y,z,ne,e⟩ := s
  refine (general h ha hb).2.2.mp ⟨⟨z,x,y,0⟩, fun q => ne ?_, ?_⟩
  · have h1 := congrArg QuaternionAlgebra.re q
    have h2 := congrArg QuaternionAlgebra.imI q
    have h3 := congrArg QuaternionAlgebra.imJ q
    simp_all
  · simp only [N]
    linear_combination e

/-- Step 2. An element with square zero gives a solution. -/
lemma matrixToPoint (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) : Solvable a b := by
  -- There is `q ≠ 0` with `q² = 0`.
  obtain ⟨q,hq,sq⟩ : ∃ q : ℍ[K,a,b], q ≠ 0 ∧ q*q = 0 := by
    refine ⟨e.symm (Matrix.single 0 1 1), ?_, ?_⟩
    · rw [ne_eq, map_eq_zero_iff _ e.symm.injective]
      intro m
      simpa using congrFun (congrFun m 0) 1
    · rw [← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ (by decide), map_zero]
  obtain ⟨t,y,z,w⟩ := q
  let q₀ : ℍ[K,a,b] := ⟨0,y,z,w⟩
  let s := a*y^2 + b*z^2 - a*b*w^2
  have split : (⟨t,y,z,w⟩ : ℍ[K,a,b]) = algebraMap K _ t + q₀ := by
    ext <;> simp [q₀, QuaternionAlgebra.algebraMap_eq]
  have square : q₀*q₀ = algebraMap K _ s := by
    ext <;> simp [q₀, s, QuaternionAlgebra.algebraMap_eq] <;> ring
  -- `0 = q² = t² + s + 2 t q₀`.
  have expand : algebraMap K _ (t^2+s) + (2*t) • q₀ = 0 := by
    rw [← sq, split, add_mul, mul_add, mul_add, square, ← Algebra.commutes t q₀, ← Algebra.smul_def t q₀,
      ← map_mul, map_add, mul_smul, two_smul, pow_two]
    abel
  have t0 : t = 0 := by
    by_contra ht
    -- `q₀` lies in `K`, so `q₀ = 0` and `t² = 0`.
    have h2 : 2*t ≠ 0 := mul_ne_zero h ht
    have hy : y = 0 := by simpa [q₀, QuaternionAlgebra.algebraMap_eq, h2] using congrArg QuaternionAlgebra.imI expand
    have hz : z = 0 := by simpa [q₀, QuaternionAlgebra.algebraMap_eq, h2] using congrArg QuaternionAlgebra.imJ expand
    have hw : w = 0 := by simpa [q₀, QuaternionAlgebra.algebraMap_eq, h2] using congrArg QuaternionAlgebra.imK expand
    have r := congrArg QuaternionAlgebra.re expand
    simp [q₀, s, QuaternionAlgebra.algebraMap_eq, hy, hz, hw, ht] at r
  subst t
  have s0 : s = 0 := by
    simpa [q₀, QuaternionAlgebra.algebraMap_eq] using congrArg QuaternionAlgebra.re expand
  -- Multiply `abw² = ay² + bz²` by `ab`.
  refine ⟨b*z, a*y, a*b*w, fun u => hq ?_, by linear_combination (-(a*b)) * s0⟩
  simp only [Prod.mk.injEq, mul_eq_zero, ha, hb, false_or] at u
  obtain ⟨rfl,rfl,rfl⟩ := u
  rfl

/-- `ring.simple-algebras.conic.proof`: `(a,b)_K ≅ M₂(K)` exactly if `ax² + by² = z²` has a solution
`(x,y,z) ≠ (0,0,0)`. -/
theorem conic (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (ℍ[K,a,b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) ↔
      ∃ x y z : K, (x,y,z) ≠ (0,0,0) ∧ a*x^2 + b*y^2 = z^2 :=
  ⟨fun ⟨e⟩ => (matrixToPoint h ha hb e).imp fun _ => .imp fun _ => .imp fun _ => .imp_right Eq.symm,
    fun ⟨x,y,z,ne,e⟩ => pointToMatrix h ha hb ⟨x,y,z,ne,e.symm⟩⟩

end Arche.Lessons.SimpleAlgebras.Conic
