import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Similar matrices and equivalent relation matrices (mod.grid.similar)

`charmatrix A` is Mathlib's name for `t I - A` over `R[t]`.
-/

open Polynomial Matrix Module

namespace Arche.Lessons.Next.N9Grid.Similar

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P A P⁻¹ = B` for an invertible matrix `P` over the ring. -/
def IsSimilar (A B : Matrix ι ι R) : Prop :=
  ∃ P : (Matrix ι ι R)ˣ, P.val * A * P⁻¹.val = B

/-- `U A V = B` for invertible matrices `U` and `V` over the ring. -/
def IsEquivalent {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix ι κ R) : Prop :=
  ∃ (U : (Matrix ι ι R)ˣ) (V : (Matrix κ κ R)ˣ), U.val * A * V.val = B

/-- Our notation agrees with the prose: `charmatrix A = t I - A`. -/
lemma charmatrix_eq (A : Matrix ι ι R) :
    charmatrix A = (X : R[X]) • (1 : Matrix ι ι R[X]) - A.map C := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Step 1. If `P A P⁻¹ = B`, then `P (t I - A) P⁻¹ = t I - B`. -/
lemma step1 {A B : Matrix ι ι R} (h : IsSimilar A B) :
    IsEquivalent (charmatrix A) (charmatrix B) := by
  obtain ⟨P, rfl⟩ := h
  let f : Matrix ι ι R →+* Matrix ι ι R[X] := (C : R →+* R[X]).mapMatrix
  have hf : f P.val * f P⁻¹.val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨Units.map f.toMonoidHom P, Units.map f.toMonoidHom P⁻¹, ?_⟩
  change f P.val * charmatrix A * f P⁻¹.val = _
  rw [charmatrix_eq, charmatrix_eq]
  change f P.val * (_ - f A) * f P⁻¹.val = _ - f (P.val * A * P⁻¹.val)
  rw [map_mul, map_mul, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hf]

/-- The module `M_A`: the space `R^n`, on which `t` acts as `A`. -/
abbrev Mod (A : Matrix ι ι R) := AEval' A.mulVecLin

/-- The constant vector in `R[t]^n` with the entries of `v`. -/
noncomputable def const (v : ι → R) : ι → R[X] := fun i => C (v i)

/-- The map `φ : R[t]^n → M_A` that sends each unit vector to itself. -/
noncomputable def phi (A : Matrix ι ι R) : (ι → R[X]) →ₗ[R[X]] Mod A :=
  Fintype.linearCombination R[X] (fun i => AEval'.of A.mulVecLin (Pi.single i 1))

lemma phi_const (A : Matrix ι ι R) (v : ι → R) :
    phi A (const v) = AEval'.of A.mulVecLin v := by
  rw [phi, Fintype.linearCombination_apply]
  have h (i : ι) : (const v i) • AEval'.of A.mulVecLin (Pi.single i 1)
      = AEval'.of A.mulVecLin (v i • Pi.single i 1) := by
    rw [map_smul, const, ← Polynomial.algebraMap_eq, algebraMap_smul]
  simp_rw [h, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma X_pow_of (A : Matrix ι ι R) (k : ℕ) (v : ι → R) :
    (X : R[X]) ^ k • AEval'.of A.mulVecLin v
      = AEval'.of A.mulVecLin ((A ^ k) *ᵥ v) := by
  rw [AEval'.X_pow_smul_of, ← Matrix.mulVecLin_pow]
  rfl

/-- `φ (∑ t^i v_i) = ∑ A^i v_i`. -/
lemma phi_sum (A : Matrix ι ι R) (s : Finset ℕ) (v : ℕ → ι → R) :
    phi A (∑ k ∈ s, (X : R[X]) ^ k • const (v k))
      = AEval'.of A.mulVecLin (∑ k ∈ s, (A ^ k) *ᵥ v k) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, phi_const, X_pow_of]

omit [DecidableEq ι] in
/-- Each element of `R[t]^n` is a sum `∑ t^i v_i`. -/
lemma expand (w : ι → R[X]) :
    ∃ (s : Finset ℕ) (v : ℕ → ι → R), w = ∑ k ∈ s, (X : R[X]) ^ k • const (v k) := by
  refine ⟨Finset.range (Finset.univ.sup (fun i => (w i).natDegree) + 1),
    fun k i => (w i).coeff k, ?_⟩
  funext i
  rw [Finset.sum_apply, (w i).as_sum_range' _
    (Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (w i).natDegree) (Finset.mem_univ i)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, const, smul_eq_mul]
  rw [← C_mul_X_pow_eq_monomial, mul_comm]

lemma phi_surjective (A : Matrix ι ι R) : Function.Surjective (phi A) := fun m =>
  ⟨const ((AEval'.of A.mulVecLin).symm m), by rw [phi_const, LinearEquiv.apply_symm_apply]⟩

/-- `φ (A w) = A φ(w)`, that is `t φ(w)`, as the powers of `A` commute with `A`. -/
lemma phi_mulVec (A : Matrix ι ι R) (w : ι → R[X]) :
    phi A ((A.map C) *ᵥ w) = (X : R[X]) • phi A w := by
  obtain ⟨s, v, rfl⟩ := expand w
  have h (k : ℕ) : (A.map C) *ᵥ ((X : R[X]) ^ k • const (v k))
      = (X : R[X]) ^ k • const (A *ᵥ v k) := by
    rw [Matrix.mulVec_smul]
    congr 1
    funext i
    simp [const, Matrix.mulVec, dotProduct]
  rw [Matrix.mulVec_sum]
  simp_rw [h]
  rw [phi_sum, phi_sum, ← pow_one (X : R[X]), X_pow_of, pow_one, Matrix.mulVec_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ, ← pow_succ']

/-- Step 2. The kernel of `φ` is `(t I - A) R[t]^n`, so `M_A ≅ R[t]^n / (t I - A) R[t]^n`. -/
lemma step2 (A : Matrix ι ι R) :
    LinearMap.ker (phi A) = LinearMap.range (charmatrix A).mulVecLin := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    obtain ⟨s, v, rfl⟩ := expand w
    rw [phi_sum, LinearEquiv.map_eq_zero_iff] at hw
    -- `∑ t^i v_i = ∑ (t^i I - A^i) v_i`
    have key : ∑ k ∈ s, (X : R[X]) ^ k • const (v k)
        = ∑ k ∈ s, (((X : R[X]) • (1 : Matrix ι ι R[X])) ^ k - (A.map C) ^ k) *ᵥ const (v k) := by
      have z : ∑ k ∈ s, ((A.map C) ^ k) *ᵥ const (v k) = 0 := by
        have h (k : ℕ) : ((A.map C) ^ k) *ᵥ const (v k) = const ((A ^ k) *ᵥ v k) := by
          have : (A.map (C : R →+* R[X])) ^ k = (A ^ k).map C :=
            (map_pow (C : R →+* R[X]).mapMatrix A k).symm
          rw [this]
          funext i
          simp [const, Matrix.mulVec, dotProduct]
        simp_rw [h]
        funext i
        have := congrFun hw i
        simp only [Finset.sum_apply, Pi.zero_apply] at this
        simp only [Finset.sum_apply, const, Pi.zero_apply]
        rw [← map_sum, this, map_zero]
      simp_rw [Matrix.sub_mulVec, Finset.sum_sub_distrib]
      rw [z, sub_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [key]
    refine Submodule.sum_mem _ fun k _ => ?_
    have com : Commute ((X : R[X]) • (1 : Matrix ι ι R[X])) (A.map C) :=
      (Commute.one_left _).smul_left _
    rw [← com.mul_geom_sum₂, ← charmatrix_eq, ← Matrix.mulVec_mulVec]
    exact ⟨_, rfl⟩
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, charmatrix_eq, Matrix.sub_mulVec, map_sub,
      phi_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, sub_self]

/-- Step 2, the isomorphism. -/
noncomputable def presentation (A : Matrix ι ι R) :
    ((ι → R[X]) ⧸ LinearMap.range (charmatrix A).mulVecLin) ≃ₗ[R[X]] Mod A :=
  (Submodule.quotEquivOfEq _ _ (step2 A).symm).trans
    ((phi A).quotKerEquivOfSurjective (phi_surjective A))

/-- Step 3, first half. `w ↦ U w` carries the relations of `A` onto those of `B`. -/
lemma carry {A B : Matrix ι ι R} (U V : (Matrix ι ι R[X])ˣ)
    (h : U.val * charmatrix A * V.val = charmatrix B) :
    (LinearMap.range (charmatrix A).mulVecLin).map U.val.mulVecLin
      = LinearMap.range (charmatrix B).mulVecLin := by
  have hV : LinearMap.range V.val.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr fun w =>
    ⟨V⁻¹.val *ᵥ w, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec]⟩
  rw [← h, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, hV,
    Submodule.map_top, LinearMap.range_comp]

/-- Step 3. An isomorphism `M_A → M_B` is given by an invertible `P` with `P A = B P`. -/
lemma step3 {A B : Matrix ι ι R} (h : IsEquivalent (charmatrix A) (charmatrix B)) :
    IsSimilar A B := by
  obtain ⟨U, V, h⟩ := h
  let u : (ι → R[X]) ≃ₗ[R[X]] (ι → R[X]) :=
    LinearEquiv.ofLinearMap U.val.mulVecLin U⁻¹.val.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one])
  let e : Mod A ≃ₗ[R[X]] Mod B :=
    ((presentation A).symm.trans (Submodule.Quotient.equiv _ _ u (carry U V h))).trans
      (presentation B)
  let a := AEval'.of A.mulVecLin
  let b := AEval'.of B.mulVecLin
  let p : (ι → R) ≃ₗ[R] (ι → R) := (a.trans (e.restrictScalars R)).trans b.symm
  have hp (v : ι → R) : p (A *ᵥ v) = B *ᵥ p v := by
    apply b.injective
    have l : b (p (A *ᵥ v)) = e (a (A *ᵥ v)) := b.apply_symm_apply _
    have r : b (p v) = e (a v) := b.apply_symm_apply _
    have ha : a (A *ᵥ v) = (X : R[X]) • a v := by
      have := X_pow_of A 1 v
      rw [pow_one, pow_one] at this
      exact this.symm
    have hb : b (B *ᵥ p v) = (X : R[X]) • b (p v) := by
      have := X_pow_of B 1 (p v)
      rw [pow_one, pow_one] at this
      exact this.symm
    rw [l, hb, r, ha, map_smul]
  let P : (Matrix ι ι R)ˣ :=
    ⟨LinearMap.toMatrix' p.toLinearMap, LinearMap.toMatrix' p.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  have hP : P.val * A = B * P.val := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have q (v : ι → R) : P.val *ᵥ v = p v := LinearMap.toMatrix'_mulVec p.toLinearMap v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, q, q, hp]
  exact ⟨P, by rw [hP, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]⟩

/-- mod.grid.similar.proof. Over a commutative ring, `P A P⁻¹ = B` for an invertible `P` over `R`
if and only if `U (t I - A) V = t I - B` for invertible `U`, `V` over `R[t]`. -/
theorem similar (A B : Matrix ι ι R) :
    (∃ P : (Matrix ι ι R)ˣ, P.val * A * P⁻¹.val = B) ↔
      ∃ U V : (Matrix ι ι R[X])ˣ, U.val * ((X : R[X]) • (1 : Matrix ι ι R[X]) - A.map C) * V.val
        = (X : R[X]) • (1 : Matrix ι ι R[X]) - B.map C := by
  rw [← charmatrix_eq, ← charmatrix_eq]
  exact ⟨step1, step3⟩

end Arche.Lessons.Next.N9Grid.Similar
