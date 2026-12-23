import Arche.Lessons.SimpleAlgebras.Brauer
import Arche.Lessons.SimpleAlgebras.Conic
import Arche.Lessons.SimpleAlgebras.Shared2

/-! Products of quaternion algebras with a common first entry (`x.ring.simple-algebras.bilinear`).
`ℍ[K,a,b]` is Mathlib's algebra with the basis `1, i, j, k = ij` and `i² = a`, `j² = b`, `ij = -ji`. -/

namespace Arche.Lessons.SimpleAlgebras.Bilinear
universe u
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings Shared Shared2 DivisionPart
open scoped Quaternion

section Subalgebras
variable {K : Type*} [Field K] {a b c : K}

/-- The generator `i`. -/
def i : ℍ[K,a,b] := ⟨0,1,0,0⟩
/-- The generator `j`. -/
def j : ℍ[K,a,b] := ⟨0,0,1,0⟩

lemma ii : (i * i : ℍ[K,a,b]) = a • 1 := by ext <;> simp [i]
lemma jj : (j * j : ℍ[K,a,b]) = b • 1 := by ext <;> simp [j]
lemma ji : (j * i : ℍ[K,a,b]) = -(i * j) := by ext <;> simp [i, j]

local notation "P" => ℍ[K,a,b] ⊗[K] ℍ[K,a,c]

/-- Step 1. `I = i ⊗ 1` and `J = j ⊗ j'` satisfy `I² = a`, `J² = bc`, `IJ = -JI`. -/
def first : QuaternionAlgebra.Basis P a 0 (b*c) where
  i := i ⊗ₜ 1
  j := j ⊗ₜ j
  k := (i*j) ⊗ₜ j
  i_mul_i := by simp [ii, smul_tmul', Algebra.TensorProduct.one_def]
  j_mul_j := by
    simp [jj, smul_tmul', tmul_smul, smul_smul, mul_comm, Algebra.TensorProduct.one_def]
  i_mul_j := by simp
  j_mul_i := by simp [ji, neg_tmul]

/-- Step 1. `I' = 1 ⊗ j'` and `J' = i ⊗ i'` satisfy `I'² = c`, `J'² = a²`, `I'J' = -J'I'`. -/
def second : QuaternionAlgebra.Basis P c 0 (a^2) where
  i := 1 ⊗ₜ j
  j := i ⊗ₜ i
  k := i ⊗ₜ (j*i)
  i_mul_i := by simp [jj, tmul_smul, Algebra.TensorProduct.one_def]
  j_mul_j := by simp [ii, smul_tmul', tmul_smul, smul_smul, pow_two, Algebra.TensorProduct.one_def]
  i_mul_j := by simp
  j_mul_i := by simp [ji, tmul_neg]

/-- Elements that commute with the generators commute with the whole subalgebra. -/
lemma commuteLift {A : Type*} [Ring A] [Algebra K A] {p q r : K} (B : QuaternionAlgebra.Basis A p q r)
    {z : A} (hi : Commute B.i z) (hj : Commute B.j z) (x : ℍ[K,p,q,r]) : Commute (B.liftHom x) z := by
  have hk : Commute B.k z := B.i_mul_j ▸ hi.mul_left hj
  change Commute (B.lift x) z
  unfold QuaternionAlgebra.Basis.lift
  exact (((Algebra.commute_algebraMap_left x.re z).add_left (hi.smul_left _)).add_left (hj.smul_left _)).add_left
    (hk.smul_left _)

/-- Step 1. The two subalgebras commute; for `J` and `J'` both signs change. -/
lemma commute (x : ℍ[K,a,b*c]) (y : ℍ[K,c,a^2]) :
    Commute ((first (b := b) (c := c)).liftHom x) ((second (b := b)).liftHom y) := by
  have II : Commute (first (a := a) (b := b) (c := c)).i second.i := by
    simp [Commute, SemiconjBy, first, second]
  have IJ : Commute (first (a := a) (b := b) (c := c)).i second.j := by
    simp [Commute, SemiconjBy, first, second]
  have JI : Commute (first (a := a) (b := b) (c := c)).j second.i := by
    simp [Commute, SemiconjBy, first, second]
  have JJ : Commute (first (a := a) (b := b) (c := c)).j second.j := by
    simp [Commute, SemiconjBy, first, second, ji, neg_tmul, tmul_neg]
  exact commuteLift _ (commuteLift _ II.symm IJ.symm y).symm (commuteLift _ JI.symm JJ.symm y).symm x

/-- Step 2. `(a,bc)_K ⊗ (c,a²)_K ≅ (a,b)_K ⊗ (a,c)_K`, as the left side is simple and both dimensions are
`16`. -/
theorem product (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nonempty (ℍ[K,a,b*c] ⊗[K] ℍ[K,c,a^2] ≃ₐ[K] P) := by
  have := quaternionSimple h ha (mul_ne_zero hb hc)
  have := quaternionCentral (b := b*c) h ha
  have := quaternionSimple h hc (pow_ne_zero 2 ha)
  have : IsSimpleRing (ℍ[K,a,b*c] ⊗[K] ℍ[K,c,a^2]) := CentralTensor.simple
  exact ⟨.ofBijective (Algebra.TensorProduct.lift first.liftHom second.liftHom commute)
    (bijective _ (by simp only [finrank_tensorProduct, QuaternionAlgebra.finrank_eq_four]))⟩

/-- Step 2. `(p,q²)_K ≅ M₂(K)`, since `px² + q²y² = z²` has the solution `(0,1,q)`. -/
lemma squareSplits (h : (2:K) ≠ 0) {p q : K} (hp : p ≠ 0) (hq : q ≠ 0) :
    Nonempty (ℍ[K,p,q^2] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :=
  (Conic.conic h hp (pow_ne_zero 2 hq)).mpr ⟨0, 1, q, by simp, by ring⟩

/-- `(a,b)_K ⊗ (a,c)_K ≅ (a,bc)_K ⊗ M₂(K)`. -/
theorem tensor (h : (2:K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Nonempty (ℍ[K,a,b] ⊗[K] ℍ[K,a,c] ≃ₐ[K] ℍ[K,a,b*c] ⊗[K] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨e⟩ := product h ha hb hc
  obtain ⟨m⟩ := squareSplits h hc ha
  exact ⟨e.symm.trans (Algebra.TensorProduct.congr .refl m)⟩
end Subalgebras

variable {K : Type u} [Field K]

attribute [local instance] Brauer.group Brauer.tensorSimple Brauer.tensorCentral in
/-- `x.ring.simple-algebras.bilinear.solution`: `(a,b)_K ⊗ (a,c)_K ≅ (a,bc)_K ⊗ M₂(K)`, and
`[(a,b)_K]² = 1` in the Brauer group. -/
theorem bilinear (h : (2:K) ≠ 0) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ c : K, c ≠ 0 →
      Nonempty (ℍ[K,a,b] ⊗[K] ℍ[K,a,c] ≃ₐ[K] ℍ[K,a,b*c] ⊗[K] Matrix (Fin 2) (Fin 2) K)) ∧
    haveI := quaternionSimple h ha hb
    haveI := quaternionCentral (b := b) h ha
    Brauer.cls K ℍ[K,a,b] ^ 2 = 1 := by
  refine ⟨fun c hc => tensor h ha hb hc, ?_⟩
  have := quaternionSimple h ha hb
  have := quaternionCentral (b := b) h ha
  obtain ⟨e⟩ := tensor h ha hb hb
  obtain ⟨m⟩ := squareSplits h ha hb
  rw [pow_two]
  refine Brauer.cls_eq.mpr (.matrix (ι := Fin 2 × Fin 2) (e.trans ?_))
  rw [← pow_two]
  exact (Algebra.TensorProduct.congr m .refl).trans <|
    (Matrix.kroneckerTMulAlgEquiv (Fin 2) (Fin 2) K K K K).trans (Algebra.TensorProduct.lid K K).mapMatrix

end Arche.Lessons.SimpleAlgebras.Bilinear
