import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Arche.Lessons.ModulesPid.RationalForm

/-! Every square matrix is self-adjoint for a nondegenerate symmetric form. -/

namespace Arche.Lessons.LinearSecond.Transpose
open Polynomial Matrix Arche.Lessons.ModulesPid.RationalForm
noncomputable section
variable {K : Type*} [Field K]

/-! ### Step 1. One cyclic block -/

/-- The coefficient of `x^(d-1)` in the representative of degree less than `d`. -/
def top {f : K[X]} (h : f.Monic) : AdjoinRoot f →ₗ[K] K :=
  (lcoeff K (f.natDegree - 1)).comp (AdjoinRoot.modByMonicHom h)

lemma top_mk {f : K[X]} (h : f.Monic) (p : K[X]) (hp : p.degree < f.degree) :
    top h (AdjoinRoot.mk f p) = p.coeff (f.natDegree - 1) := by
  simp only [top, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  rw [(modByMonic_eq_self_iff h).mpr hp]

/-- The form `b(g,h) = top(gh)` on the cyclic space `K[x]/(f)`. -/
def cyc {f : K[X]} (h : f.Monic) (x y : AdjoinRoot f) : K := top h (x * y)

lemma cyc_symm {f : K[X]} (h : f.Monic) (x y : AdjoinRoot f) : cyc h x y = cyc h y x := by
  rw [cyc, cyc, mul_comm]

lemma cyc_self_adjoint {f : K[X]} (h : f.Monic) (x y : AdjoinRoot f) :
    cyc h (AdjoinRoot.root f * x) y = cyc h x (AdjoinRoot.root f * y) := by
  rw [cyc, cyc, mul_left_comm, mul_assoc]

/-- A nonzero class of degree `e` is detected by `x^(d-1-e)`. -/
lemma cyc_nondegenerate {f : K[X]} (h : f.Monic) (x : AdjoinRoot f)
    (hx : x ≠ 0) : ∃ y, cyc h x y ≠ 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  let g := p %ₘ f
  have hg : AdjoinRoot.mk f p = AdjoinRoot.mk f g := by
    refine AdjoinRoot.mk_eq_mk.mpr ⟨p /ₘ f, ?_⟩
    linear_combination (-1 : K[X]) * modByMonic_add_div p f
  have low : g.degree < f.degree := degree_modByMonic_lt p h
  have g0 : g ≠ 0 := by
    intro z
    exact hx (by rw [hg, z, map_zero])
  have nat : g.natDegree < f.natDegree := natDegree_lt_natDegree g0 low
  refine ⟨AdjoinRoot.mk f (X ^ (f.natDegree - 1 - g.natDegree)), ?_⟩
  have small : (g * X ^ (f.natDegree - 1 - g.natDegree)).degree < f.degree := by
    apply degree_lt_degree
    rw [natDegree_mul_X_pow _ g0]
    omega
  rw [cyc, hg, ← map_mul, top_mk h _ small]
  have e : f.natDegree - 1 = g.natDegree + (f.natDegree - 1 - g.natDegree) := by omega
  conv_lhs => rw [e]
  rw [Nat.add_sub_cancel_left, coeff_mul_X_pow]
  exact leadingCoeff_ne_zero.mpr g0

/-! ### Step 2. Several blocks -/

/-- The orthogonal sum of the forms on the cyclic parts. -/
def total (s : Factors K) : LinearMap.BilinForm K (Pieces s) :=
  LinearMap.mk₂ K (fun x y => ∑ i, cyc (s.monic i) (x i) (y i))
    (by intros; simp [cyc, add_mul, Finset.sum_add_distrib])
    (by intros; simp [cyc, Finset.mul_sum])
    (by intros; simp [cyc, mul_add, Finset.sum_add_distrib])
    (by intros; simp [cyc, Finset.mul_sum])

lemma total_apply (s : Factors K) (x y : Pieces s) :
    total s x y = ∑ i, cyc (s.monic i) (x i) (y i) := rfl

lemma total_nondegenerate (s : Factors K) (x : Pieces s) (hx : x ≠ 0) :
    ∃ y, total s x y ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨z, hz⟩ := cyc_nondegenerate (s.monic i) (x i) hi
  refine ⟨Pi.single i z, ?_⟩
  rw [total_apply, Finset.sum_eq_single i]
  · simpa using hz
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne, cyc]
  · simp

variable {n : ℕ}

/-- Part (a): the matrix of the form for which `A` is self-adjoint. -/
theorem selfAdjoint (A : Matrix (Fin n) (Fin n) K) :
    ∃ S : Matrix (Fin n) (Fin n) K, IsUnit S ∧ Sᵀ = S ∧ S * A = Aᵀ * S := by
  obtain ⟨s, sim, _⟩ := form A
  obtain ⟨E, hE⟩ := (toBlocks A s).mpr sim
  let b : LinearMap.BilinForm K (Fin n → K) :=
    (total s).compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have hb (v w) : b v w = total s (E.symm v) (E.symm w) := rfl
  have symm (v w) : b v w = b w v := by
    simp only [hb, total_apply, cyc_symm]
  have move (v) : E.symm (A *ᵥ v) = act s (E.symm v) := by
    rw [LinearEquiv.symm_apply_eq, ← hE, LinearEquiv.apply_symm_apply]
  have adj (v w) : b (A *ᵥ v) w = b v (A *ᵥ w) := by
    simp only [hb, move, total_apply, act, cyc_self_adjoint]
  let S : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => b (Pi.single i 1) (Pi.single j 1)
  have val (v w : Fin n → K) : v ⬝ᵥ S *ᵥ w = b v w := by
    conv_rhs => rw [← Finset.univ_sum_single v, ← Finset.univ_sum_single w]
    have one (u : Fin n → K) (i : Fin n) :
        (Pi.single i (u i) : Fin n → K) = u i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [one, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, mulVec, S, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨S, ?_, ?_, ?_⟩
  · -- the form is nondegenerate, so `S` has no kernel
    refine Matrix.mulVec_injective_iff_isUnit.mp ?_
    apply (injective_iff_map_eq_zero (Matrix.mulVecLin S)).mpr
    intro w hw
    by_contra ne
    obtain ⟨y, hy⟩ := total_nondegenerate s (E.symm w)
      (fun z => ne (E.symm.map_eq_zero_iff.mp z))
    apply hy
    have e := val (E y) w
    rw [show S *ᵥ w = 0 from hw, dotProduct_zero, symm, hb, E.symm_apply_apply] at e
    exact e.symm
  · ext i j
    exact symm _ _
  · apply Matrix.ext_of_mulVec_single
    intro j
    apply _root_.dotProduct_eq
    intro v
    rw [dotProduct_comm, dotProduct_comm _ v, ← mulVec_mulVec, val, ← adj, ← mulVec_mulVec,
      dotProduct_mulVec v, vecMul_transpose, val]

/-! ### Step 3. Two symmetric factors -/

/-- lin.second.transpose.proof. (a) An invertible symmetric `S` has `SA = AᵀS`, and it carries
`A` to its transpose. (b) `A` is a product of two symmetric matrices, the first invertible. -/
theorem transpose (A : Matrix (Fin n) (Fin n) K) :
    (∃ S : Matrix (Fin n) (Fin n) K, IsUnit S ∧ S.IsSymm ∧ S * A = Aᵀ * S ∧ S * A * S⁻¹ = Aᵀ) ∧
    ∃ S₁ S₂ : Matrix (Fin n) (Fin n) K, IsUnit S₁ ∧ S₁.IsSymm ∧ S₂.IsSymm ∧ A = S₁ * S₂ := by
  obtain ⟨S, hu, hs, e⟩ := selfAdjoint A
  have hd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hu
  refine ⟨⟨S, hu, hs, e, ?_⟩, S⁻¹, S * A, ?_, ?_, ?_, ?_⟩
  · rw [e, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  · exact (Matrix.isUnit_nonsing_inv_iff).mpr hu
  · exact (Matrix.transpose_nonsing_inv S).trans (by rw [hs])
  · exact (Matrix.transpose_mul S A).trans (by rw [hs, ← e])
  · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]

end
end Arche.Lessons.LinearSecond.Transpose
