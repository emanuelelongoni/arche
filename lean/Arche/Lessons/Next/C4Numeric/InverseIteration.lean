import Arche.Lessons.Approximation.PowerIteration
import Arche.Lessons.Spectral.Schur

/-!
Finding the eigenvalue next to a guess (`lin.numeric.inverse-iteration`). The step 1 of the text
computes the eigenvalues of `B = (A - μ I)⁻¹` with their multiplicities, in a basis in which `A` is
upper triangular. The step 2 applies `ana.approx.power-iteration` to `B`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.InverseIteration

open Module Filter Topology Matrix
open scoped LinearAlgebra.Projectivization

section Triangular

variable {m : ℕ}

/-- The characteristic polynomial of an upper triangular matrix has the diagonal as zeros. -/
lemma roots_upper {M : Matrix (Fin m) (Fin m) ℂ} (h : M.IsUpperTriangular) :
    M.charpoly.roots = Finset.univ.val.map fun i => M i i := by
  rw [charpoly_of_isUpperTriangular M h]
  have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => M i i)
  rwa [Multiset.map_map] at this

/-- The inverse of an upper triangular matrix is upper triangular with the inverse diagonal. -/
lemma inverse_upper {U N : Matrix (Fin m) (Fin m) ℂ} (h : U.IsUpperTriangular) (e : U * N = 1) :
    N.IsUpperTriangular ∧ ∀ i, N i i = (U i i)⁻¹ := by
  have : Invertible U := invertibleOfRightInverse U N e
  have hN : N.IsUpperTriangular := by
    rw [← inv_eq_right_inv e]
    exact blockTriangular_inv_of_blockTriangular h
  refine ⟨hN, fun i => ?_⟩
  have d := congrFun (congrFun e i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, one_apply_eq] at d
  · exact eq_inv_of_mul_eq_one_right d
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with lt | gt
    · rw [h (show id k < id i from lt), zero_mul]
    · rw [hN (show id i < id k from gt), mul_zero]
  · simp

/-- Step 1: the zeros of the characteristic polynomial of `B`, with multiplicities, are the numbers
`1 / (λᵢ - μ)`. -/
lemma roots_inverse {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} (e : (A - μ • 1) * B = 1) :
    B.charpoly.roots = A.charpoly.roots.map fun z => (z - μ)⁻¹ := by
  -- a basis in which `A` is upper triangular
  obtain ⟨b, hb⟩ := Spectral.Schur.schur (V := EuclideanSpace ℂ (Fin n)) (toEuclideanLin A)
  let s := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let φ (M : Matrix (Fin n) (Fin n) ℂ) := LinearMap.toMatrix b.toBasis b.toBasis (toLin s s M)
  have lin (M : Matrix (Fin n) (Fin n) ℂ) : toEuclideanLin M = toLin s s M := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
  have ch (M : Matrix (Fin n) (Fin n) ℂ) : (φ M).charpoly = M.charpoly := by
    rw [LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix (toLin s s M) s,
      LinearMap.toMatrix_toLin]
  have up : (φ A).IsUpperTriangular := fun i j h => by
    have := hb i j h
    rwa [lin] at this
  have pr : (φ A - μ • 1) * φ B = 1 := by
    have h1 : φ (A - μ • 1) = φ A - μ • 1 := by
      simp only [φ, map_sub, map_smul, toLin_one, LinearMap.toMatrix_id]
    rw [← h1, ← LinearMap.toMatrix_mul, Module.End.mul_eq_comp, ← toLin_mul s s s, e, toLin_one,
      LinearMap.toMatrix_id]
  have upμ : (φ A - μ • 1).IsUpperTriangular := by
    intro i j h
    have ne : i ≠ j := fun q => by subst q; exact lt_irrefl _ h
    rw [Matrix.sub_apply, up h, Matrix.smul_apply, Matrix.one_apply_ne ne, smul_zero, sub_zero]
  obtain ⟨upB, diag⟩ := inverse_upper upμ pr
  rw [← ch A, ← ch B, roots_upper up, roots_upper upB, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [diag i]

end Triangular

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {μ l : ℂ}

/-- Step 1: `B - ν I = -ν (A - λ I) B`, and so the images are equal. -/
lemma image {B : Matrix (Fin n) (Fin n) ℂ} (e : (A - μ • 1) * B = 1) (ne : l - μ ≠ 0) :
    LinearMap.range (B - (l - μ)⁻¹ • 1).mulVecLin = LinearMap.range (A - l • 1).mulVecLin := by
  have key : B - (l - μ)⁻¹ • 1 = -(l - μ)⁻¹ • ((A - l • 1) * B) := by
    have : A - l • (1 : Matrix (Fin n) (Fin n) ℂ) = (A - μ • 1) - (l - μ) • 1 := by
      rw [sub_smul]; abel
    rw [this, Matrix.sub_mul, e, smul_mul_assoc, Matrix.one_mul, smul_sub, smul_smul,
      neg_mul, inv_mul_cancel₀ ne, neg_smul, neg_smul, one_smul]
    abel
  have e' : B * (A - μ • 1) = 1 := mul_eq_one_comm.mp e
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨-(l - μ)⁻¹ • (B *ᵥ x), ?_⟩
    simp only [mulVecLin_apply]
    rw [key, smul_mulVec, mulVec_smul, mulVec_mulVec]
  · rintro _ ⟨x, rfl⟩
    refine ⟨-(l - μ) • ((A - μ • 1) *ᵥ x), ?_⟩
    simp only [mulVecLin_apply]
    rw [key, smul_mulVec, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, e', Matrix.mul_one,
      smul_smul, neg_mul_neg, inv_mul_cancel₀ ne, one_smul]

/-- An eigenvector of `A` is an eigenvector of `B`. -/
lemma vector {B : Matrix (Fin n) (Fin n) ℂ} (e : (A - μ • 1) * B = 1) {z : ℂ} {w : Fin n → ℂ}
    (ne : z - μ ≠ 0) (hw : A *ᵥ w = z • w) : B *ᵥ w = (z - μ)⁻¹ • w := by
  have h : (A - μ • 1) *ᵥ w = (z - μ) • w := by
    rw [sub_mulVec, hw, smul_mulVec, one_mulVec, sub_smul]
  have h' := congrArg (fun y => (z - μ)⁻¹ • (B *ᵥ y)) h
  simp only [mulVec_mulVec, mul_eq_one_comm.mp e, one_mulVec, mulVec_smul, smul_smul,
    inv_mul_cancel₀ ne, one_smul] at h'
  exact h'.symm

/-- `B` maps each space that is invariant under `A` to itself. -/
lemma stable {B : Matrix (Fin n) (Fin n) ℂ} (e : (A - μ • 1) * B = 1)
    {W : Submodule ℂ (Fin n → ℂ)} (hW : ∀ w ∈ W, A *ᵥ w ∈ W) : ∀ w ∈ W, B *ᵥ w ∈ W := by
  have hD : ∀ w ∈ W, (A - μ • 1).mulVecLin w ∈ W := fun w hw => by
    rw [mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec]
    exact W.sub_mem (hW w hw) (W.smul_mem _ hw)
  have inj : Function.Injective ((A - μ • 1).mulVecLin.restrict hD) := by
    intro x y h
    have h : B *ᵥ ((A - μ • 1) *ᵥ (x : Fin n → ℂ)) = B *ᵥ ((A - μ • 1) *ᵥ (y : Fin n → ℂ)) :=
      congrArg (fun z : W => B *ᵥ (z : Fin n → ℂ)) h
    simp only [mulVec_mulVec,
      mul_eq_one_comm.mp e, one_mulVec] at h
    exact Subtype.ext h
  intro w hw
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp inj ⟨w, hw⟩
  have hz : (A - μ • 1) *ᵥ (z : Fin n → ℂ) = w := congrArg Subtype.val hz
  rw [← hz, mulVec_mulVec, mul_eq_one_comm.mp e, one_mulVec]
  exact z.property

/-- `lin.numeric.inverse-iteration.proof`. The number `μ` is not an eigenvalue of `A`, `l` is a
simple zero of the characteristic polynomial, nearer to `μ` than all other eigenvalues, `v` is an
eigenvector for `l`, and `x` is a sequence with `(A - μ I) x_(k+1) = x_k`, where `x_0` is not in the
image of `A - l I`. Then
* each of the systems has exactly one solution;
* `(l - μ)^k x_k → c v` with `c ≠ 0`;
* no `x_k` is `0`, and the lines through `x_k` converge to the line through `v`;
* if `x_0 = p v + q v' + w`, where `A v' = l' v'` and `w` lies in a space that is invariant under
  `A`, then `x_k` is `ν^k (p v + ρ^k q v')` and a vector of this space, with `ν = 1 / (l - μ)` and
  `ρ = (l - μ) / (l' - μ)`, and `|ρ| < 1` if `l' ≠ l`. -/
theorem inverseIteration (A : Matrix (Fin n) (Fin n) ℂ) (μ l : ℂ) (v : Fin n → ℂ)
    (hμ : ¬ A.charpoly.IsRoot μ) (simple : A.charpoly.rootMultiplicity l = 1)
    (near : ∀ z, A.charpoly.IsRoot z → z ≠ l → ‖l - μ‖ < ‖z - μ‖)
    (hv : v ≠ 0) (eig : A *ᵥ v = l • v) :
    (∀ y, ∃! z, (A - μ • 1) *ᵥ z = y) ∧
    ∀ x : ℕ → Fin n → ℂ, (∀ k, (A - μ • 1) *ᵥ x (k + 1) = x k) →
      x 0 ∉ LinearMap.range (A - l • 1).mulVecLin →
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun k => (l - μ) ^ k • x k) atTop (𝓝 (c • v))) ∧
      (∃ h : ∀ k, x k ≠ 0, Tendsto (fun k => Projectivization.mk ℂ (x k) (h k)) atTop
        (𝓝 (Projectivization.mk ℂ v hv))) ∧
      ∀ (l' : ℂ) (v' : Fin n → ℂ), v' ≠ 0 → A *ᵥ v' = l' • v' →
        (l' ≠ l → ‖(l - μ) / (l' - μ)‖ < 1) ∧
        ∀ W : Submodule ℂ (Fin n → ℂ), (∀ w ∈ W, A *ᵥ w ∈ W) →
          ∀ (p q : ℂ), ∀ w ∈ W, x 0 = p • v + q • v' + w → ∀ k, ∃ w' ∈ W,
            x k = ((l - μ)⁻¹) ^ k • (p • v + ((l - μ) / (l' - μ)) ^ k • (q • v')) + w' := by
  have root {z : ℂ} {w : Fin n → ℂ} (hw : w ≠ 0) (h : A *ᵥ w = z • w) : A.charpoly.IsRoot z := by
    have : End.HasEigenvalue A.mulVecLin z :=
      End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr h, hw⟩
    rwa [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin] at this
  have off {z : ℂ} (h : A.charpoly.IsRoot z) : z - μ ≠ 0 := fun e =>
    hμ (by rwa [sub_eq_zero.mp e] at h)
  have hl := off (root hv eig)
  -- the matrix `B`
  have unit : IsUnit (A - μ • 1).det := by
    rw [isUnit_iff_ne_zero]
    intro z
    obtain ⟨w, hw, h⟩ := exists_mulVec_eq_zero_iff.mpr z
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
    exact hμ (root hw h)
  let B := (A - μ • 1)⁻¹
  have e : (A - μ • 1) * B = 1 := mul_nonsing_inv _ unit
  have e' : B * (A - μ • 1) = 1 := nonsing_inv_mul _ unit
  refine ⟨fun y => ⟨B *ᵥ y, by simp [mulVec_mulVec, e], fun z hz => ?_⟩, fun x step x0 => ?_⟩
  · rw [← hz, mulVec_mulVec, e', one_mulVec]
  -- Step 1: `ν` is a simple zero, larger in absolute value than all others
  have roots := roots_inverse e
  have simpleB : B.charpoly.rootMultiplicity (l - μ)⁻¹ = 1 := by
    classical
    have inj : Function.Injective fun z : ℂ => (z - μ)⁻¹ := fun a b h => by
      simpa using h
    rw [← Polynomial.count_roots, roots, Multiset.count_map_eq_count' _ _ inj,
      Polynomial.count_roots, simple]
  have domB : ∀ z, B.charpoly.IsRoot z → z ≠ (l - μ)⁻¹ → ‖z‖ < ‖(l - μ)⁻¹‖ := by
    intro z hz ne
    rw [← Polynomial.mem_roots B.charpoly_monic.ne_zero, roots, Multiset.mem_map] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have ht := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp ht
    rw [norm_inv, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.mpr hl) (near t ht fun q => ne (by rw [q]))
  -- Step 2: `x_k = B^k x_0`
  have next (k : ℕ) : x (k + 1) = B *ᵥ x k := by
    rw [← step k, mulVec_mulVec, e', one_mulVec]
  have pow (k : ℕ) : x k = B ^ k *ᵥ x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [next, ih, mulVec_mulVec, pow_succ']
  obtain ⟨-, -, -, main⟩ := Approximation.PowerIteration.powerIteration B (l - μ)⁻¹ v simpleB domB hv
    (vector e hl eig) (fun _ => inv_ne_zero hl)
  obtain ⟨⟨c, hc, lim⟩, h, lines, -⟩ := main (x 0) (by rw [image e hl]; exact x0)
  refine ⟨⟨c, hc, ?_⟩, ⟨fun k => by rw [pow]; exact h k, ?_⟩, fun l' v' hv' eig' => ?_⟩
  · refine lim.congr fun k => ?_
    rw [← pow, inv_pow, inv_inv]
  · refine lines.congr fun k => ?_
    congr 1
    exact (pow k).symm
  · have r' := root hv' eig'
    have hl' := off r'
    refine ⟨fun ne => ?_, fun W hW p q w hw start k => ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr hl')]
      exact near l' r' ne
    · induction k with
      | zero => exact ⟨w, hw, by simpa using start⟩
      | succ k ih =>
        obtain ⟨u, hu, hk⟩ := ih
        refine ⟨B *ᵥ u, stable e hW u hu, ?_⟩
        rw [next, hk, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
          vector e hl eig, vector e hl' eig']
        congr 1
        -- the quotient of the two factors `1 / (l' - μ)` and `ν` is `ρ`
        have quot : (l' - μ)⁻¹ = (l - μ)⁻¹ * ((l - μ) / (l' - μ)) := by field_simp
        simp only [smul_add, smul_smul]
        congr 2
        · ring
        · rw [quot]; ring

end Arche.Lessons.Next.C4Numeric.InverseIteration
