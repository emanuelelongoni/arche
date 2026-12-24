import Mathlib

open Module Module.End LinearMap Polynomial ComplexConjugate
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace Arche.Lessons.Spectral.SquareRoot

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E]
private theorem diagonalAdjoint {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι K E)
    (r : ι → ℝ) (S : End K E) (hs : ∀ i, S (b i) = (r i : K) • b i) :
    adjoint S = S := by
  classical
  apply b.toBasis.ext
  intro i
  apply b.repr.injective
  ext j
  simp only [b.coe_toBasis, OrthonormalBasis.repr_apply_apply, adjoint_inner_right,
    hs, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  by_cases e : j = i
  · subst j; rfl
  · simp [b.orthonormal.2 e]

omit [FiniteDimensional K E] in
private theorem positiveDiag {J : Type*} [Fintype J] (b : OrthonormalBasis J K E)
    (S : End K E) (hs : S.IsSymmetric)
    (h : ∀ i, ∃ a : K, 0 ≤ a ∧ S (b i) = a • b i) : S.IsPositive := by
  refine ⟨hs, fun x => ?_⟩
  have hp : 0 ≤ inner K x (S x) := by
    rw [← show S (∑ i, inner K (b i) x • b i) = S x by rw [b.sum_repr' x]]
    rw [map_sum, inner_sum]
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨a, ha, he⟩ := h i
    rw [map_smul, he, inner_smul_right, inner_smul_right, mul_left_comm,
      ← inner_conj_symm (𝕜 := K) (b i) x]
    exact mul_nonneg ha (by rw [RCLike.conj_mul]; positivity)
  rw [hs x x]
  exact (RCLike.nonneg_iff.mp hp).1

variable {T R : End K E}

-- The positivity and square computation shared by the two constructions.
private theorem rootTest (h : T.IsPositive)
    (hr : ∀ i, R (h.isSymmetric.eigenvectorBasis rfl i) =
      (Real.sqrt (h.isSymmetric.eigenvalues rfl i) : K) • h.isSymmetric.eigenvectorBasis rfl i) :
    R.IsPositive ∧ R^2 = T := by
  let b := h.isSymmetric.eigenvectorBasis rfl
  have hs : R.IsSymmetric := (isSymmetric_iff_isSelfAdjoint R).mpr
    (show star R = R from diagonalAdjoint b _ R hr)
  refine ⟨positiveDiag b R hs (fun i => ⟨_, RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _),
    hr i⟩), b.toBasis.ext fun i => ?_⟩
  rw [b.coe_toBasis, sq, mul_apply_eq_comp]
  unfold b
  rw [hr, map_smul, hr, smul_smul, ← RCLike.ofReal_mul,
    Real.mul_self_sqrt (h.nonneg_eigenvalues rfl i), h.isSymmetric.apply_eigenvectorBasis]

private theorem constructRoot (h : T.IsPositive) : ∃ R : End K E, R.IsPositive ∧ R^2 = T := by
  let b := h.isSymmetric.eigenvectorBasis rfl
  let R := b.toBasis.constr K (fun i =>
    (Real.sqrt (h.isSymmetric.eigenvalues rfl i) : K) • b i)
  refine ⟨R, rootTest h fun i => ?_⟩
  change R (b i) = _
  unfold R
  rw [← b.coe_toBasis, Basis.constr_basis]

private theorem rootSpaces (hr : R.IsPositive) (he : R^2 = T) (a : ℝ) (ha : 0 ≤ a) :
    eigenspace T (a : K) = eigenspace R (Real.sqrt a : K) := by
  subst T
  ext x
  rw [mem_eigenspace_iff, mem_eigenspace_iff, sq, mul_apply_eq_comp]
  constructor
  swap
  · intro hx
    rw [hx, map_smul, hx, smul_smul, ← RCLike.ofReal_mul, Real.mul_self_sqrt ha]
  intro hx
  let b := hr.isSymmetric.eigenvectorBasis rfl
  let r := hr.isSymmetric.eigenvalues rfl
  -- Compare the components in each eigenspace, one basis coordinate at a time.
  have coord (i) (v : E) : inner K (b i) (R v) = (r i : K) * inner K (b i) v := by
    rw [← hr.isSymmetric, show R (b i) = (r i : K) • b i from
      hr.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_ofReal]
  apply b.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, coord, inner_smul_right]
  have hi := congrArg (fun v => inner K (b i) v) hx
  simp only [coord, inner_smul_right, ← mul_assoc] at hi
  by_cases hz : inner K (b i) x = 0
  · simp [hz]
  have heq : r i * r i = a := RCLike.ofReal_injective (K := K)
    (by rw [RCLike.ofReal_mul]; exact mul_right_cancel₀ hz hi)
  rw [← heq, Real.sqrt_mul_self (show 0 ≤ r i from hr.nonneg_eigenvalues rfl i)]

/-- lin.spectral.square-root.proof-by-eigenspaces. All nonnegative levels, including zero. -/
theorem bySpaces (h : T.IsPositive) : ∃! R : End K E, R.IsPositive ∧ R^2 = T := by
  obtain ⟨S,hs,es⟩ := constructRoot h
  refine ⟨S, ⟨hs,es⟩, fun R hR => ?_⟩
  apply (h.isSymmetric.eigenvectorBasis rfl).toBasis.ext
  intro i
  have act (U : End K E) (hu : U.IsPositive ∧ U^2 = T) :=
    mem_eigenspace_iff.mp ((rootSpaces hu.1 hu.2 _ (h.nonneg_eigenvalues rfl i)) ▸
      (h.isSymmetric.hasEigenvector_eigenvectorBasis rfl i).1 :
      h.isSymmetric.eigenvectorBasis rfl i ∈ eigenspace U
        (Real.sqrt (h.isSymmetric.eigenvalues rfl i) : K))
  exact (act R hR).trans (act S ⟨hs,es⟩).symm

/-- lin.spectral.square-root.proof-by-interpolation. A real polynomial gives the unique root. -/
theorem polynomialRoot (h : T.IsPositive) :
    ∃ p : ℝ[X], let P := aeval T (p.map (algebraMap ℝ K));
                 P.IsPositive ∧ P^2 = T ∧ ∀ R : End K E, R.IsPositive → R^2 = T → R = P := by
  classical
  let s := Finset.univ.image (h.isSymmetric.eigenvalues rfl)
  let p := Lagrange.interpolate s id Real.sqrt
  have hp (a : ℝ) (ha : HasEigenvalue T (a : K)) : p.eval a = Real.sqrt a := by
    obtain ⟨i,hi⟩ := h.isSymmetric.exists_eigenvalues_eq rfl ha
    have hm : a ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, RCLike.ofReal_injective hi⟩
    exact Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hm
  let P := aeval T (p.map (algebraMap ℝ K))
  have act (a : ℝ) (x : E) (hx : HasEigenvector T (a : K) x) :
      P x = (Real.sqrt a : K) • x := by
    unfold P
    rw [aeval_apply_of_hasEigenvector hx]
    change (p.map (algebraMap ℝ K)).eval (algebraMap ℝ K a) • x = _
    rw [eval_map_apply, hp a (hasEigenvalue_of_hasEigenvector hx)]
  have root : P.IsPositive ∧ P^2 = T :=
    rootTest h fun i => act _ _ (h.isSymmetric.hasEigenvector_eigenvectorBasis rfl i)
  refine ⟨p, root.1, root.2, fun R hr he => ?_⟩
  apply (hr.isSymmetric.eigenvectorBasis rfl).toBasis.ext
  intro i
  let r := hr.isSymmetric.eigenvalues rfl i
  let x := hr.isSymmetric.eigenvectorBasis rfl i
  have ex : R x = (r : K) • x := hr.isSymmetric.apply_eigenvectorBasis rfl i
  have et : HasEigenvector T ((r*r : ℝ) : K) x := by
    refine ⟨mem_eigenspace_iff.mpr ?_, (hr.isSymmetric.hasEigenvector_eigenvectorBasis rfl i).2⟩
    rw [← he, sq, mul_apply_eq_comp, ex, map_smul, ex, smul_smul, RCLike.ofReal_mul]
  change R x = P x
  rw [act _ _ et, Real.sqrt_mul_self (show 0 ≤ r from hr.nonneg_eigenvalues rfl i), ex]

/-- lin.spectral.square-root.proof-by-interpolation. Uniqueness with the interpolant as witness. -/
theorem byInterpolation (h : T.IsPositive) : ∃! R : End K E, R.IsPositive ∧ R^2 = T := by
  obtain ⟨p,hp,he,hu⟩ := polynomialRoot h
  exact ⟨_, ⟨hp,he⟩, fun R hR => hu R hR.1 hR.2⟩

/-- x.lin.spectral.product.solution (a). Transport the basis through the positive root. -/
theorem productBasis {A B : End K E} (ha : A.IsPositive) (hi : Function.Bijective A)
    (hb : B.IsSymmetric) :
    (∃ b : Basis (Fin (finrank K E)) K E, ∀ i, ∃ r : ℝ, (A*B) (b i) = (r : K) • b i) ∧
    ∀ a, HasEigenvalue (A*B) a → ∃ r : ℝ, (r : K) = a := by
  obtain ⟨R,⟨hr,he⟩,_⟩ := bySpaces ha
  have inj : Function.Injective R := by
    intro x y hxy
    apply hi.1
    rw [← he, sq, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
  let e := LinearEquiv.ofBijective R ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  let C := R*B*R
  have intertwine (x) : (A*B) (e x) = e (C x) := by
    change (A*B) (R x) = R (C x)
    rw [← he, sq]
    rfl
  have sim (x) : e.symm ((A*B) (e x)) = C x := by rw [intertwine, e.symm_apply_apply]
  have sym : C.IsSymmetric := by
    intro x y
    simp only [C, mul_apply_eq_comp]
    rw [hr.isSymmetric, hb, hr.isSymmetric]
  let b := sym.eigenvectorBasis rfl
  constructor
  · refine ⟨b.toBasis.map e, fun i => ⟨sym.eigenvalues rfl i, ?_⟩⟩
    rw [Basis.map_apply, b.coe_toBasis, intertwine, show C (b i) = _ from
      sym.apply_eigenvectorBasis rfl i, map_smul]
  · intro a h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    have hc : HasEigenvector C a (e.symm x) := by
      refine ⟨mem_eigenspace_iff.mpr ?_, by simpa using hx.2⟩
      rw [← sim, e.apply_symm_apply, hx.apply_eq_smul, map_smul]
    obtain ⟨i,hi'⟩ := sym.exists_eigenvalues_eq rfl (hasEigenvalue_of_hasEigenvector hc)
    exact ⟨_,hi'⟩

open Matrix

/-- x.lin.spectral.product.solution (b). The specified real matrices square in product to −I. -/
theorem productExample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
    A.toEuclideanLin.IsSymmetric ∧ B.toEuclideanLin.IsSymmetric ∧
      A*B = !![0,1;-1,0] ∧ (A*B)^2 = -1 ∧
      ∀ a : ℝ, ¬ HasEigenvalue (A.toEuclideanLin * B.toEuclideanLin) a := by
  intro A B
  have hab : A*B = !![0,1;-1,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B, Matrix.mul_apply, Fin.sum_univ_two]
  have he : (A*B)^2 = -1 := by
    rw [hab, sq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr ?_, isSymmetric_toEuclideanLin_iff.mpr ?_,
    hab, he, fun a ha => ?_⟩
  · unfold IsHermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · unfold IsHermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  let M := A.toEuclideanLin * B.toEuclideanLin
  have hm : M^2 = -1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have mul (U V : Matrix (Fin 2) (Fin 2) ℝ) :
        (U*V).toEuclideanLin = U.toEuclideanLin * V.toEuclideanLin := by
      simp only [toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.toLin_mul b b b U V
    unfold M
    rw [← mul, sq, ← mul, ← sq, he, map_neg, toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_one]
    rfl
  have ex : M x = a • x := hx.apply_eq_smul
  have bad : a*a = -1 := by
    apply smul_left_injective ℝ hx.2
    calc
      _ = (M^2) x := by rw [sq, mul_apply_eq_comp, ex, map_smul, ex, smul_smul]
      _ = _ := by simp [hm]
  nlinarith [sq_nonneg a]

end Arche.Lessons.Spectral.SquareRoot
