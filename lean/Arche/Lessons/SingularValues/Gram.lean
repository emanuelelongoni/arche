import Mathlib
import Arche.Lessons.Spectral.Commuting
open Matrix RCLike Polynomial
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder
namespace Arche.Lessons.SingularValues.Gram

variable {K E I : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [Fintype I] [DecidableEq I]

/-- lin.svd.gram.proof -/
theorem gramDet (a : I → E) :
    let G : Matrix I I K := of fun i j => ⟪a i, a j⟫_K
    (∃ r : ℝ, 0 ≤ r ∧ G.det = ↑r) ∧ (G.det = 0 ↔ ¬ LinearIndependent K a) := by
  intro G
  let v (x : I → K) := ∑ j, x j • a j
  have row (x : I → K) (i : I) : (G *ᵥ x) i = ⟪a i, v x⟫_K := by
    simp [G, v, mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm]
  have form (x : I → K) : star x ⬝ᵥ G *ᵥ x = ⟪v x, v x⟫_K := by
    conv_rhs => lhs; unfold v
    rw [sum_inner]
    simp [dotProduct, row, inner_smul_left, star_def]
  have herm : G.IsHermitian := by
    ext i j
    simp [G, star_def]
  have pos : G.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr ⟨herm, by
    intro x
    rw [form, inner_self_eq_norm_sq_to_K, ← ofReal_pow, ofReal_nonneg]
    positivity⟩
  have realDet : ∃ r : ℝ, 0 ≤ r ∧ G.det = ↑r := by
    refine ⟨∏ i, herm.eigenvalues i, Finset.prod_nonneg (fun i _ => pos.eigenvalues_nonneg i), ?_⟩
    rw [herm.det_eq_prod_eigenvalues, ofReal_prod]
  refine ⟨realDet, ?_⟩
  rw [← exists_mulVec_eq_zero_iff, Fintype.linearIndependent_iff]
  constructor
  · rintro ⟨x, hx, h⟩ li
    have z := form x
    rw [h, dotProduct_zero, eq_comm, inner_self_eq_zero] at z
    exact hx (funext (li x z))
  · intro dep
    push Not at dep
    obtain ⟨x, h, i, hi⟩ := dep
    refine ⟨x, fun e => hi (congrFun e i), ?_⟩
    ext j
    rw [row]
    change v x = 0 at h
    simp [h]

/-- lin.svd.false-absolute-eigenvalues.witness -/
theorem shift :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
    A.charpoly = X^2 ∧ Aᴴ * A = !![0,0;0,1] ∧
    (Aᴴ * A).charpoly = X * (X - 1) ∧
    (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {0,1} ∧
    A.charpoly.roots.map (fun z => ‖z‖) = {0,0} := by
  intro A
  have h : A.charpoly = X^2 := by
    simp [A, charpoly_fin_two, trace, Fin.sum_univ_two, det_fin_two]
  have g : Aᴴ * A = !![0,0;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have p : (Aᴴ * A).charpoly = X * (X - 1) := by
    rw [g, charpoly_fin_two]
    simp [trace, Fin.sum_univ_two, det_fin_two]
    ring
  refine ⟨h, g, p, ?_, ?_⟩
  · rw [p, roots_mul (by exact mul_ne_zero X_ne_zero (by simpa using
      (X_sub_C_ne_zero (1 : ℂ))))]
    simp [show (X - 1 : ℂ[X]).roots = {1} by simpa using roots_X_sub_C (1 : ℂ)]
  · rw [h, roots_pow]
    simp [two_smul]


variable {n : ℕ}

private lemma diagRoots (d : I → ℂ) :
    (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_diagonal, Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp

/-- lin.svd.false-absolute-eigenvalues.witness, the normal case. -/
theorem normal (A : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal A] :
    (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = A.charpoly.roots.map norm := by
  let T := A.toEuclideanLin
  have mul (B D : Matrix (Fin n) (Fin n) ℂ) :
      (B * D).toEuclideanLin = B.toEuclideanLin * D.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 B D
  have hn : IsStarNormal T := by
    constructor
    change T.adjoint * T = T * T.adjoint
    unfold T
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← mul, ← mul,
      show Aᴴ * A = A * Aᴴ from IsStarNormal.star_comm_self.eq]
  obtain ⟨b,hb⟩ := (Arche.Lessons.Spectral.Commuting.normalCommuting
    (fun _ : Unit => T) (fun _ => hn) (fun _ _ => Commute.refl _)).2
  choose d hd using fun j => hb j ()
  have diag : LinearMap.toMatrix b.toBasis b.toBasis T = diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply,diagonal_apply]
    by_cases h : i = j <;> simp [hd,h]
  have cd : (diagonal d)ᴴ = diagonal (fun i => star (d i)) := by
    ext i j
    by_cases h : i = j <;> simp [h,eq_comm]
  have cp (B : Matrix (Fin n) (Fin n) ℂ) :
      B.charpoly = (LinearMap.toMatrix b.toBasis b.toBasis B.toEuclideanLin).charpoly := by
    rw [LinearMap.charpoly_toMatrix,toEuclideanLin_eq_toLin_orthonormal,charpoly_toLin]
  rw [cp (Aᴴ * A),cp A,mul,toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.toMatrix_mul,LinearMap.toMatrix_adjoint,diag,cd,
    diagonal_mul_diagonal,diagRoots,diagRoots,Multiset.map_map,Multiset.map_map]
  congr 1
  funext i
  simp [← sq]

/-- lin.svd.false-absolute-eigenvalues.witness, the two products. -/
theorem products (A : Matrix (Fin n) (Fin n) ℂ) :
    ((Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖)).prod = ‖A.det‖ ∧
    ‖A.det‖ = (A.charpoly.roots.map norm).prod := by
  have sqProd (s : Multiset ℂ) :
      (s.map (fun z => Real.sqrt ‖z‖)).prod = Real.sqrt ‖s.prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih,Real.sqrt_mul (norm_nonneg _)]
  constructor
  · rw [sqProd,← det_eq_prod_roots_charpoly,det_mul,det_conjTranspose]
    simp [← sq]
  · rw [← Multiset.norm_prod,← det_eq_prod_roots_charpoly]

/-- lin.svd.false-absolute-eigenvalues.witness including both qualifications. -/
theorem witness : (
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
    A.charpoly = X^2 ∧ Aᴴ * A = !![0,0;0,1] ∧
    (Aᴴ * A).charpoly = X * (X - 1) ∧
    (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = {0,1} ∧
    A.charpoly.roots.map (fun z => ‖z‖) = {0,0}) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal A],
    (Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖) = A.charpoly.roots.map norm) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ),
    ((Aᴴ * A).charpoly.roots.map (fun z => Real.sqrt ‖z‖)).prod = ‖A.det‖ ∧
    ‖A.det‖ = (A.charpoly.roots.map norm).prod) :=
  ⟨shift, fun A _ => normal A, fun A => products A⟩

end Arche.Lessons.SingularValues.Gram
