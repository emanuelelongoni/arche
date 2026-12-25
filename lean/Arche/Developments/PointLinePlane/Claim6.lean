import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.PointLinePlane.Claim6

open Polynomial Module Matrix Topology

/-!
Certificate for the claim `m6` of `dev.lin.invariant.flag.point-line-plane`, stated in the problem
"Nearly always a basis". As on the page, the matrix is brought to a triangle, only the diagonal is
changed, and one goes back to the old basis.
-/

/-- In the basis `b` the matrix of `T` has only zeros below the diagonal. -/
def Triangular {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (T : V →ₗ[K] V) (b : Basis (Fin n) K V) : Prop :=
  ∀ i j : Fin n, j < i → LinearMap.toMatrix b b T i j = 0

/-- An operator that is sent to 0 by a product of linear factors has a triangular matrix in some
basis. -/
theorem exists_triangular {K : Type*} [Field K] {p : K[X]} (hp : p.Splits) (hp0 : p ≠ 0) (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : V →ₗ[K] V),
      finrank K V = n → aeval T p = 0 → ∃ b : Basis (Fin n) K V, Triangular T b := by
  induction n with
  | zero =>
    intro V _ _ _ T hn _
    exact ⟨finBasisOfFinrankEq K V hn, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ T hn hT
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    -- an eigenvalue
    have hm : (minpoly K T).Splits := hp.of_dvd hp0 (minpoly.dvd K T hT)
    obtain ⟨c, hc⟩ := hm.exists_eval_eq_zero
      (minpoly.degree_pos (Algebra.IsIntegral.isIntegral T)).ne'
    have hev : Module.End.HasEigenvalue T c := Module.End.hasEigenvalue_of_isRoot hc
    -- the image of `T - c` is not the whole space
    have hr : LinearMap.range (T - algebraMap K (Module.End K V) c) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      have hk := (LinearMap.ker_eq_bot_iff_range_eq_top).2 h
      obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
      have : v ∈ LinearMap.ker (T - algebraMap K (Module.End K V) c) := by
        simp [LinearMap.mem_ker, hv.apply_eq_smul]
      rw [hk] at this
      exact hv.2 (by simpa using this)
    -- a hyperplane that contains it
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hr
    let W := LinearMap.ker φ
    have hTW : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      have h1 : (T - algebraMap K (Module.End K V) c) w ∈ W := hφ ⟨w, rfl⟩
      have h2 := W.add_mem h1 (W.smul_mem c hw)
      simpa using h2
    have hWn : finrank K W = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ0), finrank_top, finrank_self] at h1
      change 1 + finrank K W = _ at h1
      omega
    have hTr : aeval (T.restrict hTW) p = 0 := by
      ext w
      have h1 : ∀ q : K[X], ((aeval (T.restrict hTW) q w : W) : V) = aeval T q w := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q r hq hr => simp [hq, hr]
        | monomial k a =>
          simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
            Submodule.coe_smul]
          rw [Module.End.pow_restrict _ ]
          rfl
      rw [h1, hT]
      rfl
    obtain ⟨b, hb⟩ := ih (T.restrict hTW) hWn hTr
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ0 (LinearMap.ext h)
    let b' : Basis (Fin (n + 1)) K V := Basis.mkFinSnoc b y
      (fun a x hx h => by
        have h1 := congrArg φ h
        have h2 : φ x = 0 := hx
        simpa [h2, hy] using h1)
      (fun z => ⟨-(φ z / φ y), by
        change φ _ = 0
        simp [hy]⟩)
    have hb' : (b' : Fin (n + 1) → V) = Fin.snoc (Subtype.val ∘ b) y := Basis.coe_mkFinSnoc _ _ _ _
    refine ⟨b', fun i j hij => ?_⟩
    have hj : j ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last i)).ne
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    -- the column of a vector of the hyperplane
    have hcol : T (b' j.castSucc) =
        ∑ k, LinearMap.toMatrix b b (T.restrict hTW) k j • b' k.castSucc := by
      have h1 : ((T.restrict hTW (b j) : W) : V) = T (b j) := rfl
      have h2 := congrArg W.subtype (b.sum_repr (T.restrict hTW (b j)))
      rw [map_sum] at h2
      simp only [hb', Fin.snoc_castSucc, Function.comp_apply, LinearMap.toMatrix_apply]
      rw [← h1]
      exact h2.symm
    rw [LinearMap.toMatrix_apply, hcol]
    change b'.coord i _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hk
    · subst hk
      rw [hb k j (by simpa using hij), zero_mul]
    · exact mul_zero _

/-- Every complex matrix is as near as one likes to one with `n` different eigenvalues. -/
theorem exists_near {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, (∀ i j, ‖B i j - A i j‖ < ε) ∧
      ∃ μ : Fin n → ℂ, Function.Injective μ ∧ ∀ i, ∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = μ i • v := by
  obtain ⟨b, hb⟩ := exists_triangular (IsAlgClosed.splits A.toLin'.charpoly)
    A.toLin'.charpoly_monic.ne_zero n A.toLin' (by simp) A.toLin'.aeval_self_charpoly
  -- the matrix that has the diagonal `0, 1, ..., n - 1` in the new basis, written in the old one
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => ((i : ℕ) : ℂ)
  let E : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (Matrix.toLin b b D)
  let R := LinearMap.toMatrix b b A.toLin'
  have h1 : ∀ᶠ δ : ℂ in 𝓝[≠] 0, ∀ i j, ‖(A + δ • E) i j - A i j‖ < ε := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous fun δ : ℂ => ‖(A + δ • E) i j - A i j‖ := by
      simp only [Matrix.add_apply, Matrix.smul_apply]
      fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  have h2 : ∀ᶠ δ : ℂ in 𝓝[≠] 0, ∀ i j, i ≠ j →
      R i i + δ * ((i : ℕ) : ℂ) ≠ R j j + δ * ((j : ℕ) : ℂ) := by
    apply Filter.Eventually.filter_mono (nhdsNE_le_cofinite 0)
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i = j
    · simp [hij]
    have hij' : ((i : ℕ) : ℂ) - ((j : ℕ) : ℂ) ≠ 0 := by
      rw [sub_ne_zero, Ne, Nat.cast_inj]
      exact fun h => hij (Fin.ext h)
    refine (Set.finite_singleton ((R j j - R i i) / (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)))).subset ?_
    intro δ hδ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hδ
    obtain ⟨-, hδ⟩ := hδ
    rw [Set.mem_singleton_iff, eq_div_iff hij']
    linear_combination hδ
  obtain ⟨δ, hδ1, hδ2⟩ := (h1.and h2).exists
  refine ⟨A + δ • E, hδ1, fun i => R i i + δ * ((i : ℕ) : ℂ), fun i j h => ?_, fun i => ?_⟩
  · by_contra hij
    exact hδ2 i j hij h
  · have hM : LinearMap.toMatrix b b (A + δ • E).toLin' = R + δ • D := by
      rw [map_add, map_smul, map_add, map_smul, show E.toLin' = Matrix.toLin b b D from
        (LinearMap.toMatrix').symm_apply_apply _, LinearMap.toMatrix_toLin]
    have hch : (A + δ • E).toLin'.charpoly =
        ∏ k, (X - C (R k k + δ * ((k : ℕ) : ℂ))) := by
      rw [← LinearMap.charpoly_toMatrix _ b, hM, Matrix.charpoly_of_isUpperTriangular]
      · simp [D]
      · intro k l hkl
        have hkl' : l < k := hkl
        have h0 : R k l = 0 := hb k l hkl'
        simp [D, h0, Matrix.diagonal_apply_ne _ hkl'.ne']
    have hev : Module.End.HasEigenvalue (A + δ • E).toLin' (R i i + δ * ((i : ℕ) : ℂ)) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hch, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩

/-- With `n` different eigenvalues there is a basis of eigenvectors. -/
theorem exists_basis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℂ}
    (hμ : Function.Injective μ) (h : ∀ i, ∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = μ i • v) :
    ∃ e : Basis (Fin n) ℂ (Fin n → ℂ), ∀ i, ∃ c : ℂ, B *ᵥ e i = c • e i := by
  choose v hv0 hv using h
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' B.toLin' μ hμ v fun i =>
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hv i), hv0 i⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Pi.basisFun ℂ (Fin 0), fun i => i.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun i => ⟨μ i, ?_⟩⟩
    simpa using hv i

/-- The claim `m6`. -/
theorem certificate :
    -- near every complex matrix there is one with `n` different eigenvalues
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ), 0 < ε →
      ∃ B : Matrix (Fin n) (Fin n) ℂ, (∀ i j, ‖B i j - A i j‖ < ε) ∧
        ∃ μ : Fin n → ℂ, Function.Injective μ ∧
          ∀ i, ∃ v : Fin n → ℂ, v ≠ 0 ∧ B *ᵥ v = μ i • v) ∧
    -- near the quarter turn no real matrix has a real eigenvalue
    (∃ ε : ℝ, 0 < ε ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, |B i j - !![0, 1; -1, 0] i j| < ε) →
        ¬ ∃ (c : ℝ) (v : Fin 2 → ℝ), v ≠ 0 ∧ B *ᵥ v = c • v) ∧
    -- a polynomial in the entries that is 0 at all matrices with a basis of eigenvectors is 0 at
    -- all matrices
    (∀ (n : ℕ) (p : MvPolynomial (Fin n × Fin n) ℂ),
      (∀ B : Matrix (Fin n) (Fin n) ℂ,
        (∃ e : Basis (Fin n) ℂ (Fin n → ℂ), ∀ i, ∃ c : ℂ, B *ᵥ e i = c • e i) →
          MvPolynomial.eval (fun ij => B ij.1 ij.2) p = 0) →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0) := by
  refine ⟨fun n A ε hε => exists_near A hε, ⟨1 / 2, by norm_num, fun B hB => ?_⟩,
    fun n p hp A => ?_⟩
  · rintro ⟨c, v, hv, hc⟩
    have h0 : (B - c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.1
      exact ⟨v, hv, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hc, sub_self]⟩
    have h00 := abs_lt.1 (hB 0 0)
    have h01 := abs_lt.1 (hB 0 1)
    have h10 := abs_lt.1 (hB 1 0)
    have h11 := abs_lt.1 (hB 1 1)
    simp [Matrix.det_fin_two] at h0 h00 h01 h10 h11
    -- the discriminant is a square and negative
    have hd : (B 0 0 - B 1 1) ^ 2 + 4 * (B 0 1 * B 1 0) = (2 * c - B 0 0 - B 1 1) ^ 2 := by
      linear_combination -4 * h0
    have h5 : (B 0 0 - B 1 1) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]
      constructor <;> linarith
    have h6 : B 0 1 * B 1 0 < -(1 / 4) := by nlinarith
    nlinarith [sq_nonneg (2 * c - B 0 0 - B 1 1)]
  · have hclosed : IsClosed {x : Fin n × Fin n → ℂ | MvPolynomial.eval x p = 0} :=
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
    refine hclosed.closure_subset_iff.2 (fun x hx => hx) (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨B, hB, μ, hμ, hv⟩ := exists_near A hε
    refine ⟨fun ij => B ij.1 ij.2, hp B (exists_basis hμ hv), ?_⟩
    rw [dist_pi_lt_iff hε]
    intro ij
    rw [dist_comm, dist_eq_norm]
    exact hB ij.1 ij.2

end Arche.Developments.PointLinePlane.Claim6
