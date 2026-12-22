import Mathlib

noncomputable section
open Module Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Arche.Lessons.Spectral.SelfAdjoint

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

private lemma realRoot (T : Module.End K E) (h : T.IsSymmetric)
    {z : K} {v : E} (hv : v ≠ 0) (he : T v = z • v) : conj z = z := by
  have e := h v v
  rw [he, inner_smul_left, inner_smul_right] at e
  exact mul_right_cancel₀ (mt inner_self_eq_zero.mp hv) e

/-- lin.spectral.self-adjoint-real.proof -/
theorem symmetricFacts (T : Module.End K E) (h : T.IsSymmetric) :
    (∀ z v, v ≠ 0 → T v = z • v → ∃ r : ℝ, z = (r : K)) ∧
    (∀ z t : K, ∀ v w, T v = z • v → T w = t • w → z ≠ t → ⟪w,v⟫_K = 0) ∧
    ∀ U : Submodule K E, (∀ u ∈ U, T u ∈ U) → ∀ v ∈ Uᗮ, T v ∈ Uᗮ := by
  refine ⟨fun _ _ hv he => RCLike.conj_eq_iff_real.mp (realRoot T h hv he), ?_, ?_⟩
  · intro z t v w he hf hn
    by_cases hw : w = 0
    · simp [hw]
    have eq := h w v
    rw [hf, he, inner_smul_left, inner_smul_right, realRoot T h hw hf] at eq
    exact by_contra fun h0 => hn (mul_right_cancel₀ h0 eq.symm)
  · intro U hu v hv
    apply (mem_orthogonal _ _).mpr
    intro u hU
    rw [← h u v]
    exact (mem_orthogonal _ _).mp hv _ (hu u hU)

universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (T : Module.End ℝ V)

private lemma maximum [Nontrivial V] :
    ∃ u : V, ‖u‖ = 1 ∧ ∀ v, ⟪v,T v⟫_ℝ ≤ ⟪u,T u⟫_ℝ * ⟪v,v⟫_ℝ := by
  have hc : Continuous (fun v => ⟪v,T v⟫_ℝ) :=
    continuous_id.inner T.continuous_of_finiteDimensional
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hc.continuousOn
  refine ⟨u, by simpa [Metric.mem_sphere] using hu, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  have h : ⟪‖v‖⁻¹ • v,T (‖v‖⁻¹ • v)⟫_ℝ ≤ ⟪u,T u⟫_ℝ :=
    hm (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 by simpa [Metric.mem_sphere])
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
  rw [real_inner_self_eq_norm_sq]
  field_simp at h
  nlinarith

private lemma forceLinear (d c : ℝ) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 ≤ 2*s*d+s^2*c) : d = 0 := by
  have hp : 0 < c+1 := by linarith
  have e := h (-d/(c+1))
  field_simp at e
  nlinarith [mul_nonneg (sq_nonneg d) hc]

private lemma maximizeEigen [Nontrivial V] (h : T.IsSymmetric) :
    ∃ u : V, ‖u‖ = 1 ∧ ∃ r : ℝ, T u = r • u := by
  obtain ⟨u,hu,hm⟩ := maximum T
  let r := ⟪u,T u⟫_ℝ
  have unit : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have van (w : V) : ⟪w,r • u - T u⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    apply forceLinear _ (r * ⟪w,w⟫_ℝ - ⟪w,T w⟫_ℝ) (sub_nonneg.mpr (hm w))
    intro s
    have e := hm (u+s • w)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, unit, ← h u w, real_inner_comm (T u) w, real_inner_comm u w] at e
    rw [real_inner_comm u w, real_inner_comm (T u) w]
    unfold r
    nlinarith
  exact ⟨u,hu,r,(sub_eq_zero.mp (inner_self_eq_zero.mp (van _))).symm⟩

private lemma complexEigen [Nontrivial V] (h : T.IsSymmetric) :
    ∃ u : V, ‖u‖ = 1 ∧ ∃ r : ℝ, T u = r • u := by
  let b := stdOrthonormalBasis ℝ V
  let A := LinearMap.toMatrix b.toBasis b.toBasis T
  have sym (i j) : A j i = A i j := by
    simp only [A, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
      b.repr_apply_apply]
    rw [← h, real_inner_comm]
  let B := A.map Complex.ofRealHom
  have hd : 0 < B.charpoly.natDegree := by
    simp [B, Matrix.charpoly_natDegree_eq_dim, finrank_pos]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root B.charpoly
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hd))
  let C := Matrix.toEuclideanLin B
  have hc : C.charpoly = B.charpoly := by
    unfold C
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.charpoly_toMatrix _
      (EuclideanSpace.basisFun _ _).toBasis, LinearMap.toMatrix_toLin]
  obtain ⟨w,hw⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly C z).mpr
    (hc.symm ▸ hz)).exists_hasEigenvector
  have hs : C.IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    change B.conjTranspose = B
    ext i j
    simp only [Matrix.conjTranspose_apply, B, Matrix.map_apply, sym i j]
    simp
  obtain ⟨r,hr⟩ := (symmetricFacts C hs).1 z w hw.2 hw.apply_eq_smul
  have root : T.charpoly.IsRoot r := by
    change z = Complex.ofRealHom r at hr
    rw [hr] at hz
    unfold B A Polynomial.IsRoot at hz
    rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix, Polynomial.eval_map_apply] at hz
    exact Complex.ofReal_injective (by simpa using hz)
  obtain ⟨x,hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly T r).mpr root).exists_hasEigenvector
  refine ⟨(↑‖x‖ : ℝ)⁻¹ • x, norm_smul_inv_norm hx.2, r, ?_⟩
  rw [map_smul, hx.apply_eq_smul, smul_comm]


private theorem assemble
    (first : ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [FiniteDimensional ℝ W] (S : Module.End ℝ W) [Nontrivial W], S.IsSymmetric →
      ∃ x : W, ‖x‖ = 1 ∧ ∃ r : ℝ, S x = r • x)
    (n : ℕ) (hn : finrank ℝ V = n) (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin n) ℝ V, ∀ i, ∃ r : ℝ, T (b i) = r • b i := by
  induction n generalizing V with
  | zero => exact ⟨(stdOrthonormalBasis ℝ V).reindex (finCongr hn), fun i => Fin.elim0 i⟩
  | succ n ih =>
    let : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
    obtain ⟨x,hx,r,hr⟩ := first T h
    have line : ∀ v ∈ ℝ ∙ x, T v ∈ ℝ ∙ x := by
      intro v hv
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
      rw [map_smul, hr]
      exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self x))
    have inv := (symmetricFacts T h).2.2 _ line
    let : Fact (finrank ℝ V = n+1) := ⟨hn⟩
    have hw : finrank ℝ (ℝ ∙ x)ᗮ = n :=
      finrank_orthogonal_span_singleton (by intro e; simp [e] at hx)
    have sym : (T.restrict inv).IsSymmetric := fun v w => h v w
    obtain ⟨a,ha⟩ := ih (T.restrict inv) hw sym
    let f : Fin n → V := fun i => a i
    have ho : Orthonormal ℝ (Matrix.vecCons x f) := by
      apply orthonormal_vecCons_iff.mpr
      exact ⟨hx,fun i => mem_orthogonal_singleton_iff_inner_right.mp (a i).property,
        orthonormal_iff_ite.mpr fun i j => a.inner_eq_ite i j⟩
    have sp := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hn])
    refine ⟨OrthonormalBasis.mk ho sp.ge, ?_⟩
    rw [OrthonormalBasis.coe_mk]
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨r, hr⟩
    | succ j =>
      obtain ⟨t,ht⟩ := ha j
      exact ⟨t,congrArg Subtype.val ht⟩

/-- lin.spectral.real-spectral.proof-by-maximising -/
theorem byMaximum (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V, ∀ i, ∃ r : ℝ, T (b i) = r • b i :=
  assemble T (@maximizeEigen) _ rfl h

/-- lin.spectral.real-spectral.proof-through-the-complex-numbers -/
theorem byComplex (h : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V, ∀ i, ∃ r : ℝ, T (b i) = r • b i :=
  assemble T (@complexEigen) _ rfl h

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)

private theorem coordinates
    (hb : ∃ b : OrthonormalBasis (Fin (finrank ℝ (EuclideanSpace ℝ ι))) ℝ
      (EuclideanSpace ℝ ι), ∀ i, ∃ r : ℝ, A.toEuclideanLin (b i) = r • b i) :
    ∃ (Q : Matrix ι ι ℝ) (d : ι → ℝ), Qᵀ * Q = 1 ∧ Qᵀ * A * Q = diagonal d := by
  obtain ⟨b,hb⟩ := hb
  let e : ι ≃ Fin (finrank ℝ (EuclideanSpace ℝ ι)) :=
    (Fintype.equivFin ι).trans (finCongr finrank_euclideanSpace.symm)
  choose d hd using hb
  let Q : Matrix ι ι ℝ := Matrix.of fun i j => b (e j) i
  have gram : Qᵀ * Q = 1 := by
    ext i j
    have h := b.inner_eq_ite (e j) (e i)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [Q, Matrix.mul_apply, dotProduct, Matrix.one_apply, eq_comm] using h
  have col : A * Q = Q * diagonal (d ∘ e) := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrArg (fun v : EuclideanSpace ℝ ι => v i) (hd (e j))
  exact ⟨Q,d ∘ e,gram,by rw [Matrix.mul_assoc, col, ← Matrix.mul_assoc, gram, Matrix.one_mul]⟩

/-- lin.spectral.real-spectral.proof-by-maximising, matrix form. -/
theorem matrixMaximum (h : Aᵀ = A) :
    ∃ (Q : Matrix ι ι ℝ) (d : ι → ℝ), Qᵀ * Q = 1 ∧ Qᵀ * A * Q = diagonal d :=
  coordinates A (byMaximum _ (isSymmetric_toEuclideanLin_iff.mpr (by simpa [IsHermitian] using h)))

/-- lin.spectral.real-spectral.proof-through-the-complex-numbers, matrix form. -/
theorem matrixComplex (h : Aᵀ = A) :
    ∃ (Q : Matrix ι ι ℝ) (d : ι → ℝ), Qᵀ * Q = 1 ∧ Qᵀ * A * Q = diagonal d :=
  coordinates A (byComplex _ (isSymmetric_toEuclideanLin_iff.mpr (by simpa [IsHermitian] using h)))
