import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic

/-! Gaussian vectors with mean zero, as in `prob.brownian.gaussian`. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Arche.Lessons.Brownian.GaussianVectors

variable {Ω Ω' ι κ l : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-- The distribution of independent variables `Z_i`, each with the standard normal density. -/
noncomputable abbrev std (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- `prob.brownian.gaussian`: the random vector `X` has the same distribution as `AZ`, where `A` is
a real matrix with `k` columns and `Z_1, …, Z_k` are independent and standard normal. -/
def IsGaussianVector (X : Ω → ι → ℝ) (P : Measure Ω) : Prop :=
  AEMeasurable X P ∧ ∃ (k : ℕ) (A : Matrix ι (Fin k) ℝ), P.map X = (std (Fin k)).map fun z => A *ᵥ z

theorem measurable_mulVec [Fintype κ] (A : Matrix ι κ ℝ) : Measurable fun z : κ → ℝ => A *ᵥ z :=
  measurable_pi_iff.2 fun i => by simp only [mulVec, dotProduct]; fun_prop

theorem measurable_coords (f : κ → ι) : Measurable fun (x : ι → ℝ) i => x (f i) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (f i)

theorem coord_aesm (μ : Measure (ι → ℝ)) (i : ι) : AEStronglyMeasurable (fun x => x i) μ :=
  (measurable_pi_apply i).aestronglyMeasurable

theorem IsGaussianVector.aemeasurable {X : Ω → ι → ℝ} (h : IsGaussianVector X P) :
    AEMeasurable X P := h.1

theorem IsGaussianVector.isProbabilityMeasure {X : Ω → ι → ℝ} (h : IsGaussianVector X P) :
    IsProbabilityMeasure P := by
  obtain ⟨hx, k, A, e⟩ := h
  refine (Measure.isProbabilityMeasure_map_iff hx).1 ?_
  rw [e]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_mulVec A).aemeasurable).2 inferInstance

/-! ### The columns may be indexed by any finite set -/

theorem std_reindex [Fintype κ] [Fintype l] (e : κ ≃ l) :
    (std l).map (fun z i => z (e i)) = std κ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs)]
  have : (fun (z : l → ℝ) i => z (e i)) ⁻¹' Set.univ.pi s = Set.univ.pi fun j => s (e.symm j) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h j => by simpa using h (e.symm j), fun h i => by simpa using h (e i)⟩
  rw [this, Measure.pi_pi]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

theorem isGaussianVector_of_map [Fintype κ] {X : Ω → ι → ℝ} (hx : AEMeasurable X P)
    (A : Matrix ι κ ℝ) (h : P.map X = (std κ).map fun z => A *ᵥ z) : IsGaussianVector X P := by
  let e := Fintype.equivFin κ
  refine ⟨hx, _, A.submatrix id e.symm, h.trans ?_⟩
  rw [← std_reindex e, Measure.map_map (measurable_mulVec A) (by fun_prop)]
  congr 1
  ext z i
  simp only [Function.comp, mulVec, dotProduct, submatrix_apply, id]
  exact Fintype.sum_equiv e _ _ fun _ => by simp

theorem std_inl [Fintype κ] [Fintype l] :
    (std (κ ⊕ l)).map (fun z i => z (.inl i)) = std κ := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ l => ℝ)
    (fun _ => gaussianReal 0 1)
  have := (measurePreserving_fst.comp h).map_eq
  exact this

theorem std_inr [Fintype κ] [Fintype l] :
    (std (κ ⊕ l)).map (fun z i => z (.inr i)) = std l := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ l => ℝ)
    (fun _ => gaussianReal 0 1)
  have := (measurePreserving_snd.comp h).map_eq
  exact this

/-- A linear image of a Gaussian vector is Gaussian. -/
theorem IsGaussianVector.mulVec [Fintype ι] {X : Ω → ι → ℝ} (h : IsGaussianVector X P)
    (T : Matrix κ ι ℝ) : IsGaussianVector (fun ω => T *ᵥ X ω) P := by
  obtain ⟨hx, k, A, e⟩ := h
  refine ⟨(measurable_mulVec T).comp_aemeasurable hx, k, T * A, ?_⟩
  have := AEMeasurable.map_map_of_aemeasurable (measurable_mulVec T).aemeasurable hx
  rw [e, Measure.map_map (measurable_mulVec T) (measurable_mulVec A)] at this
  rw [show (fun ω => T *ᵥ X ω) = (fun z => T *ᵥ z) ∘ X from rfl, ← this]
  congr 1
  ext z
  simp [mulVec_mulVec]

theorem IsGaussianVector.congr {X Y : Ω → ι → ℝ} (h : IsGaussianVector X P) (e : X =ᵐ[P] Y) :
    IsGaussianVector Y P := by
  obtain ⟨hx, k, A, e'⟩ := h
  exact ⟨hx.congr e, k, A, (Measure.map_congr e).symm.trans e'⟩

/-- Some of the coordinates of a Gaussian vector, in any order and possibly repeated. -/
theorem IsGaussianVector.comp {X : Ω → ι → ℝ} (h : IsGaussianVector X P)
    (f : κ → ι) : IsGaussianVector (fun ω i => X ω (f i)) P := by
  obtain ⟨hx, k, A, e⟩ := h
  refine ⟨(measurable_coords f).comp_aemeasurable hx, k, A.submatrix f id, ?_⟩
  have := AEMeasurable.map_map_of_aemeasurable
    (measurable_coords f).aemeasurable hx
  rw [e, Measure.map_map (measurable_coords f) (measurable_mulVec A)] at this
  exact this.symm

/-! ### Covariances -/

theorem std_memLp [Fintype κ] (i : κ) : MemLp (fun z : κ → ℝ => z i) 2 (std κ) :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) i)

theorem second_moment (v : ℝ≥0) : ∫ x, x * x ∂gaussianReal 0 v = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  simpa [sq] using h

theorem std_cov [Fintype κ] [DecidableEq κ] (i j : κ) :
    ∫ z, z i * z j ∂std κ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    have := integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x * x) (by fun_prop)
    simpa [second_moment] using this
  · have hi : IndepFun (fun z : κ → ℝ => z i) (fun z => z j) (std κ) :=
      (iIndepFun_pi (μ := fun _ : κ => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => aemeasurable_id).indepFun h
    rw [hi.integral_fun_mul_eq_mul_integral (coord_aesm _ i) (coord_aesm _ j)]
    have := integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x) (by fun_prop)
    rw [this]
    simp

theorem memLp_mulVec [Fintype κ] (A : Matrix ι κ ℝ) (i : ι) :
    MemLp (fun z : κ → ℝ => (A *ᵥ z) i) 2 (std κ) := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun j _ => (std_memLp j).const_mul _

theorem IsGaussianVector.memLp {X : Ω → ι → ℝ} (h : IsGaussianVector X P) (i : ι) :
    MemLp (fun ω => X ω i) 2 P := by
  obtain ⟨hx, k, A, e⟩ := h
  have := memLp_mulVec A i
  have h2 : MemLp (fun x : ι → ℝ => x i) 2 ((std (Fin k)).map fun z => A *ᵥ z) :=
    (memLp_map_measure_iff (coord_aesm _ i) (measurable_mulVec A).aemeasurable).2 this
  rw [← e] at h2
  exact (memLp_map_measure_iff (coord_aesm _ i) hx).1 h2

/-- `prob.brownian.gaussian`: the covariances of `X ~ AZ` are the entries of `A Aᵀ`. -/
theorem covariance [Fintype κ] {X : Ω → ι → ℝ} (hx : AEMeasurable X P) (A : Matrix ι κ ℝ)
    (e : P.map X = (std κ).map fun z => A *ᵥ z) (i j : ι) :
    ∫ ω, X ω i * X ω j ∂P = (A * Aᵀ) i j := by
  classical
  have h1 : ∫ ω, X ω i * X ω j ∂P = ∫ x, x i * x j ∂P.map X :=
    (integral_map (f := fun x : ι → ℝ => x i * x j) hx
      ((coord_aesm _ i).mul (coord_aesm _ j))).symm
  rw [h1, e, integral_map (f := fun x : ι → ℝ => x i * x j) (measurable_mulVec A).aemeasurable
    ((coord_aesm _ i).mul (coord_aesm _ j))]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
  have hint (a b : κ) : Integrable (fun z : κ → ℝ => A i a * z a * (A j b * z b)) (std κ) :=
    ((std_memLp a).const_mul _).integrable_mul ((std_memLp b).const_mul _)
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  simp_rw [integral_finsetSum _ fun b _ => hint _ b, mul_mul_mul_comm, integral_const_mul,
    std_cov, Matrix.mul_apply, Matrix.transpose_apply]
  simp

/-! ### The density of `Z` is invariant under rotations -/

/-- The density of `Z` is `(2π)^(-k/2) exp(-|x|²/2)`. -/
theorem std_density [Fintype κ] : std κ = volume.withDensity fun x : κ → ℝ =>
    ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card κ * Real.exp (-(∑ i, x i ^ 2) / 2)) := by
  have f_eq (x : κ → ℝ) : (√(2 * Real.pi))⁻¹ ^ Fintype.card κ * Real.exp (-(∑ i, x i ^ 2) / 2) =
      ∏ i, gaussianPDFReal 0 1 (x i) := by
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 2
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [f_eq]
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun x : κ → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1
  rw [withDensity_apply _ (.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
      (f := fun _ => gaussianPDFReal 0 1), ENNReal.ofReal_prod_of_nonneg
      fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm

/-- `OZ` has the same distribution as `Z` for each orthogonal matrix `O`. -/
theorem std_rotate [Fintype κ] [DecidableEq κ] {O : Matrix κ κ ℝ} (hO : O * Oᵀ = 1) :
    (std κ).map (fun z => O *ᵥ z) = std κ := by
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.1 hO
  have hdet : |O.det| = 1 := by
    have := congrArg Matrix.det hO
    rw [det_mul, det_transpose, det_one] at this
    rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
  have hd : O.det ≠ 0 := fun h => by simp [h] at hdet
  have vol : (volume : Measure (κ → ℝ)).map (fun z => O *ᵥ z) = volume := by
    have := Real.map_matrix_volume_pi_eq_smul_volume_pi hd
    rw [abs_inv, hdet] at this
    rw [inv_one, ENNReal.ofReal_one, one_smul] at this
    exact this
  have norm (x : κ → ℝ) : ∑ i, (O *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
    have : (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x := by
      rw [dotProduct_mulVec, vecMul_mulVec, hO', vecMul_one]
    simpa [dotProduct, sq] using this
  have hp : MeasurePreserving (fun z : κ → ℝ => O *ᵥ z) volume volume :=
    ⟨measurable_mulVec O, vol⟩
  rw [std_density]
  ext s hs
  rw [Measure.map_apply (measurable_mulVec O) hs, withDensity_apply _ hs,
    withDensity_apply _ (measurable_mulVec O hs),
    ← hp.setLIntegral_comp_preimage hs (by fun_prop)]
  simp_rw [norm]

/-! ### Part (a) -/

/-- If the rows of `A` and of `C` have the same scalar products, there is an orthogonal matrix `O`
with `C = AO`. -/
theorem exists_rotation [Fintype ι] [Fintype κ] [DecidableEq κ] {A C : Matrix ι κ ℝ}
    (h : A * Aᵀ = C * Cᵀ) : ∃ O : Matrix κ κ ℝ, O * Oᵀ = 1 ∧ C = A * O := by
  classical
  let V := EuclideanSpace ℝ κ
  let S : (ι → ℝ) →ₗ[ℝ] V := (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap ∘ₗ Aᵀ.mulVecLin
  let T : (ι → ℝ) →ₗ[ℝ] V := (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap ∘ₗ Cᵀ.mulVecLin
  have sq_norm (D : Matrix ι κ ℝ) (x : ι → ℝ) :
      ‖(WithLp.toLp 2 (Dᵀ *ᵥ x) : V)‖ ^ 2 = x ⬝ᵥ ((D * Dᵀ) *ᵥ x) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp [dotProduct, sq]
  have hST (x : ι → ℝ) : ‖S x‖ = ‖T x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((sq_norm A x).trans (h ▸ (sq_norm C x).symm))
  obtain ⟨σ, hσ⟩ := S.rangeRestrict.exists_rightInverse_of_surjective S.range_rangeRestrict
  have hσ' (y : LinearMap.range S) : S (σ y) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hσ y)
  let L : LinearMap.range S →ₗᵢ[ℝ] V := ⟨T ∘ₗ σ, fun y => by
    rw [LinearMap.comp_apply, ← hST, hσ']; rfl⟩
  let U := L.extend
  have hU (x : ι → ℝ) : U (S x) = T x := by
    have h1 : U (S x) = L ⟨S x, x, rfl⟩ := L.extend_apply ⟨S x, x, rfl⟩
    have h2 : T (σ ⟨S x, x, rfl⟩ - x) = 0 := by
      rw [← norm_eq_zero, ← hST, map_sub, hσ', sub_self, norm_zero]
    rw [h1]
    exact sub_eq_zero.1 ((map_sub T _ _).symm.trans h2)
  let M : Matrix κ κ ℝ := LinearMap.toMatrix (EuclideanSpace.basisFun κ ℝ).toBasis
    (EuclideanSpace.basisFun κ ℝ).toBasis U.toLinearMap
  have hM (y : κ → ℝ) : M *ᵥ y = WithLp.ofLp (U (WithLp.toLp 2 y)) := by
    have := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun κ ℝ).toBasis
      (EuclideanSpace.basisFun κ ℝ).toBasis U.toLinearMap (WithLp.toLp 2 y)
    have e : ⇑((EuclideanSpace.basisFun κ ℝ).toBasis.repr (WithLp.toLp 2 y)) = y := by
      ext i; simp
    rw [e] at this
    ext i
    simpa using congrFun this i
  have hMM : Mᵀ * M = 1 := by
    ext i j
    have h1 : (Mᵀ * M) i j = (M *ᵥ Pi.single i 1) ⬝ᵥ (M *ᵥ Pi.single j 1) := by
      rw [mulVec_single_one, mulVec_single_one]; rfl
    have h2 : (M *ᵥ Pi.single i 1) ⬝ᵥ (M *ᵥ Pi.single j 1) =
        inner ℝ (U (WithLp.toLp 2 (Pi.single j 1))) (U (WithLp.toLp 2 (Pi.single i 1))) := by
      rw [hM, hM]; rfl
    rw [h1, h2, U.inner_map_map]
    change (Pi.single i 1 : κ → ℝ) ⬝ᵥ Pi.single j 1 = _
    rw [single_one_dotProduct, Pi.single_apply, Matrix.one_apply]
  refine ⟨Mᵀ, by simpa using hMM, ?_⟩
  have : Cᵀ = M * Aᵀ := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, hM]
    exact congrArg WithLp.ofLp (hU (Pi.single i 1)).symm
  simpa using congrArg transpose this

/-- Step 1: matrices `A` and `C` with `A Aᵀ = C Cᵀ` give `AZ` and `CZ` the same distribution. By
adding columns of zeros the matrices get the same size, and then `CZ = A(OZ)`. -/
theorem map_eq [Fintype ι] [Fintype κ] [Fintype l] {A : Matrix ι κ ℝ} {C : Matrix ι l ℝ}
    (h : A * Aᵀ = C * Cᵀ) :
    (std κ).map (fun z => A *ᵥ z) = (std l).map fun z => C *ᵥ z := by
  classical
  let A' : Matrix ι (κ ⊕ l) ℝ := fromCols A 0
  let C' : Matrix ι (κ ⊕ l) ℝ := fromCols 0 C
  have hA : (std (κ ⊕ l)).map (fun z => A' *ᵥ z) = (std κ).map fun z => A *ᵥ z := by
    rw [← std_inl (κ := κ) (l := l), Measure.map_map (measurable_mulVec A) (by fun_prop)]
    congr 1; ext z i; simp [A', Matrix.mulVec, dotProduct]
  have hC : (std (κ ⊕ l)).map (fun z => C' *ᵥ z) = (std l).map fun z => C *ᵥ z := by
    rw [← std_inr (κ := κ) (l := l), Measure.map_map (measurable_mulVec C) (by fun_prop)]
    congr 1; ext z i; simp [C', Matrix.mulVec, dotProduct]
  have h' : A' * A'ᵀ = C' * C'ᵀ := by
    simp [A', C', transpose_fromCols, fromCols_mul_fromRows, h]
  obtain ⟨O, hO, e⟩ := exists_rotation h'
  rw [← hA, ← hC, e]
  nth_rw 1 [← std_rotate hO]
  rw [Measure.map_map (measurable_mulVec _) (measurable_mulVec _)]
  congr 1; ext z; simp [mulVec_mulVec]

/-- `prob.brownian.gaussian` (a): two Gaussian vectors with the same covariances have the same
distribution. -/
theorem same_distribution [Fintype ι] {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}
    (hX : IsGaussianVector X P) (hY : IsGaussianVector Y P')
    (h : ∀ i j, ∫ ω, X ω i * X ω j ∂P = ∫ ω, Y ω i * Y ω j ∂P') : P.map X = P'.map Y := by
  obtain ⟨mX, k, A, eA⟩ := hX
  obtain ⟨mY, m, C, eC⟩ := hY
  rw [eA, eC]
  apply map_eq
  ext i j
  rw [← covariance mX A eA, ← covariance mY C eC, h]

end Arche.Lessons.Brownian.GaussianVectors
