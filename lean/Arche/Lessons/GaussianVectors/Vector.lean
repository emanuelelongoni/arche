import Mathlib
import Arche.Lessons.GaussianVectors.Shared

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped NNReal MatrixOrder
namespace Arche.Lessons.GaussianVectors.Vector
open Shared
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {ν ρ : Measure (ι → ℝ)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- The density `h_σ(y - x)` with `v = σ²`, a product of functions of one variable. -/
def bell (v : ℝ≥0) (x y : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal (x i) v (y i)

lemma bell_eq (v : ℝ≥0) (x y : ι → ℝ) :
    bell v x y = ∏ i, ((√(2*Real.pi*v))⁻¹ * Real.exp (-(y i-x i)^2/(2*v))) := by
  simp [bell,gaussianPDFReal_def]

lemma continuous_bell (v : ℝ≥0) : Continuous fun p : (ι → ℝ) × (ι → ℝ) => bell v p.1 p.2 := by
  simp_rw [bell_eq]; fun_prop

/-- Step 1, the integral formula: `h_σ(y-x)` is an average of the waves `exp(i⟨t,y-x⟩)`. -/
lemma bell_wave (v : ℝ≥0) (x y : ι → ℝ) :
    (bell v x y : ℂ) = (∏ _i : ι, ((√(2*Real.pi*v) : ℝ):ℂ)⁻¹) *
      ∫ t, exp ((t ⬝ᵥ (y-x) : ℝ) * I) ∂Measure.pi fun _ : ι => gaussianReal 0 v⁻¹ := by
  have e (t : ι → ℝ) : exp ((t ⬝ᵥ (y-x) : ℝ) * I) =
      ∏ j, exp ((y j-x j : ℝ) * t j * I) := by
    rw [← exp_sum]
    simp [dotProduct,Finset.mul_sum,mul_comm]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod
    (f := fun j (s : ℝ) => exp ((y j-x j : ℝ) * s * I)),← Finset.prod_mul_distrib,bell_eq]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  have := charFun_gaussianReal (μ := 0) (v := v⁻¹) (y j-x j)
  rw [charFun_apply_real] at this
  push_cast at this
  rw [this]
  congr 2
  simp only [mul_zero,zero_mul,zero_sub]
  ring

/-- Step 1: the mean of the blurred point mass, as an integral of the characteristic function. -/
lemma blur (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] (v : ℝ≥0) (y : ι → ℝ) :
    (∫ x, (bell v x y : ℂ) ∂ν) = (∏ _i : ι, ((√(2*Real.pi*v) : ℝ):ℂ)⁻¹) *
      ∫ t, exp ((t ⬝ᵥ y : ℝ) * I) * cf ν (-t) ∂Measure.pi fun _ : ι => gaussianReal 0 v⁻¹ := by
  simp_rw [bell_wave]
  rw [integral_const_mul,integral_integral_swap]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [cf]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← exp_add,dotProduct_sub,neg_dotProduct]
    push_cast; ring_nf
  · apply Integrable.of_bound (C := 1)
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry dotProduct; fun_prop
    · exact Eventually.of_forall fun p => by simp [Function.uncurry,norm_exp]

lemma integral_bell {v : ℝ≥0} (hv : v ≠ 0) (x : ι → ℝ) :
    Integrable (bell v x) ∧ ∫ y, bell v x y = 1 := by
  refine ⟨Integrable.fintype_prod fun i => integrable_gaussianPDFReal (x i) v,?_⟩
  unfold bell
  rw [integral_fintype_prod_volume_eq_prod (fun i => gaussianPDFReal (x i) v)]
  simp [integral_gaussianPDFReal_eq_one _ hv]

/-- Step 1: the mean of `g(X + σ Z)` is the integral of `g` against the blurred law. -/
lemma smoothMean (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x, ‖g x‖ ≤ c) {s : ℝ} (hs : 0 < s) :
    (∫ x, ∫ z, g (x+s•z) ∂stdLaw ι ∂ν) =
      ∫ y, (∫ x, bell ⟨s^2,sq_nonneg s⟩ x y ∂ν) * g y := by
  let v : ℝ≥0 := ⟨s^2,sq_nonneg s⟩
  have hv : v ≠ 0 := by exact_mod_cast (show (v:ℝ) ≠ 0 from (sq_pos_of_pos hs).ne')
  have e (x : ι → ℝ) : (∫ z, g (x+s•z) ∂stdLaw ι) = ∫ y, bell v x y * g y := by
    have law : (stdLaw ι).map (fun z => x+s•z) = Measure.pi fun i => gaussianReal (x i) v := by
      have one (i : ι) : (gaussianReal 0 1).map (fun z => x i+s*z) = gaussianReal (x i) v := by
        rw [show (fun z => x i+s*z) = (x i+·) ∘ (s*·) from rfl,
          ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
          gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
        rfl
      simp_rw [← one]
      exact (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1)
        (f := fun i z => x i+s*z) fun i => by fun_prop)
    rw [← integral_map (f := g) (φ := fun z => x+s•z) (by fun_prop) (by fun_prop),law,
      pi_gauss_density _ hv,integral_withDensity_eq_integral_toReal_smul]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]
      rfl
    · exact ((continuous_bell v).comp (by fun_prop :
        Continuous fun y : ι → ℝ => (x,y))).measurable.ennreal_ofReal
    · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  simp_rw [e,← integral_mul_const]
  apply integral_integral_swap
  have i : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => bell v p.1 p.2) (ν.prod volume) := by
    apply (integrable_prod_iff (continuous_bell v).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => (integral_bell hv x).1,?_⟩
    have n (x y : ι → ℝ) : ‖bell v x y‖ = bell v x y :=
      Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)
    simp_rw [n,(integral_bell hv _).2]
    exact integrable_const _
  exact i.mul_bdd (by fun_prop) (Eventually.of_forall fun p => hc p.2)

/-- Step 1: the blur disappears for `σ → 0`, by dominated convergence. -/
lemma sharpen (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {g : (ι → ℝ) → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x, ‖g x‖ ≤ c) :
    Tendsto (fun s : ℝ => ∫ x, ∫ z, g (x+s•z) ∂stdLaw ι ∂ν) (𝓝[>] 0) (𝓝 (∫ x, g x ∂ν)) := by
  have join (s : ℝ) : (∫ x, ∫ z, g (x+s•z) ∂stdLaw ι ∂ν) =
      ∫ p, g (p.1+s•p.2) ∂ν.prod (stdLaw ι) := by
    apply integral_integral (f := fun x z => g (x+s•z))
    apply Integrable.of_bound (C := c) _ (Eventually.of_forall fun p => hc _)
    exact (by fun_prop : Continuous fun p : (ι → ℝ) × (ι → ℝ) =>
      g (p.1+s•p.2)).aestronglyMeasurable
  have last : (∫ x, g x ∂ν) = ∫ p, g p.1 ∂ν.prod (stdLaw ι) := by simp [integral_fun_fst]
  simp_rw [join,last]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => c)
  · exact Eventually.of_forall fun s => (by fun_prop : Continuous fun p : (ι → ℝ) × (ι → ℝ) =>
      g (p.1+s•p.2)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun p => hc _
  · exact integrable_const _
  · refine Eventually.of_forall fun p => ?_
    simpa using ((by fun_prop : Continuous fun s : ℝ => g (p.1+s•p.2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- prob.gaussian.vector.proof, step 1: the characteristic function determines the law. -/
theorem determined (h : cf ν = cf ρ) : ν = ρ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hc := g.norm_coe_le_norm
  apply tendsto_nhds_unique (sharpen ν g.continuous hc)
  apply (sharpen ρ g.continuous hc).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [smoothMean ν g.continuous hc hs,smoothMean ρ g.continuous hc hs]
  refine integral_congr_ae (Eventually.of_forall fun y => congrArg (· * g y) ?_)
  have e := (blur ρ ⟨s^2,sq_nonneg s⟩ y).trans (h ▸ (blur ν ⟨s^2,sq_nonneg s⟩ y).symm)
  rw [integral_complex_ofReal,integral_complex_ofReal] at e
  exact ofReal_injective e

/-- Step 2: a symmetric matrix `A` with `A² = C`. -/
lemma root [DecidableEq ι] {C : Matrix ι ι ℝ} (h : C.PosSemidef) :
    ∃ A : Matrix ι ι ℝ, Aᵀ = A ∧ A * A = C :=
  ⟨CFC.sqrt C,by simpa using (CFC.sqrt_nonneg C).posSemidef.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self C h.nonneg⟩

omit [Fintype ι] in
/-- Step 2: mean and covariances of `μ + A Z`. -/
lemma moments (μ : ι → ℝ) (A : Matrix ι κ ℝ) (i j : ι) :
    MemLp (fun x : ι → ℝ => x i) 2 ((stdLaw κ).map fun z => μ + A *ᵥ z) ∧
    ∫ x, x i ∂((stdLaw κ).map fun z => μ + A *ᵥ z) = μ i ∧
    ∫ x, (x i-μ i)*(x j-μ j) ∂((stdLaw κ).map fun z => μ + A *ᵥ z) = (A * Aᵀ) i j := by
  classical
  have L (l : κ) : MemLp (fun z : κ → ℝ => z l) 2 (stdLaw κ) := std_memLp l 2
  have M (i : ι) : MemLp (fun z : κ → ℝ => (A *ᵥ z) i) 2 (stdLaw κ) := by
    unfold mulVec dotProduct
    exact memLp_finsetSum _ fun l _ => (L l).const_mul _
  have ev : AEStronglyMeasurable (fun x : ι → ℝ => x i) ((stdLaw κ).map fun z => μ + A *ᵥ z) :=
    (measurable_pi_apply i).aestronglyMeasurable
  refine ⟨?_,?_,?_⟩
  · rw [memLp_map_measure_iff ev (by fun_prop)]
    exact (memLp_const (μ i)).add (M i)
  · rw [integral_map (by fun_prop) ev]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((M i).integrable (by norm_num))]
    simp only [mulVec,dotProduct]
    rw [integral_finsetSum _ fun l _ => ((L l).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul,std_mean]
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [Pi.add_apply,add_sub_cancel_left,mulVec,dotProduct,Finset.sum_mul_sum]
    have P (l m : κ) : Integrable (fun z : κ → ℝ => A i l * z l * (A j m * z m)) (stdLaw κ) :=
      ((L l).const_mul (A i l)).integrable_mul ((L m).const_mul (A j m))
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => P l m,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun m _ => P l m]
    simp_rw [show ∀ m (z : κ → ℝ), A i l * z l * (A j m * z m) = A i l * A j m * (z l * z m) from
      fun m z => by ring,integral_const_mul,std_cov]
    simp

/-- Step 2: the characteristic function of `μ + A Z`. -/
lemma cf_gauss (μ : ι → ℝ) (A : Matrix ι κ ℝ) (t : ι → ℝ) :
    cf ((stdLaw κ).map fun z => μ + A *ᵥ z) t =
      exp ((t ⬝ᵥ μ : ℝ) * I - (t ⬝ᵥ (A * Aᵀ) *ᵥ t : ℝ)/2) := by
  rw [cf_affine,cf_std,← exp_add,← mulVec_mulVec,dotProduct_mulVec t A,← mulVec_transpose]
  ring_nf

lemma _root_.Arche.Lessons.GaussianVectors.Shared.IsGauss.cf {μ : ι → ℝ} {C : Matrix ι ι ℝ}
    {ν : Measure (ι → ℝ)} (h : IsGauss μ C ν) (t : ι → ℝ) :
    Shared.cf ν t = exp ((t ⬝ᵥ μ : ℝ) * I - (t ⬝ᵥ C *ᵥ t : ℝ)/2) := by
  obtain ⟨k,_,A,rfl,rfl⟩ := h
  exact cf_gauss μ A t

omit [Fintype ι] in
lemma _root_.Arche.Lessons.GaussianVectors.Shared.IsGauss.psd [Finite ι] {μ : ι → ℝ}
    {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss μ C ν) : C.PosSemidef := by
  obtain ⟨k,_,A,rfl,_⟩ := h
  simpa using posSemidef_self_mul_conjTranspose A

/-- Part (a), uniqueness. -/
lemma unique {μ : ι → ℝ} {C : Matrix ι ι ℝ} {ν ρ : Measure (ι → ℝ)} (h : IsGauss μ C ν)
    (k : IsGauss μ C ρ) : ν = ρ := by
  have := h.prob
  have := k.prob
  exact determined (funext fun t => (h.cf t).trans (k.cf t).symm)

/-- Part (a), existence. -/
lemma exist (μ : ι → ℝ) {C : Matrix ι ι ℝ} (h : C.PosSemidef) : ∃ ν, IsGauss μ C ν := by
  classical
  obtain ⟨A,sym,sq⟩ := root h
  let B : Matrix ι (Fin (Fintype.card ι+1)) ℝ :=
    .of fun i j => if h : j.1 < Fintype.card ι then A i ((Fintype.equivFin ι).symm ⟨j,h⟩) else 0
  refine ⟨_,_,by omega,B,?_,rfl⟩
  rw [← sq]
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.mul_apply,← (Fintype.equivFin ι).symm.sum_comp]
  simp [B,transpose_apply,congrFun (congrFun sym _) j |>.symm]

/-- A law with the characteristic function of `N(μ,C)` is `N(μ,C)`. -/
lemma of_cf {μ : ι → ℝ} {C : Matrix ι ι ℝ} (h : C.PosSemidef)
    (e : ∀ t, cf ν t = exp ((t ⬝ᵥ μ : ℝ) * I - (t ⬝ᵥ C *ᵥ t : ℝ)/2)) : IsGauss μ C ν := by
  obtain ⟨ρ,hr⟩ := exist μ h
  have := hr.prob
  rwa [determined (funext fun t => (e t).trans (hr.cf t).symm)]

/-- The index set of the standard vector may be any finite set. -/
lemma of_std (μ : ι → ℝ) (A : Matrix ι κ ℝ) :
    IsGauss μ (A * Aᵀ) ((stdLaw κ).map fun z => μ + A *ᵥ z) :=
  of_cf (by simpa using posSemidef_self_mul_conjTranspose A) (cf_gauss μ A)

omit [Fintype κ] in
/-- Linear images of Gaussian vectors are Gaussian. -/
lemma linear {μ : ι → ℝ} {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss μ C ν)
    (b : κ → ℝ) (B : Matrix κ ι ℝ) :
    IsGauss (b + B *ᵥ μ) (B * C * Bᵀ) (ν.map fun x => b + B *ᵥ x) := by
  obtain ⟨k,hk,A,rfl,rfl⟩ := h
  refine ⟨k,hk,B*A,by simp [Matrix.mul_assoc],?_⟩
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z
  simp [mulVec_add,add_assoc]

/-- Step 3: the characteristic function of one combination of the coordinates. -/
lemma charFun_dot (ν : Measure (ι → ℝ)) (t : ι → ℝ) (u : ℝ) :
    charFun (ν.map (t ⬝ᵥ ·)) u = cf ν (u • t) := by
  rw [charFun_apply_real,integral_map (by fun_prop) (by fun_prop),cf]
  simp

/-- Step 3, first half. -/
lemma dot_normal {μ : ι → ℝ} {C : Matrix ι ι ℝ} (h : IsGauss μ C ν) (t : ι → ℝ) :
    ν.map (t ⬝ᵥ ·) = gaussianReal (t ⬝ᵥ μ) (t ⬝ᵥ C *ᵥ t).toNNReal := by
  have : IsProbabilityMeasure (ν.map (t ⬝ᵥ ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have pos : 0 ≤ t ⬝ᵥ C *ᵥ t := by simpa using h.psd.dotProduct_mulVec_nonneg t
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_dot,h.cf,charFun_gaussianReal]
  have : ((t ⬝ᵥ C *ᵥ t).toNNReal : ℂ) = ((t ⬝ᵥ C *ᵥ t : ℝ) : ℂ) := by
    exact_mod_cast congrArg ofReal (Real.coe_toNNReal _ pos)
  rw [this]
  simp only [smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul]
  push_cast; ring_nf

omit [IsProbabilityMeasure ν] in
/-- The covariance of two combinations of the coordinates. -/
lemma covariance [IsFiniteMeasure ν] {μ : ι → ℝ} {C : Matrix ι ι ℝ}
    (co : ∀ i, MemLp (fun x : ι → ℝ => x i) 2 ν)
    (hC : ∀ i j, ∫ x, (x i-μ i)*(x j-μ j) ∂ν = C i j) (s t : ι → ℝ) :
    ∫ x, (s ⬝ᵥ (x-μ))*(t ⬝ᵥ (x-μ)) ∂ν = s ⬝ᵥ C *ᵥ t := by
  have J (i j : ι) : Integrable (fun x : ι → ℝ => s i*(t j*((x i-μ i)*(x j-μ j)))) ν :=
    ((((co i).sub (memLp_const _)).integrable_mul ((co j).sub (memLp_const _))).const_mul
      (t j)).const_mul (s i)
  have e (x : ι → ℝ) : (s ⬝ᵥ (x-μ))*(t ⬝ᵥ (x-μ)) =
      ∑ i, ∑ j, s i*(t j*((x i-μ i)*(x j-μ j))) := by
    simp only [dotProduct,Finset.sum_mul_sum,Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => J i j]
  simp only [dotProduct,mulVec,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => J i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_const_mul,hC]; ring

/-- Step 3, second half: `C` is the matrix of the covariances of `ν`. -/
lemma of_dots (h : ∀ t : ι → ℝ, ∃ m v, ν.map (t ⬝ᵥ ·) = gaussianReal m v) :
    ∃ μ C, IsGauss μ C ν := by
  classical
  have two (t : ι → ℝ) : MemLp (fun x : ι → ℝ => t ⬝ᵥ x) 2 ν := by
    obtain ⟨m,v,e⟩ := h t
    have := memLp_id_gaussianReal (μ := m) (v := v) 2
    rw [← e] at this
    exact (memLp_map_measure_iff (f := fun x : ι → ℝ => t ⬝ᵥ x) (g := id)
      (by fun_prop) (by fun_prop)).mp this
  have co (i : ι) : MemLp (fun x : ι → ℝ => x i) 2 ν := by simpa using two (Pi.single i 1)
  let μ (i : ι) := ∫ x, x i ∂ν
  let C : Matrix ι ι ℝ := .of fun i j => ∫ x, (x i-μ i)*(x j-μ j) ∂ν
  have mean (t : ι → ℝ) : ∫ x, t ⬝ᵥ x ∂ν = t ⬝ᵥ μ := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => ((co i).integrable (by norm_num)).const_mul _]
    simp [integral_const_mul,μ]
  have var (t : ι → ℝ) : ∫ x, (t ⬝ᵥ x-t ⬝ᵥ μ)^2 ∂ν = t ⬝ᵥ C *ᵥ t := by
    rw [← covariance (C := C) co (fun _ _ => rfl) t t]
    simp only [dotProduct_sub,pow_two]
  have psd : C.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · ext i j
      simp [C,conjTranspose_apply,mul_comm]
    · simpa [← var] using integral_nonneg (μ := ν) fun x : ι → ℝ => sq_nonneg (t ⬝ᵥ x-t ⬝ᵥ μ)
  refine ⟨μ,C,of_cf psd fun t => ?_⟩
  obtain ⟨m,v,e⟩ := h t
  have hm : m = t ⬝ᵥ μ := by
    rw [← mean,← integral_id_gaussianReal (μ := m) (v := v),← e,
      integral_map (by fun_prop) (by fun_prop)]
  have hv : (v:ℝ) = t ⬝ᵥ C *ᵥ t := by
    rw [← var,← hm,← variance_id_gaussianReal (μ := m) (v := v),
      variance_eq_integral aemeasurable_id,← e,integral_map (by fun_prop) (by fun_prop)]
    simp only [id]
    rw [e,integral_id_gaussianReal]
  have := charFun_dot ν t 1
  rw [one_smul,e,charFun_gaussianReal] at this
  rw [← this,hm,← hv]
  push_cast; ring_nf

/-- Step 4: the density. -/
lemma density [DecidableEq ι] {μ : ι → ℝ} {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)}
    (h : IsGauss μ C ν) (hd : C.det ≠ 0) :
    ν = volume.withDensity fun x => ENNReal.ofReal
      (1/((2*Real.pi)^((Fintype.card ι:ℝ)/2)*√C.det) *
        Real.exp (-(1/2)*((x-μ) ⬝ᵥ C⁻¹ *ᵥ (x-μ)))) := by
  obtain ⟨A,sym,sq⟩ := root h.psd
  have dd : A.det*A.det = C.det := by rw [← det_mul,sq]
  have da : A.det ≠ 0 := fun e => hd (by rw [← dd,e,zero_mul])
  have ab : √C.det = |A.det| := by rw [← dd,Real.sqrt_mul_self_eq_abs]
  have law : IsGauss μ C ((stdLaw ι).map fun z => μ + A *ᵥ z) := by
    simpa [sym,sq] using of_std μ A
  rw [unique h law]
  -- the substitution
  have len (z : ι → ℝ) : (μ+A *ᵥ z-μ) ⬝ᵥ C⁻¹ *ᵥ (μ+A *ᵥ z-μ) = ∑ i, z i^2 := by
    have u : IsUnit A.det := isUnit_iff_ne_zero.mpr da
    rw [add_sub_cancel_left,← sq,Matrix.mul_inv_rev,← mulVec_mulVec,mulVec_mulVec _ A⁻¹ A,
      nonsing_inv_mul _ u,one_mulVec,dotProduct_mulVec,← mulVec_transpose,
      transpose_nonsing_inv,sym,mulVec_mulVec,nonsing_inv_mul _ u,one_mulVec]
    simp [dotProduct,pow_two]
  let p (x : ι → ℝ) := 1/((2*Real.pi)^((Fintype.card ι:ℝ)/2)*√C.det) *
        Real.exp (-(1/2)*((x-μ) ⬝ᵥ C⁻¹ *ᵥ (x-μ)))
  have mp : Measurable p := by unfold p mulVec dotProduct; fun_prop
  have value (z : ι → ℝ) : ∏ i, gaussianPDFReal 0 1 (z i) = |A.det| * p (μ+A *ᵥ z) := by
    simp only [p]
    rw [len,ab]
    simp only [gaussianPDFReal_def,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      ← Real.exp_sum]
    have c : (√(2*Real.pi*(1:ℝ≥0)))⁻¹^Fintype.card ι = ((2*Real.pi)^((Fintype.card ι:ℝ)/2))⁻¹ := by
      rw [inv_pow,NNReal.coe_one,mul_one,Real.sqrt_eq_rpow,← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    have q : ∑ i, -(z i-0)^2/(2*((1:ℝ≥0):ℝ)) = -(1/2)*∑ i, z i^2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [c,q]
    have := abs_ne_zero.mpr da
    field_simp
  have vol : (volume : Measure (ι → ℝ)).map (fun z => μ+A *ᵥ z) =
      ENNReal.ofReal |A.det|⁻¹ • volume := by
    have ml : Measurable A.mulVecLin := measurable_mulVec A
    rw [show (fun z => μ+A *ᵥ z) = (μ+·) ∘ A.mulVecLin from rfl,
      ← Measure.map_map (measurable_const_add μ) ml,
      Real.map_matrix_volume_pi_eq_smul_volume_pi da,Measure.map_smul,map_add_left_eq_self,abs_inv]
    exact (measurable_const_add μ).aemeasurable
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,stdLaw,pi_gauss_density (fun _ : ι => 0) one_ne_zero,
    withDensity_apply _ (hs.preimage (by fun_prop)),withDensity_apply _ hs]
  simp_rw [value]
  calc _ = ∫⁻ z in (fun z => μ+A *ᵥ z) ⁻¹' s,
        ENNReal.ofReal |A.det| * ENNReal.ofReal (p (μ+A *ᵥ z)) := by
        simp_rw [ENNReal.ofReal_mul (abs_nonneg A.det)]
    _ = ENNReal.ofReal |A.det| * ∫⁻ x in s, ENNReal.ofReal (p x)
          ∂(volume : Measure (ι → ℝ)).map (fun z => μ+A *ᵥ z) := by
        rw [setLIntegral_map hs mp.ennreal_ofReal (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ = _ := by
        rw [vol,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
          ← ENNReal.ofReal_mul (abs_nonneg _),mul_inv_cancel₀ (abs_ne_zero.mpr da)]
        simp [p]

/-- `prob.brownian.gaussian` (b), used by later atoms: two parts of a Gaussian vector without
covariances are independent, because the characteristic function is a product. -/
lemma indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (mx : Measurable X) (my : Measurable Y)
    {a : ι → ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (h : IsGauss (Sum.elim a b) (fromBlocks C 0 0 D) (P.map fun ω => Sum.elim (X ω) (Y ω))) :
    IndepFun X Y P := by
  have mE : Measurable fun p : (ι → ℝ) × (κ → ℝ) => (Sum.elim p.1 p.2 : ι ⊕ κ → ℝ) := by
    refine measurable_pi_iff.mpr ?_
    rintro (i|j) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have mX := (Measure.isProbabilityMeasure_map_iff (μ := P) mx.aemeasurable).mpr inferInstance
  have mY := (Measure.isProbabilityMeasure_map_iff (μ := P) my.aemeasurable).mpr inferInstance
  have pr := h.prob
  have mP : IsProbabilityMeasure (((P.map X).prod (P.map Y)).map
      fun p => (Sum.elim p.1 p.2 : ι ⊕ κ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).mpr inferInstance
  have mJ : Measurable fun ω => (Sum.elim (X ω) (Y ω) : ι ⊕ κ → ℝ) := mE.comp (mx.prodMk my)
  have joint (t : ι ⊕ κ → ℝ) := h.cf t
  have cx (s : ι → ℝ) : cf (P.map X) s = exp ((s ⬝ᵥ a : ℝ) * I - (s ⬝ᵥ C *ᵥ s : ℝ)/2) := by
    have := joint (Sum.elim s 0)
    rw [cf,integral_map mJ.aemeasurable (by fun_prop)] at this
    rw [cf,integral_map mx.aemeasurable (by fun_prop)]
    simpa [fromBlocks_mulVec,Function.comp_def] using this
  have cy (s : κ → ℝ) : cf (P.map Y) s = exp ((s ⬝ᵥ b : ℝ) * I - (s ⬝ᵥ D *ᵥ s : ℝ)/2) := by
    have := joint (Sum.elim 0 s)
    rw [cf,integral_map mJ.aemeasurable (by fun_prop)] at this
    rw [cf,integral_map my.aemeasurable (by fun_prop)]
    simpa [fromBlocks_mulVec,Function.comp_def] using this
  have key : P.map (fun ω => Sum.elim (X ω) (Y ω)) =
      ((P.map X).prod (P.map Y)).map fun p => (Sum.elim p.1 p.2 : ι ⊕ κ → ℝ) := by
    apply determined
    funext t
    obtain ⟨s,u,rfl⟩ : ∃ s u, t = Sum.elim s u := ⟨_,_,(Sum.elim_comp_inl_inr t).symm⟩
    rw [joint,cf,integral_map mE.aemeasurable (by fun_prop)]
    simp_rw [sumElim_dotProduct_sumElim,ofReal_add,add_mul,exp_add]
    rw [integral_prod_mul (fun x : ι → ℝ => exp ((s ⬝ᵥ x : ℝ)*I))
      (fun y : κ → ℝ => exp ((u ⬝ᵥ y : ℝ)*I))]
    change _ = cf (P.map X) s * cf (P.map Y) u
    rw [cx,cy,← exp_add]
    simp only [fromBlocks_mulVec,sumElim_dotProduct_sumElim,Sum.elim_comp_inl,Sum.elim_comp_inr,
      zero_mulVec,add_zero,zero_add,ofReal_add]
    ring_nf
  rw [indepFun_iff_map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable]
  have mR : Measurable fun z : ι ⊕ κ → ℝ => (z ∘ Sum.inl,z ∘ Sum.inr) := by
    refine Measurable.prodMk ?_ ?_ <;> exact measurable_pi_iff.mpr fun _ => by fun_prop
  have := congrArg (Measure.map fun z : ι ⊕ κ → ℝ => (z ∘ Sum.inl,z ∘ Sum.inr)) key
  rw [Measure.map_map mR mJ,Measure.map_map mR mE] at this
  simpa [Function.comp_def] using this

/-- prob.gaussian.vector.proof: the four parts, for the law `ν` of a random vector. -/
theorem vector [DecidableEq ι] :
    -- (a) existence, the mean and the covariances, uniqueness
    ((∀ (μ : ι → ℝ) (C : Matrix ι ι ℝ), C.PosSemidef → ∃! ν, IsGauss μ C ν) ∧
      ∀ (μ : ι → ℝ) (C : Matrix ι ι ℝ) ν, IsGauss μ C ν → IsProbabilityMeasure ν ∧
        C.PosSemidef ∧ (∀ i, MemLp (fun x : ι → ℝ => x i) 2 ν) ∧ (∀ i, ∫ x, x i ∂ν = μ i) ∧
        ∀ i j, ∫ x, (x i-μ i)*(x j-μ j) ∂ν = C i j) ∧
    -- (b) the characteristic function
    (∀ (μ : ι → ℝ) (C : Matrix ι ι ℝ) ν, IsGauss μ C ν → ∀ t : ι → ℝ,
      ∫ x, exp ((t ⬝ᵥ x : ℝ) * I) ∂ν = exp ((t ⬝ᵥ μ : ℝ) * I - (t ⬝ᵥ C *ᵥ t : ℝ)/2)) ∧
    -- (c) combinations of the coordinates; a normal law of variance 0 is a point mass
    (∀ ν : Measure (ι → ℝ), IsProbabilityMeasure ν →
      ((∃ μ C, IsGauss μ C ν) ↔ ∀ t : ι → ℝ, ∃ m v, ν.map (t ⬝ᵥ ·) = gaussianReal m v)) ∧
    -- (d) the density
    (∀ (μ : ι → ℝ) (C : Matrix ι ι ℝ) ν, IsGauss μ C ν → IsUnit C →
      ν = volume.withDensity fun x => ENNReal.ofReal
        (1/((2*Real.pi)^((Fintype.card ι:ℝ)/2)*√C.det) *
          Real.exp (-(1/2)*((x-μ) ⬝ᵥ C⁻¹ *ᵥ (x-μ))))) := by
  refine ⟨⟨fun μ C h => ?_,fun μ C ν h => ⟨h.prob,h.psd,?_⟩⟩,fun μ C ν h => h.cf,
    fun ν hν => ⟨?_,of_dots⟩,fun μ C ν h hC => density h ?_⟩
  · obtain ⟨ν,hν⟩ := exist μ h
    exact ⟨ν,hν,fun _ k => unique k hν⟩
  · obtain ⟨k,_,A,rfl,rfl⟩ := h
    exact ⟨fun i => (moments μ A i i).1,fun i => (moments μ A i i).2.1,
      fun i j => (moments μ A i j).2.2⟩
  · rintro ⟨μ,C,h⟩ t
    exact ⟨_,_,dot_normal h t⟩
  · exact ((isUnit_iff_isUnit_det C).mp hC).ne_zero
end
end Arche.Lessons.GaussianVectors.Vector
