import Mathlib

/-! Definitions for the atoms on Gaussian vectors, in the form of prob.gaussian.vector,
and the elementary facts on the standard law. -/

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped NNReal
namespace Arche.Lessons.GaussianVectors.Shared
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The law of a standard vector: independent coordinates, normal with mean 0 and variance 1. -/
abbrev stdLaw (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- prob.gaussian.vector, the definition: `ν` is the law of `μ + A Z` for a standard vector `Z`
in dimension `k ≥ 1` and a real matrix `A` with `A Aᵀ = C`. -/
def IsGauss (μ : ι → ℝ) (C : Matrix ι ι ℝ) (ν : Measure (ι → ℝ)) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ A : Matrix ι (Fin k) ℝ, A * Aᵀ = C ∧
    ν = (stdLaw (Fin k)).map fun z => μ + A *ᵥ z

/-- The characteristic function of a law on `ι → ℝ`. -/
def cf (ν : Measure (ι → ℝ)) (t : ι → ℝ) : ℂ := ∫ x, exp ((t ⬝ᵥ x : ℝ) * I) ∂ν

omit [Fintype ι] in
@[fun_prop] lemma measurable_affine (μ : ι → ℝ) (A : Matrix ι κ ℝ) :
    Measurable fun z : κ → ℝ => μ + A *ᵥ z := by
  unfold mulVec dotProduct; fun_prop

omit [Fintype ι] in
@[fun_prop] lemma measurable_mulVec (A : Matrix ι κ ℝ) :
    Measurable fun z : κ → ℝ => A *ᵥ z := by unfold mulVec dotProduct; fun_prop

@[fun_prop] lemma measurable_dot (t : ι → ℝ) : Measurable fun x : ι → ℝ => t ⬝ᵥ x := by
  unfold dotProduct; fun_prop

@[fun_prop] lemma continuous_dot (t : ι → ℝ) : Continuous fun x : ι → ℝ => t ⬝ᵥ x := by
  unfold dotProduct; fun_prop

omit [Fintype ι] in
instance (μ : ι → ℝ) (A : Matrix ι κ ℝ) :
    IsProbabilityMeasure ((stdLaw κ).map fun z => μ + A *ᵥ z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_affine μ A).aemeasurable).mpr inferInstance

omit [Fintype ι] in
lemma IsGauss.prob {μ : ι → ℝ} {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (h : IsGauss μ C ν) :
    IsProbabilityMeasure ν := by obtain ⟨k,_,A,_,rfl⟩ := h; infer_instance

/-- The characteristic function of a standard vector, by independence. -/
lemma cf_std (s : κ → ℝ) : cf (stdLaw κ) s = exp (-(s ⬝ᵥ s : ℝ)/2) := by
  have e (z : κ → ℝ) : exp ((s ⬝ᵥ z : ℝ) * I) = ∏ j, exp (s j * z j * I) := by
    rw [← exp_sum]; simp [dotProduct,Finset.sum_mul]
  simp_rw [cf,e]
  rw [integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => exp (s j * x * I))]
  simp_rw [← charFun_apply_real,charFun_gaussianReal,← exp_sum]
  congr 1
  simp [dotProduct,Finset.sum_div,pow_two,neg_div]

/-- The characteristic function of the law of `μ + A Z`, for any law of `Z`. -/
lemma cf_affine (ν : Measure (κ → ℝ)) (μ : ι → ℝ) (A : Matrix ι κ ℝ) (t : ι → ℝ) :
    cf (ν.map fun z => μ + A *ᵥ z) t = exp ((t ⬝ᵥ μ : ℝ) * I) * cf ν (Aᵀ *ᵥ t) := by
  rw [cf,integral_map (by fun_prop) (by fun_prop),cf,← integral_const_mul]
  congr 1; funext z
  rw [← exp_add,dotProduct_add,dotProduct_mulVec,← mulVec_transpose]
  push_cast; ring_nf

lemma cf_neg (ν : Measure (ι → ℝ)) (t : ι → ℝ) :
    cf ν (-t) = ∫ x, exp (-(t ⬝ᵥ x : ℝ) * I) ∂ν := by simp [cf]

/-- First and second moments of a standard vector. -/
lemma std_mean (j : κ) : ∫ z, z j ∂stdLaw κ = 0 := by
  rw [integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (f := fun x : ℝ => x)
    (by fun_prop)]
  simp

lemma std_memLp (j : κ) (p : ℝ≥0) : MemLp (fun z : κ → ℝ => z j) p (stdLaw κ) :=
  (memLp_id_gaussianReal p).comp_measurePreserving
    (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) j)

lemma std_cov [DecidableEq κ] (j l : κ) :
    ∫ z, z j * z l ∂stdLaw κ = if j = l then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (f := fun x : ℝ => x*x)
      (by fun_prop)]
    have := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    simpa [pow_two] using this.symm
  · have ind := (iIndepFun_pi (μ := fun _ : κ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => by fun_prop).indepFun h
    have := ind.integral_mul_eq_mul_integral
      (measurable_pi_apply j).aestronglyMeasurable (measurable_pi_apply l).aestronglyMeasurable
    simpa [std_mean] using this

/-- The law of a vector with independent normal coordinates of one variance `v ≠ 0`
has the product of the densities as its density. -/
lemma pi_gauss_density (m : κ → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun j => gaussianReal (m j) v) = (volume : Measure (κ → ℝ)).withDensity
      fun z => ENNReal.ofReal (∏ j, gaussianPDFReal (m j) v (z j)) := by
  apply Measure.pi_eq
  intro s hs
  have pos (j : κ) (x : ℝ) := gaussianPDFReal_nonneg (m j) v x
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod fun j => (integrable_gaussianPDFReal (m j) v).restrict)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun j _ => pos j _),
    integral_fintype_prod_eq_prod (f := fun j => gaussianPDFReal (m j) v),
    ENNReal.ofReal_prod_of_nonneg fun j _ => integral_nonneg (pos j)]
  exact Finset.prod_congr rfl fun j _ => (gaussianReal_apply_eq_integral _ hv _).symm
end
end Arche.Lessons.GaussianVectors.Shared
