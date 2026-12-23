import Arche.Lessons.LinearOde.SplitExponential

/-!
When all solutions of `x' = A x` tend to zero: three equivalent conditions, and for a real matrix the
matrix `P = ∫₀^∞ exp(tA)ᵀ exp(tA) dt`. The norm of a matrix is the operator norm for the maximum norm
of vectors; all norms of matrices are equivalent, so the choice changes only the constant `C`.
-/

open Matrix NormedSpace Set Filter MeasureTheory Topology
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.LinearOde.Stability
open Exponential SplitExponential
variable {n : ℕ}

/-- Condition (1): every eigenvalue has a negative real part. -/
def Negative (A : M n) : Prop := ∀ μ : ℂ, Eigenvalue A μ → μ.re < 0

/-- Condition (2): the exponential decreases exponentially. -/
def Decays (A : M n) : Prop :=
  ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖exp (t • A)‖ ≤ C * Real.exp (-(α * t))

/-- Condition (3): every solution of `x' = A x` tends to `0`. -/
def DiesOut (A : M n) : Prop :=
  ∀ x : ℝ → V n, (∀ t, HasDerivAt x (A *ᵥ x t) t) → Tendsto x atTop (𝓝 0)

/-- Step 1. (1) implies (2). -/
theorem decays_of_negative {A : M n} (h : Negative A) : Decays A := by
  obtain ⟨S, d, N, hs⟩ := exists_split A
  -- all real parts are less than `-2α`
  obtain ⟨α, hα, dα⟩ : ∃ α > 0, ∀ i, (d i).re < -(2 * α) := by
    have ev : ∀ᶠ α : ℝ in 𝓝[>] 0, ∀ i, (d i).re < -(2 * α) := by
      refine eventually_all.mpr fun i => nhdsWithin_le_nhds ?_
      have c : ContinuousAt (fun α : ℝ => -(2 * α)) 0 := by fun_prop
      exact c.eventually_const_lt (by simpa using h _ (hs.eigenvalue i))
    obtain ⟨α, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨α, h2, h1⟩
  obtain ⟨C₂, C₂0, hC₂⟩ := nilpotent_bounded hs.nil hα
  let C₁ := ‖S.val‖ * ‖S.inv‖
  have big : ∀ t : ℝ, 0 ≤ t →
      ‖exp (t • (S.val * diagonal d * S.inv))‖ ≤ C₁ * Real.exp (-(2 * α * t)) := by
    intro t ht
    have mid : ‖diagonal fun i => Complex.exp (t * d i)‖ ≤ Real.exp (-(2 * α * t)) := by
      rw [linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
      intro i
      rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_ofReal_mul]
      nlinarith [dα i]
    rw [exp_diagonalisable]
    calc _ ≤ ‖S.val‖ * Real.exp (-(2 * α * t)) * ‖S.inv‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left mid (norm_nonneg _)))
            (norm_nonneg _))
      _ = _ := by simp only [C₁]; ring
  refine ⟨C₁ * C₂ + 1, by positivity, α, hα, fun t ht => ?_⟩
  rw [hs.exp_eq t]
  have e : Real.exp (-(2 * α * t)) = Real.exp (-(α * t)) * Real.exp (-(α * t)) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ C₁ * Real.exp (-(2 * α * t)) * ‖exp (t • N)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (big t ht) (norm_nonneg _))
    _ = C₁ * Real.exp (-(α * t)) * (Real.exp (-(α * t)) * ‖exp (t • N)‖) := by rw [e]; ring
    _ ≤ C₁ * Real.exp (-(α * t)) * C₂ := by gcongr; exact hC₂ t ht
    _ ≤ (C₁ * C₂ + 1) * Real.exp (-(α * t)) := by nlinarith [Real.exp_pos (-(α * t))]

/-- An exponential with a negative rate tends to `0`. -/
lemma rate {α : ℝ} (hα : 0 < α) (C : ℝ) :
    Tendsto (fun t : ℝ => C * Real.exp (-(α * t))) atTop (𝓝 0) := by
  have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hα)).const_mul C
  rwa [mul_zero] at this

/-- Step 2. (2) implies (3): a solution is `exp (tA) x(0)`. -/
theorem diesOut_of_decays {A : M n} (h : Decays A) : DiesOut A := by
  obtain ⟨C, -, α, hα, hC⟩ := h
  intro x dx
  have e : x = fun t => exp (t • A) *ᵥ x 0 := by
    simpa using (initialValue A 0 (x 0)).2.2 x rfl dx
  have r := rate hα (C * ‖x 0‖)
  refine squeeze_zero_norm' ?_ r
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [congrFun e t]
  calc _ ≤ ‖exp (t • A)‖ * ‖x 0‖ := linfty_opNorm_mulVec _ _
    _ ≤ C * Real.exp (-(α * t)) * ‖x 0‖ := by gcongr; exact hC t ht
    _ = _ := by ring

/-- Step 2. (3) implies (1): look at the solution `e^{μt} v`. -/
theorem negative_of_diesOut {A : M n} (h : DiesOut A) : Negative A := by
  rintro μ ⟨v, v0, hv⟩
  have sol : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (s * μ) • v)
      (A *ᵥ Complex.exp (t * μ) • v) t := by
    intro t
    rw [mulVec_smul, hv, smul_smul]
    have d := ((hasDerivAt_id' t).ofReal_comp.mul_const μ).cexp.smul_const v
    simpa using d
  have lim := (h _ sol).norm
  rw [norm_zero] at lim
  by_contra! c
  have far : ∀ᶠ t : ℝ in atTop, ‖v‖ ≤ ‖Complex.exp (t * μ) • v‖ := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_smul, Complex.norm_exp, Complex.re_ofReal_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  exact absurd (ge_of_tendsto lim far) (not_le.mpr (norm_pos_iff.mpr v0))

/-! ### Step 3: the matrix `P` of a real matrix -/

-- The topology of matrices is taken from the norm from here on, as the integral needs it.
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

abbrev RM (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- A real matrix as a complex matrix. -/
def complex (R : RM n) : M n := R.map Complex.ofReal

/-- The integrand `exp(tA)ᵀ exp(tA)`. -/
def integrand (R : RM n) (t : ℝ) : RM n := (exp (t • R))ᵀ * exp (t • R)

/-- `P = ∫₀^∞ exp(tA)ᵀ exp(tA) dt`. -/
def P (R : RM n) : RM n := ∫ t in Ioi (0 : ℝ), integrand R t

lemma exp_complex (R : RM n) (t : ℝ) : exp (t • complex R) = complex (exp (t • R)) := by
  have c : Continuous (Complex.ofRealHom.mapMatrix : RM n →+* M n) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  refine Eq.trans ?_ (map_exp (Complex.ofRealHom.mapMatrix : RM n →+* M n) c (t • R)).symm
  congr 1
  ext i j
  simp [complex]

/-- (2) for the real exponential. -/
lemma real_decays {R : RM n} (h : Decays (complex R)) :
    ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖exp (t • R)‖ ≤ C * Real.exp (-(α * t)) := by
  obtain ⟨C, C0, α, α0, hC⟩ := h
  refine ⟨C, C0, α, α0, fun t ht => le_of_eq_of_le ?_ (hC t ht)⟩
  refine Eq.trans ?_ (congrArg norm (exp_complex R t)).symm
  simp only [complex, linfty_opNorm_def, map_apply, Complex.nnNorm_real]

/-- `d/dt (exp(tA)ᵀ exp(tA)) = Aᵀ exp(tA)ᵀ exp(tA) + exp(tA)ᵀ exp(tA) A`. -/
lemma integrand_deriv (R : RM n) (t : ℝ) :
    HasDerivAt (integrand R) (Rᵀ * integrand R t + integrand R t * R) t := by
  have tr : ∀ s : ℝ, (exp (s • R))ᵀ = exp (s • Rᵀ) := fun s => by
    rw [← transpose_smul]
    exact (exp_transpose _).symm
  have d := (differentiate Rᵀ t).1.fun_mul (differentiate R t).1
  rw [(differentiate Rᵀ t).2] at d
  have e : integrand R = fun s => exp (s • Rᵀ) * exp (s • R) := funext fun s => by
    rw [integrand, tr]
  rw [e]
  simpa only [mul_assoc] using d

/-- The integrand is at most a constant times `e^{-2αt}`. -/
lemma integrand_bound {R : RM n} (h : Decays (complex R)) :
    ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖integrand R t‖ ≤ C * Real.exp (-(α * t)) := by
  obtain ⟨C, C0, α, α0, hC⟩ := real_decays h
  let L : RM n →L[ℝ] RM n :=
    (transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  refine ⟨(‖L‖ + 1) * C * C, by positivity, 2 * α, by positivity, fun t ht => ?_⟩
  have b := hC t ht
  have e : Real.exp (-(2 * α * t)) = Real.exp (-(α * t)) * Real.exp (-(α * t)) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ ‖(exp (t • R))ᵀ‖ * ‖exp (t • R)‖ := norm_mul_le _ _
    _ ≤ ‖L‖ * ‖exp (t • R)‖ * ‖exp (t • R)‖ := by gcongr; exact L.le_opNorm _
    _ ≤ (‖L‖ + 1) * (C * Real.exp (-(α * t))) * (C * Real.exp (-(α * t))) := by
        gcongr
        linarith
    _ = _ := by rw [e]; ring

/-- The integral converges. -/
lemma integrable {R : RM n} (h : Decays (complex R)) : IntegrableOn (integrand R) (Ioi 0) := by
  obtain ⟨C, -, α, α0, hC⟩ := integrand_bound h
  have c : Continuous (integrand R) :=
    continuous_iff_continuousAt.mpr fun t => (integrand_deriv R t).continuousAt
  have g : IntegrableOn (fun t => C * Real.exp (-α * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 α0).const_mul C
  refine g.mono' c.aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
  simpa using hC t (le_of_lt ht)

/-- `xᵀ P x = ∫₀^∞ |exp(tA) x|² dt`, with an integrable function. -/
lemma quadratic {R : RM n} (h : Decays (complex R)) (x : Fin n → ℝ) :
    IntegrableOn (fun t : ℝ => ∑ i, (exp (t • R) *ᵥ x) i ^ 2) (Ioi 0) ∧
    x ⬝ᵥ P R *ᵥ x = ∫ t in Ioi (0 : ℝ), ∑ i, (exp (t • R) *ᵥ x) i ^ 2 := by
  let q : RM n →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ x).comp ((mulVecBilin ℝ ℝ).flip x)
  have e : ∀ t, q.toContinuousLinearMap (integrand R t) = ∑ i, (exp (t • R) *ᵥ x) i ^ 2 := by
    intro t
    change x ⬝ᵥ ((exp (t • R))ᵀ * exp (t • R)) *ᵥ x = _
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  constructor
  · have i := q.toContinuousLinearMap.integrable_comp (integrable h)
    simp only [e] at i
    exact i
  · have i := q.toContinuousLinearMap.integral_comp_comm (integrable h)
    simp only [e] at i
    exact i.symm

/-- Step 3. The matrix `P` has the properties. -/
theorem matrix_P {R : RM n} (h : Negative (complex R)) :
    IntegrableOn (integrand R) (Ioi 0) ∧ (P R)ᵀ = P R ∧
    (∀ x : Fin n → ℝ, x ⬝ᵥ P R *ᵥ x = ∫ t in Ioi (0 : ℝ), ∑ i, (exp (t • R) *ᵥ x) i ^ 2) ∧
    (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ P R *ᵥ x) ∧ Rᵀ * P R + P R * R = -1 := by
  have hd := decays_of_negative h
  have int := integrable hd
  refine ⟨int, ?_, fun x => (quadratic hd x).2, fun x x0 => ?_, ?_⟩
  · let L : RM n →L[ℝ] RM n :=
      (transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    refine (L.integral_comp_comm int).symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    change (integrand R t)ᵀ = integrand R t
    rw [integrand, transpose_mul, transpose_transpose]
  · obtain ⟨i, e⟩ := quadratic hd x
    have pos : ∀ t : ℝ, 0 < ∑ i, (exp (t • R) *ᵥ x) i ^ 2 := by
      intro t
      have nz : exp (t • R) *ᵥ x ≠ 0 := by
        intro z
        apply x0
        have := congrArg (exp (-(t • R)) *ᵥ ·) z
        simp only [mulVec_mulVec, mulVec_zero] at this
        rw [show exp (-(t • R)) * exp (t • R) = 1 from (inversePair (t • R)).2, one_mulVec] at this
        exact this
      obtain ⟨j, hj⟩ := Function.ne_iff.mp nz
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by
        rw [Pi.zero_apply] at hj; positivity⟩
    rw [e, integral_pos_iff_support_of_nonneg (fun t => (pos t).le) i,
      Function.support_eq_univ fun t => (pos t).ne', Measure.restrict_apply_univ, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · obtain ⟨C, -, α, α0, hC⟩ := integrand_bound hd
    have lim : Tendsto (integrand R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (rate α0 C)
      filter_upwards [eventually_ge_atTop 0] with t ht using hC t ht
    have l := int.const_mul Rᵀ
    have r := int.mul_const R
    have ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (fun t _ => integrand_deriv R t) (l.add r) lim
    rw [integral_add l r, integral_const_mul_of_integrable int,
      integral_mul_const_of_integrable int] at ftc
    simpa [integrand, P] using ftc

/-- ana.ode.stability.proof. The three conditions are equivalent, and if they hold and the matrix is
real, then the integral `P` converges and is a symmetric positive definite matrix with
`AᵀP + PA = -1`. -/
theorem stability (A : M n) :
    (Negative A ↔ Decays A) ∧ (Decays A ↔ DiesOut A) ∧
    ∀ R : RM n, A = complex R → Negative A →
      IntegrableOn (fun t : ℝ => (exp (t • R))ᵀ * exp (t • R)) (Ioi 0) ∧
      ∃ P : RM n, P = ∫ t in Ioi (0 : ℝ), (exp (t • R))ᵀ * exp (t • R) ∧
        Pᵀ = P ∧ (∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ P *ᵥ x) ∧ Rᵀ * P + P * R = -1 := by
  refine ⟨⟨decays_of_negative, fun h => negative_of_diesOut (diesOut_of_decays h)⟩,
    ⟨diesOut_of_decays, fun h => decays_of_negative (negative_of_diesOut h)⟩, ?_⟩
  rintro R rfl h
  obtain ⟨i, s, -, p, e⟩ := matrix_P h
  exact ⟨i, P R, rfl, s, p, e⟩

end Arche.Lessons.LinearOde.Stability
