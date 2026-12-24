import Arche.Lessons.HardySpaces.Poisson
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The singular part has no influence on Szegő's infimum

Step 4 of `ana.hardy.szego.proof`: the infimum of `∫ |p|² dμ` over the polynomials with `p(0) = 1`
does not change if the singular part of `μ` is removed. It is used by `Szego.lean`.
-/

open MeasureTheory Filter Topology Set Complex ComplexConjugate Polynomial
open scoped ENNReal NNReal Real InnerProductSpace

namespace Arche.Lessons.HardySpaces.Singular
noncomputable section

/-! ### Positive measures as complex measures -/

/-- A finite positive measure as a complex measure. -/
def cm (ρ : Measure Circle) [IsFiniteMeasure ρ] : ComplexMeasure Circle :=
  ρ.toSignedMeasure.mapRange ofRealCLM.toLinearMap.toAddMonoidHom ofRealCLM.continuous

lemma cm_apply (ρ : Measure Circle) [IsFiniteMeasure ρ] {A : Set Circle} (hA : MeasurableSet A) :
    cm ρ A = (ρ.real A : ℂ) := by
  simp [cm, VectorMeasure.mapRange_apply, Measure.toSignedMeasure_apply_measurable hA]

lemma cint_cm (ρ : Measure Circle) [IsFiniteMeasure ρ] {h : Circle → ℂ} (ch : Continuous h) :
    cint (cm ρ) h = ∫ ζ, h ζ ∂ρ := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn ch.continuousOn
  have i1 : (cm ρ).Integrable h := Integrable.of_bound ch.aestronglyMeasurable K
    (ae_of_all _ fun ζ => hK ζ (mem_univ ζ))
  have fin : IsFiniteMeasure ρ.toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]; infer_instance
  have i2 : ρ.toSignedMeasure.Integrable h := Integrable.of_bound ch.aestronglyMeasurable K
    (ae_of_all _ fun ζ => hK ζ (mem_univ ζ))
  rw [← VectorMeasure.integral_toSignedMeasure, cint, VectorMeasure.integral_eq_setToFun_transpose i1,
    VectorMeasure.integral_eq_setToFun_transpose i2]
  have e : (cm ρ).transpose (ContinuousLinearMap.mul ℝ ℂ) =
      ρ.toSignedMeasure.transpose (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext A hA x
    simp [VectorMeasure.transpose, cm, VectorMeasure.mapRange_apply, mul_comm, hA]
  simp only [e]

/-- Part (d) of `ana.hardy.poisson` for positive measures: they are determined by their
coefficients. -/
lemma same {ρ σ : Measure Circle} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ∀ n : ℤ, ∫ ζ, (ζ : ℂ) ^ n ∂ρ = ∫ ζ, (ζ : ℂ) ^ n ∂σ) {A : Set Circle}
    (hA : MeasurableSet A) : ρ.real A = σ.real A := by
  have := Poisson.determined_coeff (μ := cm ρ) (ν := cm σ) fun n => by
    rw [cint_cm ρ (Series.cont_zpow n), cint_cm σ (Series.cont_zpow n), h n]
  have := congrArg (fun κ : ComplexMeasure Circle => κ A) this
  simp only [cm_apply _ hA] at this
  exact_mod_cast this

/-! ### The infimum -/

/-- `d(ν)`: the infimum of `∫ |p|² dν` over the polynomials with `p(0) = 1`. -/
def d (ν : Measure Circle) : ℝ := ⨅ p : {p : ℂ[X] // p.eval 0 = 1}, ∫ ζ : Circle, ‖p.1.eval (ζ : ℂ)‖ ^ 2 ∂ν

instance : Nonempty {p : ℂ[X] // p.eval 0 = 1} := ⟨⟨1, by simp⟩⟩

lemma d_le (ν : Measure Circle) {p : ℂ[X]} (h : p.eval 0 = 1) : d ν ≤ ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂ν :=
  ciInf_le (f := fun p : {p : ℂ[X] // p.eval 0 = 1} => ∫ ζ : Circle, ‖p.1.eval (ζ : ℂ)‖ ^ 2 ∂ν)
    ⟨0, by rintro _ ⟨p, rfl⟩; exact integral_nonneg fun _ => by positivity⟩ ⟨p, h⟩

lemma le_d {ν : Measure Circle} {c : ℝ}
    (h : ∀ p : ℂ[X], p.eval 0 = 1 → c ≤ ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂ν) : c ≤ d ν :=
  le_ciInf fun p => h p.1 p.2

lemma poly_int (ν : Measure Circle) [IsFiniteMeasure ν] (p : ℂ[X]) :
    Integrable (fun ζ : Circle => ‖p.eval (ζ : ℂ)‖ ^ 2) ν := cont_int (by fun_prop) ν

lemma d_mono {ν μ : Measure Circle} [IsFiniteMeasure μ] (h : ν ≤ μ) : d ν ≤ d μ :=
  le_d fun p hp => (d_le ν hp).trans
    (integral_mono_measure h (ae_of_all _ fun _ => by positivity) (poly_int μ p))

/-! ### The projection -/

variable (μ : Measure Circle) [IsFiniteMeasure μ]

lemma memP (p : ℂ[X]) : MemLp (fun ζ : Circle => p.eval (ζ : ℂ)) 2 μ := by
  have ch : Continuous fun ζ : Circle => p.eval (ζ : ℂ) := by fun_prop
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn ch.continuousOn
  exact MemLp.of_bound ch.aestronglyMeasurable K (ae_of_all _ fun ζ => hK ζ (mem_univ ζ))

/-- A polynomial as an element of `L²(μ)`. -/
def φ : ℂ[X] →ₗ[ℂ] Lp ℂ 2 μ where
  toFun p := (memP μ p).toLp
  map_add' p q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ζ => by simp)
  map_smul' c p := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ζ => by simp)

lemma φ_coe (p : ℂ[X]) : φ μ p =ᵐ[μ] fun ζ : Circle => p.eval (ζ : ℂ) := (memP μ p).coeFn_toLp

variable {μ}

omit [IsFiniteMeasure μ] in
lemma sq_norm (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ ζ, ‖g ζ‖ ^ 2 ∂μ := by
  have := congrArg re (L2.inner_def (𝕜 := ℂ) g g)
  rw [inner_self_eq_norm_sq_to_K] at this
  have e : ∫ ζ, ⟪g ζ, g ζ⟫_ℂ ∂μ = ((∫ ζ, ‖g ζ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [e] at this
  exact_mod_cast this

lemma φ_norm (p : ℂ[X]) : ‖φ μ p‖ ^ 2 = ∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂μ := by
  rw [sq_norm]
  exact integral_congr_ae ((φ_coe μ p).mono fun ζ h => by simp only [h])

variable (μ) in
/-- The closure `K` in `L²(μ)` of the polynomials with `p(0) = 0`. -/
def K : Submodule ℂ (Lp ℂ 2 μ) := ((LinearMap.ker (Polynomial.leval (0 : ℂ))).map (φ μ)).topologicalClosure

instance : CompleteSpace (K μ) := inferInstanceAs (CompleteSpace (Submodule.topologicalClosure _))

lemma φ_mem {p : ℂ[X]} (h : p.eval 0 = 0) : φ μ p ∈ K μ :=
  Submodule.le_topologicalClosure _ ⟨p, by simpa using h, rfl⟩

/-- A closed set that contains the polynomials with `p(0) = 0` contains `K`. -/
lemma K_ind {A : Set (Lp ℂ 2 μ)} (c : IsClosed A) (h : ∀ p : ℂ[X], p.eval 0 = 0 → φ μ p ∈ A)
    {k : Lp ℂ 2 μ} (hk : k ∈ K μ) : k ∈ A := by
  refine closure_minimal ?_ c hk
  rintro _ ⟨p, hp, rfl⟩
  exact h p (by simpa using hp)

variable (μ) in
/-- The element of `1 + K` that is orthogonal to `K`. -/
def G : Lp ℂ 2 μ := φ μ 1 - (K μ).starProjection (φ μ 1)

lemma G_orth {k : Lp ℂ 2 μ} (hk : k ∈ K μ) : ⟪G μ, k⟫_ℂ = 0 :=
  Submodule.inner_left_of_mem_orthogonal hk ((K μ).sub_starProjection_mem_orthogonal _)

lemma d_le_G : d μ ≤ ‖G μ‖ ^ 2 := by
  refine K_ind (A := {k | d μ ≤ ‖φ μ 1 - k‖ ^ 2}) (isClosed_le (by fun_prop) (by fun_prop))
    (fun p hp => ?_) ((K μ).starProjection_apply_mem (φ μ 1))
  rw [mem_ofPred_eq, ← map_sub, φ_norm]
  exact d_le μ (by simp [hp])

/-- `∫ p conj G dμ = ∫ |G|² dμ` for `p(0) = 1`. -/
lemma G_poly {p : ℂ[X]} (h : p.eval 0 = 1) : ⟪G μ, φ μ p⟫_ℂ = (‖G μ‖ ^ 2 : ℝ) := by
  have e : φ μ p = G μ + ((K μ).starProjection (φ μ 1) + φ μ (p - 1)) := by
    rw [map_sub, G]; abel
  rw [e, inner_add_right, G_orth ((K μ).add_mem ((K μ).starProjection_apply_mem _)
    (φ_mem (by simp [h]))), add_zero, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma G_meas : AEStronglyMeasurable (G μ) μ := Lp.aestronglyMeasurable _

/-- `∫ ζ^n |G|² dμ = 0` for `n ≥ 1`. -/
lemma G_pos {n : ℕ} (hn : 1 ≤ n) : ∫ ζ : Circle, (ζ : ℂ) ^ n * (‖G μ ζ‖ ^ 2 : ℝ) ∂μ = 0 := by
  have mW : MemLp (fun ζ : Circle => conj (ζ : ℂ) ^ n * G μ ζ) 2 μ := by
    refine (Lp.memLp (G μ)).of_le (Continuous.aestronglyMeasurable (by fun_prop) |>.mul G_meas)
      (ae_of_all _ fun ζ => ?_)
    simp
  let W := mW.toLp
  have pair (g : Lp ℂ 2 μ) : ⟪W, g⟫_ℂ = ∫ ζ : Circle, (ζ : ℂ) ^ n * (g ζ * conj (G μ ζ)) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (mW.coeFn_toLp.mono fun ζ h => ?_)
    simp only [W, RCLike.inner_apply, h, map_mul, map_pow, conj_conj]
    ring
  have zero : ∀ p : ℂ[X], ⟪W, φ μ p⟫_ℂ = 0 := fun p => by
    rw [← G_orth (μ := μ) (φ_mem (p := X ^ n * p) (by simp [show n ≠ 0 by omega])), pair, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ_coe μ p, φ_coe μ (X ^ n * p)] with ζ h1 h2
    simp only [RCLike.inner_apply, h1, h2, eval_mul, eval_pow, eval_X]
    ring
  have hG : ⟪W, G μ⟫_ℂ = 0 := by
    rw [G, inner_sub_right, zero, zero_sub, neg_eq_zero]
    exact K_ind (A := {k | ⟪W, k⟫_ℂ = 0}) (isClosed_eq (by fun_prop) continuous_const)
      (fun p _ => zero p) ((K μ).starProjection_apply_mem _)
  rw [pair] at hG
  rw [← hG]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [mul_conj, normSq_eq_norm_sq]

lemma G_zpow {n : ℤ} (hn : n ≠ 0) : ∫ ζ : Circle, (ζ : ℂ) ^ n * (‖G μ ζ‖ ^ 2 : ℝ) ∂μ = 0 := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using G_pos (μ := μ) (n := k) (by omega)
  · have := congrArg conj (G_pos (μ := μ) (n := k) (by omega))
    rw [← integral_conj, map_zero] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [map_mul, map_pow, conj_ofReal, zpow_neg, zpow_natCast, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv, inv_pow]

variable (μ) in
/-- The measure `|G|² dμ`. -/
def ρ : Measure Circle := μ.withDensity fun ζ => ENNReal.ofReal (‖G μ ζ‖ ^ 2)

lemma G_sq_int : Integrable (fun ζ => ‖G μ ζ‖ ^ 2) μ := (Lp.memLp (G μ)).integrable_norm_pow two_ne_zero

instance : IsFiniteMeasure (ρ μ) := isFiniteMeasure_withDensity_ofReal G_sq_int.2

lemma ρ_int (n : ℤ) : ∫ ζ : Circle, (ζ : ℂ) ^ n ∂(ρ μ) =
    ∫ ζ : Circle, (ζ : ℂ) ^ n * (‖G μ ζ‖ ^ 2 : ℝ) ∂μ := by
  rw [ρ, integral_withDensity_eq_integral_toReal_smul₀
    (G_sq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg ‖G μ ζ‖), real_smul, mul_comm]

/-- `|G|² dμ = d dm`. -/
lemma ρ_eq {A : Set Circle} (hA : MeasurableSet A) : (ρ μ).real A = ‖G μ‖ ^ 2 * m.real A := by
  let c : ℝ≥0 := ⟨‖G μ‖ ^ 2, by positivity⟩
  have := same (ρ := ρ μ) (σ := c • m) (fun n => by
    rw [ρ_int, integral_smul_nnreal_measure]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [zpow_zero, one_mul, integral_const, probReal_univ, one_smul]
      rw [integral_complex_ofReal, ← sq_norm]
      rw [NNReal.smul_def, real_smul, mul_one]
      rfl
    · rw [G_zpow hn]
      have : ∫ ζ : Circle, (ζ : ℂ) ^ n ∂m = 0 := by
        have := Series.mono n
        rwa [ite_eq_right hn] at this
      rw [this, smul_zero]) hA
  rw [this, measureReal_nnreal_smul_apply]
  rfl

/-- `G` vanishes almost everywhere for a singular part of `μ`. -/
lemma G_sing {σ : Measure Circle} (hσ : σ ≤ μ) (hs : σ ⟂ₘ m) : ∀ᵐ ζ ∂σ, G μ ζ = 0 := by
  obtain ⟨N, mN, h1, h2⟩ := hs
  have z : ρ μ Nᶜ = 0 := by
    have := ρ_eq (μ := μ) mN.compl
    rw [show m.real Nᶜ = 0 by simp [Measure.real, h2], mul_zero] at this
    exact (measureReal_eq_zero_iff).mp this
  rw [ρ, withDensity_apply _ mN.compl, lintegral_eq_zero_iff'
    (G_sq_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict)] at z
  have a := ae_mono hσ (ae_imp_of_ae_restrict z)
  have b : ∀ᵐ ζ ∂σ, ζ ∈ Nᶜ := by rwa [ae_iff, show {ζ | ¬ ζ ∈ Nᶜ} = N by ext; simp]
  filter_upwards [a, b] with ζ h3 h4
  have := h3 h4
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
  have : ‖G μ ζ‖ ^ 2 = 0 := le_antisymm this (sq_nonneg _)
  simpa using this

/-- Step 4: only the absolutely continuous part matters. -/
theorem singular {ν σ : Measure Circle} (h : μ = ν + σ) (hs : σ ⟂ₘ m) : d μ = d ν := by
  have hν : ν ≤ μ := h ▸ Measure.le_add_right le_rfl
  have hσ : σ ≤ μ := h ▸ Measure.le_add_left le_rfl
  refine le_antisymm (le_d fun p hp => ?_) (d_mono hν)
  refine d_le_G.trans ?_
  have iG := G_sq_int (μ := μ)
  have ip := poly_int μ p
  have key : ((‖G μ‖ ^ 2 : ℝ) : ℂ) = ∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂ν := by
    have ii : Integrable (fun ζ : Circle => p.eval (ζ : ℂ) * conj (G μ ζ)) μ := by
      refine ((iG.add ip).mono' (Continuous.aestronglyMeasurable (by fun_prop) |>.mul
        (continuous_conj.comp_aestronglyMeasurable G_meas)) (ae_of_all _ fun ζ => ?_))
      simp only [norm_mul, RCLike.norm_conj, Pi.add_apply]
      nlinarith [sq_nonneg (‖p.eval (ζ : ℂ)‖ - ‖G μ ζ‖), sq_nonneg ‖p.eval (ζ : ℂ)‖, sq_nonneg ‖G μ ζ‖]
    have e : ∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂μ =
        ∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂ν +
          ∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂σ := by
      conv_lhs => rw [show (∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂μ) =
        ∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂(ν + σ) from
          congrArg (fun κ => ∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂κ) h]
      exact integral_add_measure (ii.mono_measure hν) (ii.mono_measure hσ)
    rw [← G_poly hp, L2.inner_def, ← add_zero (∫ ζ : Circle, p.eval (ζ : ℂ) * conj (G μ ζ) ∂ν),
      ← integral_eq_zero_of_ae ((G_sing hσ hs).mono fun ζ h => by
        simp only [h, map_zero, mul_zero, Pi.zero_apply] :
        (fun ζ : Circle => p.eval (ζ : ℂ) * conj (G μ ζ)) =ᵐ[σ] 0), ← e]
    refine integral_congr_ae ((φ_coe μ p).mono fun ζ h => ?_)
    simp only [RCLike.inner_apply, h]
  have n0 : 0 ≤ ‖G μ‖ ^ 2 := by positivity
  have b1 : ‖G μ‖ ^ 2 ≤ ∫ ζ : Circle, (‖p.eval (ζ : ℂ)‖ ^ 2 + ‖G μ ζ‖ ^ 2) / 2 ∂ν := by
    have : ‖G μ‖ ^ 2 = ‖((‖G μ‖ ^ 2 : ℝ) : ℂ)‖ := by rw [norm_real, Real.norm_of_nonneg n0]
    rw [this, key]
    refine norm_integral_le_of_norm_le (((ip.add iG).div_const 2).mono_measure hν)
      (ae_of_all _ fun ζ => ?_)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖p.eval (ζ : ℂ)‖ - ‖G μ ζ‖)]
  rw [integral_div, integral_add (ip.mono_measure hν) (iG.mono_measure hν)] at b1
  have b2 : ∫ ζ, ‖G μ ζ‖ ^ 2 ∂ν ≤ ‖G μ‖ ^ 2 := by
    rw [sq_norm]; exact integral_mono_measure hν (ae_of_all _ fun _ => by positivity) iG
  linarith

end
end Arche.Lessons.HardySpaces.Singular
