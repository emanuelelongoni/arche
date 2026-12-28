import Arche.Lessons.Astra.ProbFamilies1.Convex
import Arche.Lessons.Astra.ProbFamilies1.Moments

namespace Arche.Lessons.Astra.ProbFamilies1.Derivatives
open Shared MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

variable {X : Type*} [MeasurableSpace X] {d : ℕ} (μ : Measure X) (T : X → Fin d → ℝ)

def p (η : Fin d → ℝ) (x : X) := Real.exp (η ⬝ᵥ T x - A μ T η)
def P (η : Fin d → ℝ) := μ.withDensity fun x => ENNReal.ofReal (p μ T η x)
def E (η : Fin d → ℝ) (i : Fin d) := ∫ x, T x i ∂P μ T η
def partialD (i : Fin d) (f : (Fin d → ℝ) → ℝ) (η : Fin d → ℝ) :=
  fderiv ℝ f η (Pi.single i (1 : ℝ))

def mean {n : ℕ} (x : Fin n → X) := (n : ℝ)⁻¹ • ∑ i, T (x i)
def L {n : ℕ} (x : Fin n → X) (η : Fin d → ℝ) := ∑ i, Real.log (p μ T η (x i))

def form (v : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)

lemma form_apply (v w : Fin d → ℝ) : form v w = w ⬝ᵥ v := by
  simp [form, _root_.sum_apply, dotProduct, mul_comm]

lemma form_single (v : Fin d → ℝ) (i : Fin d) : form v (Pi.single i 1) = v i := by
  simp [form_apply, dotProduct, Pi.single_apply]

variable {μ T} {η : Fin d → ℝ}

lemma p_eq (hμ : 0 < μ univ) (he : η ∈ H μ T) (x : X) :
    p μ T η x = weight T η x / Z μ T η := by
  rw [p, A, Real.exp_sub, Real.exp_log (Z_pos hμ he), weight]

lemma law (hμ : 0 < μ univ) (he : η ∈ H μ T) : IsProbabilityMeasure (P μ T η) := by
  have hp : Integrable (p μ T η) μ := by
    simp_rw [funext (p_eq hμ he)]
    exact (show Integrable (weight T η) μ from he).div_const _
  constructor
  rw [P, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp (.of_forall fun _ => (Real.exp_pos _).le)]
  simp_rw [p_eq hμ he]
  rw [integral_div, ← Z, div_self (Z_pos hμ he).ne', ENNReal.ofReal_one]

lemma moment (hμ : 0 < μ univ) (hT : Measurable T) (he : η ∈ H μ T) (l : List (Fin d)) :
    (∫ x, (l.map (T x)).prod ∂P μ T η) = M μ T l η / Z μ T η ∧
    (Integrable (fun x => (l.map (T x)).prod * weight T η x) μ →
      Integrable (fun x => (l.map (T x)).prod) (P μ T η)) := by
  have hp : Measurable (p μ T η) := by unfold p dotProduct; fun_prop
  have hn (x : X) : 0 ≤ p μ T η x := (Real.exp_pos _).le
  have h (x : X) : (ENNReal.ofReal (p μ T η x)).toReal • (l.map (T x)).prod =
      (l.map (T x)).prod * weight T η x / Z μ T η := by
    rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul, p_eq hμ he]; ring
  unfold P
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [h]
  exact ⟨integral_div _ _, fun hh => hh.div_const _⟩

lemma mean_eq (hμ : 0 < μ univ) (hT : Measurable T) (he : η ∈ H μ T) (i : Fin d) :
    E μ T η i = M μ T [i] η / Z μ T η := by
  simpa [E] using (moment hμ hT he [i]).1

/-- Step 3. The derivative of the logarithm normalizes each first moment. -/
lemma gradient (hμ : 0 < μ univ) (hT : Measurable T) (he : η ∈ H μ T)
    (hz : HasFDerivAt (Z μ T) (form (fun i => M μ T [i] η)) η) :
    HasFDerivAt (A μ T) (form (E μ T η)) η := by
  have heq : form (E μ T η) = (Z μ T η)⁻¹ • form (fun i => M μ T [i] η) := by
    ext v
    change form _ v = (Z μ T η)⁻¹ * form (fun i => M μ T [i] η) v
    rw [form_apply, form_apply]
    simp only [dotProduct, mean_eq hμ hT he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact hz.log (Z_pos hμ he).ne'

lemma hessian (hμ : 0 < μ univ) (hT : Measurable T) (he : η ∈ interior (H μ T))
    (hz : HasFDerivAt (Z μ T) (form (fun i => M μ T [i] η)) η)
    (ha : ∀ u ∈ interior (H μ T), HasFDerivAt (A μ T) (form (E μ T u)) u)
    (i j : Fin d) (hi : HasFDerivAt (M μ T [i]) (form (fun k => M μ T [k,i] η)) η) :
    partialD j (partialD i (A μ T)) η =
      (∫ x, T x i * T x j ∂P μ T η) - E μ T η i * E μ T η j := by
  have hne := (Z_pos hμ (interior_subset he)).ne'
  let q := fun u => M μ T [i] u / Z μ T u
  have hq : DifferentiableAt ℝ q η := by
    simp only [q, div_eq_mul_inv]
    exact hi.differentiableAt.mul (hz.differentiableAt.inv hne)
  have heq : partialD i (A μ T) =ᶠ[𝓝 η] q := by
    filter_upwards [isOpen_interior.mem_nhds he] with u hu
    rw [partialD, (ha u hu).fderiv, form_single, mean_eq hμ hT (interior_subset hu)]
  have heq' : M μ T [i] =ᶠ[𝓝 η] q * Z μ T := by
    filter_upwards [mem_interior_iff_mem_nhds.mp he] with u hu
    exact (div_mul_cancel₀ _ (Z_pos hμ hu).ne').symm
  have hh := hi.unique ((hq.hasFDerivAt.mul hz).congr_of_eventuallyEq heq')
  have hv := DFunLike.congr_fun hh (Pi.single j 1)
  change form _ (Pi.single j 1) = q η * form (fun i => M μ T [i] η) (Pi.single j 1) +
    Z μ T η * fderiv ℝ q η (Pi.single j 1) at hv
  rw [form_single, form_single] at hv
  have hs : (∫ x, T x i * T x j ∂P μ T η) = M μ T [j,i] η / Z μ T η := by
    simpa [mul_comm] using (moment hμ hT (interior_subset he) [j,i]).1
  rw [partialD, heq.fderiv_eq, hs, hv, mean_eq hμ hT (interior_subset he),
    mean_eq hμ hT (interior_subset he)]
  unfold q
  field_simp
  ring

lemma likelihood {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    L μ T x = (n : ℝ) • (⇑(form (mean T x)) - A μ T) := by
  ext u
  have h : (n : ℝ) ≠ 0 := by positivity
  simp only [L, p, Real.log_exp, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply, Pi.sub_apply,
    form_apply, mean, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  field_simp

/-- Step 4. Compare the chord with the right derivative along the line. -/
lemma maximum {s : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hc : ConcaveOn ℝ s f)
    (he : η ∈ s) (hd : HasFDerivAt (𝕜 := ℝ) f 0 η) : IsMaxOn f s η := by
  intro u hu
  let g := fun t : ℝ => η + t • (u - η)
  have hg : HasDerivAt g (u - η) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (u - η)).const_add η)
  have h0 : g 0 = η := by simp [g]
  have hfg : HasDerivAt (f ∘ g) 0 0 := by
    have hh : HasFDerivAt (𝕜 := ℝ) f 0 (g 0) := by rw [h0]; exact hd
    exact hh.comp_hasDerivAt 0 hg
  change f u ≤ f η
  apply sub_nonpos.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hfg.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with t (ht : 0 < t) (ht' : t < 1)
  have chord := hc.2 he hu (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
  have geq : g t = (1-t) • η + t • u := by unfold g; module
  simp only [Function.comp_apply, zero_add, h0, geq, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  simp only [smul_eq_mul] at chord
  linarith

lemma mle (hc : ConvexOn ℝ (H μ T) (A μ T))
    (ha : ∀ u ∈ interior (H μ T), HasFDerivAt (A μ T) (form (E μ T u)) u)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    ConcaveOn ℝ (H μ T) (L μ T x) ∧
    ∀ u ∈ interior (H μ T), IsMaxOn (L μ T x) (H μ T) u ↔ E μ T u = mean T x := by
  rw [likelihood hn]
  have h : 0 < (n : ℝ) := by positivity
  have cc := (((form (mean T x)).toLinearMap.concaveOn hc.1).sub hc).smul h.le
  refine ⟨cc, ?_⟩
  intro u hu
  have hd := (((form (mean T x)).hasFDerivAt (x := u)).sub (ha u hu)).const_smul (n : ℝ)
  constructor
  · intro hm
    have hz := (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hu)).hasFDerivAt_eq_zero hd
    funext i
    have hh := DFunLike.congr_fun hz (Pi.single i 1)
    change (n : ℝ) * (form (mean T x) (Pi.single i 1) - form (E μ T u) (Pi.single i 1)) = 0 at hh
    rw [form_single, form_single] at hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h.ne')).symm
  · intro hm
    rw [hm, sub_self, smul_zero] at hd
    exact maximum cc (interior_subset hu) hd

/-- The natural domain, all mixed moments and derivatives, and the criterion
for an interior point to maximize the observed log likelihood over all of H. -/
theorem certificate [SigmaFinite μ] (hμ : 0 < μ univ) (hT : Measurable T) :
    Convex ℝ (H μ T) ∧ ConvexOn ℝ (H μ T) (A μ T) ∧
    (∀ u ∈ H μ T, IsProbabilityMeasure (P μ T u)) ∧
    ContDiffOn ℝ ∞ (A μ T) (interior (H μ T)) ∧
    (∀ u ∈ interior (H μ T),
      (∀ l : List (Fin d), Integrable (fun x => (l.map (T x)).prod) (P μ T u) ∧
        HasFDerivAt (M μ T l) (form (fun i => M μ T (i :: l) u)) u) ∧
      (∀ (i : Fin d) (k : ℕ), Integrable (fun x => (T x i)^k) (P μ T u)) ∧
      (∀ i, partialD i (A μ T) u = E μ T u i) ∧
      (∀ i j, partialD j (partialD i (A μ T)) u =
        (∫ x, T x i * T x j ∂P μ T u) - E μ T u i * E μ T u j)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ x : Fin n → X, ConcaveOn ℝ (H μ T) (L μ T x) ∧
      ∀ u ∈ interior (H μ T), IsMaxOn (L μ T x) (H μ T) u ↔ E μ T u = mean T x) := by
  obtain ⟨dom, cv⟩ := Convex.convexity hμ hT
  have sm : ContDiffOn ℝ ∞ (Z μ T) (interior (H μ T)) := by
    rw [← M_nil]
    exact Moments.smooth hT []
  have hz (u) (hu : u ∈ interior (H μ T)) :
      HasFDerivAt (Z μ T) (form (fun i => M μ T [i] u)) u := by
    rw [← M_nil]
    exact Moments.derivative hT [] hu
  have ha (u) (hu : u ∈ interior (H μ T)) :=
    gradient hμ hT (interior_subset hu) (hz u hu)
  refine ⟨dom, cv, fun _ hu => law hμ hu,
    sm.log (fun _ hu => (Z_pos hμ (interior_subset hu)).ne'), ?_,
    fun hn x => mle cv ha hn x⟩
  intro u hu
  have hi (l : List (Fin d)) := (moment hμ hT (interior_subset hu) l).2
    (Moments.integrable_moment hT l hu)
  refine ⟨fun l => ⟨hi l, Moments.derivative hT l hu⟩, ?_, ?_,
    fun i j => hessian hμ hT hu (hz u hu) ha i j (Moments.derivative hT [i] hu)⟩
  · intro i k
    simpa using hi (List.replicate k i)
  · intro i
    rw [partialD, (ha u hu).fderiv, form_single]

end
end Arche.Lessons.Astra.ProbFamilies1.Derivatives
