import Mathlib
import Arche.Lessons.CentralLimit.Stable

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.Cauchy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step 2: a finite mean would make the characteristic function differentiable at `0`. -/
lemma noMean {X : Ω → ℝ} (m : Measurable X)
    (h : ∀ t : ℝ, charFun (P.map X) t = (Real.exp (-|t|) : ℝ)) : ¬ Integrable X P := by
  intro i
  let q (t : ℝ) (ω : Ω) : ℂ := (Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) - 1) / t
  have value (t : ℝ) : (∫ ω, q t ω ∂P) = ((Real.exp (-|t|) - 1) / t : ℝ) := by
    have e := h t
    rw [charFun_apply_real, integral_map m.aemeasurable (by fun_prop)] at e
    have j : Integrable (fun ω => Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ))) P :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    have e' : (∫ ω, Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) ∂P) =
        ((Real.exp (-|t|) : ℝ) : ℂ) := by
      rw [← e]
      exact integral_congr_ae (Eventually.of_forall fun ω => by
        simp only []; congr 1; push_cast; ring)
    unfold q
    rw [integral_div, integral_sub j (integrable_const _), e']
    simp
  -- dominated convergence along numbers that tend to zero
  have lim {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (ne : ∀ n, u n ≠ 0) :
      Tendsto (fun n => ∫ ω, q (u n) ω ∂P) atTop (𝓝 (∫ ω, Complex.I * (X ω : ℂ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |X ω|)
      (fun n => by unfold q; fun_prop) i.abs
      (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · unfold q
      rw [norm_div, Complex.norm_real, div_le_iff₀ (norm_pos_iff.mpr (ne n))]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
      rw [norm_mul, mul_comm]; rfl
    · have d : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)))
          (Complex.I * (X ω : ℂ)) 0 := by
        have a := (((hasDerivAt_id' (0:ℝ)).mul_const (X ω)).ofReal_comp.const_mul Complex.I).cexp
        simpa using a
      have s := (hasDerivAt_iff_tendsto_slope.mp d).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall ne⟩)
      refine s.congr fun n => ?_
      simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, zero_mul, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, q, Complex.real_smul]
      push_cast
      rw [div_eq_inv_mul]
  -- the corner of `exp (-|t|)`
  let u (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have u0 (n) : 0 < u n := by unfold u; positivity
  have lu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have right : Tendsto (fun n => (Real.exp (-u n) - 1) / u n) atTop (𝓝 (-1)) := by
    have d : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0:ℝ)).exp
    have s := (hasDerivAt_iff_tendsto_slope.mp d).comp
      (tendsto_nhdsWithin_iff.mpr ⟨lu, Eventually.of_forall fun n => (u0 n).ne'⟩)
    refine s.congr fun n => ?_
    simp [slope, div_eq_inv_mul]
  have a := lim lu fun n => (u0 n).ne'
  have b := lim (u := fun n => -u n) (by simpa using lu.neg) fun n => (neg_neg_of_pos (u0 n)).ne
  simp only [value, abs_neg, abs_of_pos (u0 _)] at a b
  have a' := tendsto_nhds_unique a ((Complex.continuous_ofReal.tendsto _).comp right)
  have left : Tendsto (fun n => (Real.exp (-u n) - 1) / -u n) atTop (𝓝 1) := by
    simpa [div_neg] using right.neg
  have b' := tendsto_nhds_unique b ((Complex.continuous_ofReal.tendsto _).comp left)
  rw [a'] at b'
  have : (-1:ℝ) = 1 := by exact_mod_cast b'
  norm_num at this

/-- x.prob.central-limit.cauchy.solution. The average of independent Cauchy variables has the law
of one of them, and `E|X| = ∞`. -/
theorem cauchy {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (h : ∀ i, ∀ t : ℝ, charFun (P.map (X i)) t = (Real.exp (-|t|) : ℝ)) :
    (∀ n : ℕ, 1 ≤ n →
      P.map (fun ω => (∑ i ∈ Finset.range n, X i ω) / n) = P.map (X 0)) ∧
    (∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂P) = ⊤ := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have s := (Stable.stable.{0, 0, _}.2 1 1 one_pos one_le_two one_pos).2.2 m ind
      (fun i t => by rw [h i t, Real.rpow_one, neg_one_mul]) n hn
    rw [← s]
    congr 1
    funext ω
    rw [div_one, Real.rpow_neg_one, div_eq_inv_mul]
  · by_contra no
    refine noMean (m 0) (h 0) ⟨(m 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact lt_top_iff_ne_top.mpr no

end Arche.Lessons.CentralLimit.Cauchy
