import Arche.Lessons.OperatorSemigroups.Semigroup
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! `ana.semigroups.duhamel.proof`: evolution with a source. -/

open Filter Topology Set MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.Duhamel
open Basic Arche.Lessons.OperatorSemigroups.Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] (S : ContractionSemigroup 𝕜 X)

/-- A continuously differentiable `u : [0,∞) → X` with values in `D(A)`, `u 0 = x` and
`u' = A u + f`. Values of `f` and `u` at negative times play no role. -/
def Solution (x : X) (f u : ℝ → X) : Prop :=
  ContDiffOn ℝ 1 u (Ici 0) ∧ u 0 = x ∧ ∀ t : ℝ, 0 ≤ t →
    ∃ h : u t ∈ (generator S).domain,
      HasDerivWithinAt u (generator S ⟨u t, h⟩ + f t) (Ici 0) t

/-- Step 1: a solution is given by the formula, since `T (t - s) (u s)` has the derivative
`T (t - s) (f s)`. -/
lemma formula {x : X} {f u : ℝ → X} (hf : ContinuousOn f (Ici 0)) (hu : Solution S x f u)
    {t : ℝ} (ht : 0 ≤ t) : u t = S.T t x + ∫ s in (0 : ℝ)..t, S.T (t - s) (f s) := by
  have := ftc ht (f := fun s => S.T (t - s) (u s)) (f' := fun s => S.T (t - s) (f s))
    (fun s hs => by
      obtain ⟨h, d⟩ := hu.2.2 s hs.1
      have := prod_deriv hs (d.mono Icc_subset_Ici_self) (generator_spec S ⟨_, h⟩)
      rwa [map_add, add_sub_cancel_left] at this)
    (continuousOn_T S (by fun_prop) (fun s hs => sub_nonneg.2 hs.2)
      (hf.mono Icc_subset_Ici_self))
  rw [this, hu.2.1, sub_self, sub_zero, T_zero]; abel

/-- An integral over a short interval whose integrand also depends on the endpoint. -/
lemma short {G : ℝ → ℝ → X} (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in t..u, G u s) (G t t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hG.continuousAt (x := (t, t))) c hc
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
  rw [intervalIntegral.integral_same, sub_zero, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s => G u s).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
  have hs' : |s - t| ≤ |u - t| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
  rw [Metric.mem_ball, Real.dist_eq] at hu
  rw [← dist_eq_norm]
  refine (h (x := (u, s)) ?_).le
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨hu, hs'.trans_lt hu⟩

/-- The action of the semigroup, jointly continuous on `ℝ × X`. -/
def K (s : ℝ) (z : X) : X := orb S z s

lemma K_continuous : Continuous fun p : ℝ × X => K S p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tendsto_T S (u := fun q : ℝ × X => max q.1 0) (y := fun q => q.2)
    (by exact (continuous_fst.max continuous_const).tendsto p)
    (Eventually.of_forall fun _ => le_max_right _ _) (le_max_right _ _)
    (continuous_snd.tendsto p)

section
variable {F F' : ℝ → X} (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')

/-- `v t = ∫₀ᵗ T s (F (t - s)) ds`. -/
def v (F : ℝ → X) (t : ℝ) : X := ∫ s in (0 : ℝ)..t, K S s (F (t - s))

/-- `v' t = T t (F 0) + ∫₀ᵗ T s (F' (t - s)) ds`. -/
def v' (F F' : ℝ → X) (t : ℝ) : X := K S t (F 0) + ∫ s in (0 : ℝ)..t, K S s (F' (t - s))

lemma v_eq (t : ℝ) : v S F t = ∫ s in (0 : ℝ)..t, K S (t - s) (F s) := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun s => K S (t - s) (F s)) t
  simpa [v] using this

include hF hF' in
lemma v_deriv (t : ℝ) : HasDerivAt (v S F) (v' S F F' t) t := by
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have cG : Continuous fun p : ℝ × ℝ => K S p.2 (F (p.1 - p.2)) :=
    (K_continuous S).comp (continuous_snd.prodMk (by fun_prop))
  have cG' : Continuous fun p : ℝ × ℝ => K S p.2 (F' (p.1 - p.2)) :=
    (K_continuous S).comp (continuous_snd.prodMk (by fun_prop))
  have cs (u : ℝ) : Continuous fun s => K S s (F (u - s)) :=
    cG.comp (continuous_const.prodMk continuous_id)
  have cs' (u : ℝ) : Continuous fun s => K S s (F' (u - s)) :=
    cG'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(2 * |t| + 1)) (b := 2 * |t| + 1)).exists_bound_of_continuousOn
    hF'.continuousOn
  have h1 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..t, K S s (F (u - s)))
      (∫ s in (0 : ℝ)..t, K S s (F' (t - s))) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun u s => K S s (F' (u - s))) (bound := fun _ => C)
      (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun u => (cs u).aestronglyMeasurable)
      ((cs t).intervalIntegrable _ _) (cs' t).aestronglyMeasurable
      (Eventually.of_forall fun s hs u hu => ?_) (continuous_const.intervalIntegrable _ _)
      (Eventually.of_forall fun s hs u hu => ?_)).2
    · refine (norm_orb S _ s).trans (hC _ ?_)
      have hs' : |s - 0| ≤ |t - 0| := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
      rw [sub_zero, sub_zero] at hs'
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have a := abs_le.1 hs'
      have b := abs_lt.1 hu
      have c := abs_le.1 (le_refl |t|)
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
    · have := (hF (u - s)).comp_sub_const u s
      exact ((S.T (max s 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u this
  have h2 := short (G := fun u s => K S s (F (u - s))) cG t
  simp only [sub_self] at h2
  have h3 := h2.add h1
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [v, Pi.add_apply]
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
    ((cs u).intervalIntegrable _ _) ((cs u).intervalIntegrable _ _)]

include hF' in
lemma v'_continuous : Continuous (v' S F F') := by
  have cG' : Continuous (Function.uncurry fun t s : ℝ => K S s (F' (t - s))) :=
    (K_continuous S).comp (continuous_snd.prodMk (by fun_prop))
  exact (orb_continuous S (F 0)).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cG' continuous_id)

include hF hF' in
/-- Step 2: `(T h (v t) - v t) / h` is the difference quotient of `v` minus a mean of
`T (t + h - s) (F s)` over `[t, t + h]`. So `v t ∈ D(A)` and `A v = v' - F`. -/
lemma v_gen {t : ℝ} (ht : 0 ≤ t) : HasGen S (v S F t) (v' S F F' t - F t) := by
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
  have cG : Continuous fun p : ℝ × ℝ => K S (p.1 - p.2) (F p.2) :=
    (K_continuous S).comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  have cs (u : ℝ) : Continuous fun s => K S (u - s) (F s) :=
    cG.comp (continuous_const.prodMk continuous_id)
  have h1 := tendsto_quot ((v_deriv S hF hF' t).hasDerivWithinAt (s := Ioi t))
  have h2 := tendsto_quot ((short (G := fun u s => K S (u - s) (F s)) cG t).hasDerivWithinAt (s := Ioi t))
  have z : K S (t - t) (F t) = F t := by simp [K, orb, T_zero]
  rw [z] at h2
  refine (h1.sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  rw [← smul_sub, intervalIntegral.integral_same, sub_zero]
  congr 1
  have e : S.T h (v S F t) = ∫ s in (0 : ℝ)..t, K S (t + h - s) (F s) := by
    rw [v_eq, ← ContinuousLinearMap.intervalIntegral_comp_comm _ ((cs t).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [K]
    rw [orb_of_nonneg S (by linarith [hs.2]), orb_of_nonneg S (by linarith [hs.2]),
      ← S.add hh'.le (by linarith [hs.2])]
    congr 2; ring
  rw [e, v_eq S (t + h), ← intervalIntegral.integral_add_adjacent_intervals (b := t)
    ((cs (t + h)).intervalIntegrable _ _) ((cs (t + h)).intervalIntegrable _ _)]
  abel
end

/-- A continuously differentiable function on `[0,∞)` extends to `ℝ`. -/
lemma extend {f : ℝ → X} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ∃ F F' : ℝ → X, (∀ t, HasDerivAt F (F' t) t) ∧ Continuous F' ∧ ∀ t, 0 ≤ t → F t = f t := by
  have c := hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  let F' : ℝ → X := fun t => derivWithin f (Ici 0) (max t 0)
  have cF' : Continuous F' :=
    c.comp_continuous (by fun_prop) fun t => mem_Ici.2 (le_max_right _ _)
  refine ⟨fun t => f 0 + ∫ s in (0 : ℝ)..t, F' s, F', fun t => ?_, cF', fun t ht => ?_⟩
  · exact (intervalIntegral.integral_hasDerivAt_right (cF'.intervalIntegrable _ _)
      (cF'.stronglyMeasurableAtFilter _ _) cF'.continuousAt).const_add _
  · simp only
    rw [ftc ht (f := f) (fun s hs => ?_) cF'.continuousOn]
    · abel
    · have := ((hf.differentiableOn one_ne_zero) s hs.1).hasDerivWithinAt
      simp only [F', max_eq_left hs.1]
      exact this.mono Icc_subset_Ici_self

/-- `ana.semigroups.duhamel.proof`. The formula gives a solution, and every solution is given by
the formula. -/
theorem duhamel {x : X} (hx : x ∈ (generator S).domain) {f : ℝ → X}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    Solution S x f (fun t => S.T t x + ∫ s in (0 : ℝ)..t, S.T (t - s) (f s)) ∧
      ∀ u, Solution S x f u →
        ∀ t : ℝ, 0 ≤ t → u t = S.T t x + ∫ s in (0 : ℝ)..t, S.T (t - s) (f s) := by
  refine ⟨?_, fun u hu t ht => formula S hf.continuousOn hu ht⟩
  obtain ⟨F, F', hF, hF', e⟩ := extend hf
  have hv {t : ℝ} (ht : 0 ≤ t) : ∫ s in (0 : ℝ)..t, S.T (t - s) (f s) = v S F t := by
    rw [v_eq]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    simp only [K]
    rw [orb_of_nonneg S (by linarith [hs.2]), e s hs.1]
  have hg := generator_spec S ⟨x, hx⟩
  set y := generator S ⟨x, hx⟩
  have d {t : ℝ} (ht : 0 ≤ t) :
      HasDerivWithinAt (fun t => S.T t x + ∫ s in (0 : ℝ)..t, S.T (t - s) (f s))
        (S.T t y + v' S F F' t) (Ici 0) t :=
    ((orbit_deriv hg ht).add (v_deriv S hF hF' t).hasDerivWithinAt).congr
      (fun s hs => by simp only [Pi.add_apply]; rw [hv hs])
      (by simp only [Pi.add_apply]; rw [hv ht])
  refine ⟨?_, by simp [T_zero], fun t ht => ?_⟩
  · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (d ht).differentiableWithinAt, ?_⟩
    refine ((orbit_continuousOn S y).add (v'_continuous S (F := F) hF').continuousOn).congr fun t ht => ?_
    exact (d ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  · have g : HasGen S (S.T t x + ∫ s in (0 : ℝ)..t, S.T (t - s) (f s))
        (S.T t y + (v' S F F' t - f t)) := by
      rw [hv ht, ← e t ht]; exact (HasGen.map hg ht).add (v_gen S hF hF' ht)
    refine ⟨⟨_, g⟩, ?_⟩
    rw [(generator_spec S ⟨_, ⟨_, g⟩⟩).unique g]
    convert d ht using 1; abel

end Arche.Lessons.OperatorSemigroups.Duhamel
