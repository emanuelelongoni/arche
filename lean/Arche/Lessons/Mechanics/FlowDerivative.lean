import Arche.Lessons.Mechanics.FlowMap
import Arche.Lessons.Mechanics.LinearEquation
import Mathlib.Tactic

/-!
Solutions of `y' = f(y)` depend differentiably on the start, and the derivative solves the linear
equation `M' = Df(φ_t(x)) M`. Step 1 of the proof is in `Solutions.lean`, the linear equation in
`LinearEquation.lean`.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Arche.Lessons.Mechanics.FlowDerivative

open Solutions FlowMap LinearEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → E} {U : Set E} {T : ℝ} {y : ℝ → E} {M : ℝ → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
lemma continuousOn_along (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hy : Sol f U T y) :
    ContinuousOn (fun s => fderiv ℝ f (y s)) (Icc 0 T) :=
  (hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp hy.continuousOn fun s hs => (hy s hs).1

/-- Step 2. `φ_t` is differentiable at `x = y(0)` with the derivative `M(t)`. -/
lemma hasFDerivAt_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hT : 0 ≤ T)
    (hy : Sol f U T y) (hM : Linear (fun s => fderiv ℝ f (y s)) T M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasFDerivAt (flow f U t) (M t) (y 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, ρ, L, B, tube⟩ := exists_tube hU hf hy
  let X := Real.exp (L * T)
  have X0 : 0 < X := Real.exp_pos _
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let e := c / ((T + 1) * X ^ 2)
  have e0 : 0 < e := by positivity
  -- `Df` is uniformly continuous on `K`
  obtain ⟨δ, δ0, uc⟩ := Metric.uniformContinuousOn_iff.mp
    (tube.compact.uniformContinuousOn_of_continuous
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono tube.sub)) e e0
  have near : ∀ᶠ h : E in 𝓝 0, ‖h‖ * X < min ρ δ := by
    have : Tendsto (fun h : E => ‖h‖ * X) (𝓝 0) (𝓝 0) := by
      have c : Continuous fun h : E => ‖h‖ * X := by fun_prop
      simpa using c.tendsto 0
    exact this.eventually_lt_const (lt_min tube.pos δ0)
  filter_upwards [near] with h hh
  have hρ : ‖y 0 + h - y 0‖ * Real.exp (L * T) < ρ := by
    rw [add_sub_cancel_left]
    exact hh.trans_le (min_le_left _ _)
  obtain ⟨z, z0, hz⟩ := tube.exists_sol hU hf hT hy hρ
  have dist_zy : ∀ s ∈ Icc 0 T, ‖z s - y s‖ ≤ ‖h‖ * X := by
    intro s hs
    have b := tube.bound hU hf hy le_rfl hz (by rwa [z0]) s hs
    rw [z0, add_sub_cancel_left] at b
    refine b.trans ?_
    simp only [X]
    gcongr
    exact hs.2
  -- the remainder `r = f(z) - f(y) - Df(y)(z - y)`
  have rem : ∀ s ∈ Icc 0 T, ‖f (z s) - f (y s) - fderiv ℝ f (y s) (z s - y s)‖ ≤ e * (‖h‖ * X) := by
    intro s hs
    have ds := dist_zy s hs
    have sub : closedBall (y s) ‖z s - y s‖ ⊆ K :=
      (closedBall_subset_closedBall (ds.trans (hh.le.trans (min_le_left _ _)))).trans
        (tube.ball s hs)
    have m := (convex_closedBall (y s) ‖z s - y s‖).norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f (y s)) (C := e)
      (fun w hw => (hf.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (tube.sub (sub hw))))
      (fun w hw => by
        rw [← dist_eq_norm]
        exact (uc w (sub hw) (y s) (sub (mem_closedBall_self (norm_nonneg _)))
          ((mem_closedBall.mp hw).trans_lt (ds.trans_lt (hh.trans_le (min_le_right _ _))))).le)
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.mpr le_rfl)
    exact m.trans (mul_le_mul_of_nonneg_left ds e0.le)
  -- Gronwall's inequality for `d = z - y - Mh`
  have g := gronwall_zero (d := fun s => z s - y s - M s h)
    (d' := fun s => f (z s) - f (y s) - fderiv ℝ f (y s) (M s h)) (L := L) (T := T)
    (e := e * (‖h‖ * X)) (by positivity) (by simp [z0, hM.1])
    (fun s hs => ((hz s hs).2.sub (hy s hs).2).sub
      (by simpa using (hM.2 s hs).clm_apply (hasDerivWithinAt_const s _ h)))
    (fun s hs => by
      have split : f (z s) - f (y s) - fderiv ℝ f (y s) (M s h) =
          fderiv ℝ f (y s) (z s - y s - M s h) +
            (f (z s) - f (y s) - fderiv ℝ f (y s) (z s - y s)) := by
        simp only [map_sub]
        abel
      rw [split]
      refine (norm_add_le _ _).trans (add_le_add ?_ (rem s hs))
      exact ContinuousLinearMap.le_of_opNorm_le _
        (tube.deriv_le _ (tube.ball s hs (mem_closedBall_self tube.pos.le))) _) t ht
  rw [← z0, flow_sol hU hf hz t ht, flow_sol hU hf hy t ht]
  refine g.trans ?_
  have : T * (e * (‖h‖ * X)) * Real.exp (L * T) = T / (T + 1) * (c * ‖h‖) := by
    simp only [e]
    change T * (c / ((T + 1) * X ^ 2) * (‖h‖ * X)) * X = _
    field_simp
  rw [this]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

/-- Step 3. The derivative of `φ_t` is continuous at `x = y(0)`. -/
lemma continuousAt_fderiv_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hT : 0 ≤ T)
    (hy : Sol f U T y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousAt (fderiv ℝ (flow f U t)) (y 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, ρ, L, B, tube⟩ := exists_tube hU hf hy
  obtain ⟨M, hM⟩ := exists_linear hT (continuousOn_along hU hf hy)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn M (Icc 0 T) from fun s hs => (hM.2 s hs).continuousWithinAt)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht)
  let X := Real.exp (L * T)
  have X0 : 0 < X := Real.exp_pos _
  rw [Metric.continuousAt_iff']
  intro c hc
  let e := c / ((T + 1) * (C + 1) * X)
  have e0 : 0 < e := by positivity
  obtain ⟨δ, δ0, uc⟩ := Metric.uniformContinuousOn_iff.mp
    (tube.compact.uniformContinuousOn_of_continuous
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono tube.sub)) e e0
  have near : ∀ᶠ x : E in 𝓝 (y 0), ‖x - y 0‖ * X < min ρ δ := by
    have : Tendsto (fun x : E => ‖x - y 0‖ * X) (𝓝 (y 0)) (𝓝 0) := by
      have c : Continuous fun x : E => ‖x - y 0‖ * X := by fun_prop
      simpa using c.tendsto (y 0)
    exact this.eventually_lt_const (lt_min tube.pos δ0)
  filter_upwards [near] with x hx
  have hρ : ‖x - y 0‖ * Real.exp (L * T) < ρ := hx.trans_le (min_le_left _ _)
  obtain ⟨z, rfl, hz⟩ := tube.exists_sol hU hf hT hy hρ
  obtain ⟨N, hN⟩ := exists_linear hT (continuousOn_along hU hf hz)
  rw [(hasFDerivAt_flow hU hf hT hz hN ht).fderiv, (hasFDerivAt_flow hU hf hT hy hM ht).fderiv,
    dist_eq_norm]
  have dist_zy : ∀ s ∈ Icc 0 T, ‖z s - y s‖ < min ρ δ := by
    intro s hs
    refine ((tube.bound hU hf hy le_rfl hz hρ s hs).trans ?_).trans_lt hx
    simp only [X]
    gcongr
    exact hs.2
  have zK : ∀ s ∈ Icc 0 T, z s ∈ K := fun s hs =>
    tube.ball s hs (mem_closedBall_iff_norm.mpr ((dist_zy s hs).le.trans (min_le_left _ _)))
  have yK : ∀ s ∈ Icc 0 T, y s ∈ K := fun s hs =>
    tube.ball s hs (mem_closedBall_self tube.pos.le)
  have g := gronwall_zero (d := fun s => N s - M s)
    (d' := fun s => (fderiv ℝ f (z s)).comp (N s) - (fderiv ℝ f (y s)).comp (M s))
    (L := L) (T := T) (e := e * C) (by positivity) (by simp [hN.1, hM.1])
    (fun s hs => (hN.2 s hs).sub (hM.2 s hs))
    (fun s hs => by
      have split : (fderiv ℝ f (z s)).comp (N s) - (fderiv ℝ f (y s)).comp (M s) =
          (fderiv ℝ f (z s)).comp (N s - M s) +
            (fderiv ℝ f (z s) - fderiv ℝ f (y s)).comp (M s) := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
        abel
      rw [split]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (tube.deriv_le _ (zK s hs)) (norm_nonneg _))
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ?_ (hC s hs) (norm_nonneg _) e0.le)
        rw [← dist_eq_norm]
        refine (uc _ (zK s hs) _ (yK s hs) ?_).le
        rw [dist_eq_norm]
        exact (dist_zy s hs).trans_le (min_le_right _ _)) t ht
  refine g.trans_lt ?_
  have : T * (e * C) * Real.exp (L * T) = T / (T + 1) * (C / (C + 1)) * c := by
    simp only [e]
    change T * (c / ((T + 1) * (C + 1) * X) * C) * X = _
    field_simp
  rw [this]
  have a1 : T / (T + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have a2 : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact mul_lt_of_lt_one_left hc (by nlinarith [show 0 ≤ T / (T + 1) by positivity, show 0 ≤ C / (C + 1) by positivity])

/-- geo.mechanics.flow-derivative.proof. If `φ_t(x₀)` exists for `t ∈ [0, T]`, there is an open
set `W` with `x₀ ∈ W` such that for `x ∈ W` the solution `φ_t(x)` exists on `[0, T]`, the maps
`φ_t` are continuously differentiable on `W`, and `M(t) = Dφ_t(x)` is the only solution of
`M'(t) = Df(φ_t(x)) M(t)`, `M(0) = 1`. -/
theorem flowDerivative (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hT : 0 ≤ T) {x₀ : E}
    (h : Reaches f U T x₀) :
    ∃ W, IsOpen W ∧ x₀ ∈ W ∧ (∀ x ∈ W, ∀ t ∈ Icc 0 T, Reaches f U t x) ∧
      (∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (flow f U t) W) ∧
      ∀ x ∈ W, Linear (fun t => fderiv ℝ f (flow f U t x)) T (fun t => fderiv ℝ (flow f U t) x) ∧
        ∀ N, Linear (fun t => fderiv ℝ f (flow f U t x)) T N →
          ∀ t ∈ Icc 0 T, N t = fderiv ℝ (flow f U t) x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨y, rfl, hy⟩ := (reaches_iff hT).mp h
  obtain ⟨K, ρ, L, B, tube⟩ := exists_tube hU hf hy
  let W := {x : E | ‖x - y 0‖ * Real.exp (L * T) < ρ}
  have oW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have sol : ∀ x ∈ W, ∃ z, z 0 = x ∧ Sol f U T z := fun x hx =>
    tube.exists_sol hU hf hT hy hx
  refine ⟨W, oW, by simpa [W] using tube.pos, ?_, ?_, ?_⟩
  · intro x hx t ht
    obtain ⟨z, z0, hz⟩ := sol x hx
    exact (reaches_iff ht.1).mpr ⟨z, z0, hz.mono ht.2⟩
  · intro t ht
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen oW,
      contDiffOn_zero]
    refine ⟨?_, by simp, ?_⟩
    · intro x hx
      obtain ⟨z, rfl, hz⟩ := sol x hx
      obtain ⟨N, hN⟩ := exists_linear hT (continuousOn_along hU hf hz)
      exact (hasFDerivAt_flow hU hf hT hz hN ht).differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨z, rfl, hz⟩ := sol x hx
      exact (continuousAt_fderiv_flow hU hf hT hz ht).continuousWithinAt
  · intro x hx
    obtain ⟨z, rfl, hz⟩ := sol x hx
    obtain ⟨M, hM⟩ := exists_linear hT (continuousOn_along hU hf hz)
    have e : ∀ t ∈ Icc 0 T, fderiv ℝ (flow f U t) (z 0) = M t := fun t ht =>
      (hasFDerivAt_flow hU hf hT hz hM ht).fderiv
    have e' : ∀ t ∈ Icc 0 T, flow f U t (z 0) = z t := flow_sol hU hf hz
    have A_eq : ∀ N, Linear (fun t => fderiv ℝ f (flow f U t (z 0))) T N ↔
        Linear (fun t => fderiv ℝ f (z t)) T N := by
      intro N
      refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
      dsimp only
      rw [e' t ht]
    obtain ⟨K', ρ', L', B', tube'⟩ := exists_tube hU hf hz
    refine ⟨(A_eq _).mpr ⟨(e 0 ⟨le_rfl, hT⟩).trans hM.1, fun t ht => ?_⟩, fun N hN t ht => ?_⟩
    · dsimp only
      rw [e t ht]
      exact (hM.2 t ht).congr e (e t ht)
    · rw [e t ht]
      exact linear_unique (fun s hs => tube'.deriv_le _
        (tube'.ball s hs (mem_closedBall_self tube'.pos.le))) hM ((A_eq N).mp hN) t ht

end Arche.Lessons.Mechanics.FlowDerivative
