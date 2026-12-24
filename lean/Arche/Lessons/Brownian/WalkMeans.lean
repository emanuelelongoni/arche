import Arche.Lessons.Brownian.WalkOnSpheres

/-! The mean values of a harmonic function along the chain of points: `E u(S_k) = u(x)`, and its
limit (Steps 2 and 3 of `prob.brownian.dirichlet.proof`). -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.WalkMeans
open StoppingTimes Restart PathSpace Rotation SphereExit WalkOnSpheres
open Arche.Lessons.Brownian.Vector
open Arche.Lessons.Pde.MeanValue (E S σ surface)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}
  {ρ : E n → ℝ} {τ : Ω → ℝ≥0∞} {v : E n → ℝ}

theorem measurable_place_at (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω)
    (hτ : IsStoppingTime (pt B) τ) : Measurable fun ω => pt B (τ ω).toNNReal ω :=
  (measurable_at (measurable_pt h) (continuous_pt hc) hτ).mono (pastAt_le hτ) le_rfl

/-- Step 2: given the path up to `σ_k`, the point `S_{k+1}` is uniformly distributed on the sphere
around `S_k` with the radius `r_k`. So by the mean value property the conditional mean of `v(S_{k+1})`
is `v(S_k)`. -/
theorem condExp_next (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n)
    (hρ : Continuous ρ) (hτ : IsStoppingTime (pt B) τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞)
    (hf' : ∀ᵐ ω ∂P, next (pt B) ρ τ ω < ∞) (hp : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s ≤ τ ω → 0 < ρ (pt B s ω))
    (cv : Continuous v) {M : ℝ} (hM : ∀ y, ‖v y‖ ≤ M)
    (mean : ∀ a, 0 < ρ a → ((σ n).real univ)⁻¹ * surface (fun y => v (a + y)) (ρ a) = v a) :
    P[fun ω => v (pt B (next (pt B) ρ τ ω).toNNReal ω) | pastAt hτ] =ᵐ[P]
      fun ω => v (pt B (τ ω).toNNReal ω) := by
  have := h.isProbabilityMeasure
  have r := Rotation.restarts h hc
  have mY := measurable_at (measurable_pt h) (continuous_pt hc) hτ
  have int {κ : Ω → ℝ≥0∞} (hκ : IsStoppingTime (pt B) κ) :
      Integrable (fun ω => v (pt B (κ ω).toNNReal ω)) P :=
    .of_bound (cv.measurable.comp (measurable_place_at h hc hκ)).aestronglyMeasurable M
      (ae_of_all _ fun ω => hM _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (pastAt_le hτ)
    (int (isStoppingTime_next hρ (continuous_pt hc) hτ)) (fun _ _ _ => (int hτ).integrableOn)
    (fun A hA _ => ?_) (cv.measurable.comp mY).stronglyMeasurable.aestronglyMeasurable).symm
  -- the value `v(S_k + exit from the ball with the radius r_k)`, as a function of `S_k` and the path
  let G : E n × Paths (E n) → ℝ := fun p => v (p.1 + exitPt (ρ p.1) p.2.1)
  have mG : Measurable G := cv.measurable.comp (measurable_fst.add
    (measurable_exitPt.comp ((hρ.measurable.comp measurable_fst).prodMk measurable_snd)))
  have key := freeze r hτ hf hA mY mG (fun p => hM _)
  have mA : MeasurableSet A := pastAt_le hτ _ hA
  refine Eq.trans ?_ (key.symm.trans ?_)
  · refine setIntegral_congr_ae mA ?_
    filter_upwards [hf, hp] with ω h1 h2 _
    have h3 := h2 (τ ω).toNNReal (ENNReal.coe_toNNReal h1.ne).le
    exact ((mean_exit h hc hn h3 cv _).trans (mean _ h3)).symm
  · refine setIntegral_congr_ae mA ?_
    filter_upwards [hf, hf', hp] with ω h1 h2 h3 _
    rw [next_pt (continuous_pt hc ω) h1 h2 h3]
    rfl

/-- The mean value of `v` at the place where the path first meets `{ρ = 0}`. -/
theorem mean_first (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n)
    (hρ : Continuous ρ) (h0 : 0 < ρ 0) (hd : ∀ a b, 0 < ρ b → dist a b ≤ ρ b → 0 < ρ a)
    (hf : ∀ᵐ ω ∂P, first {a | ρ a = 0} 0 (fun t => pt B t ω) < ∞)
    (cv : Continuous v) {M : ℝ} (hM : ∀ y, ‖v y‖ ≤ M)
    (mean : ∀ a, 0 < ρ a → ((σ n).real univ)⁻¹ * surface (fun y => v (a + y)) (ρ a) = v a) :
    v 0 = ∫ ω, v (pt B (first {a | ρ a = 0} 0 fun t => pt B t ω).toNNReal ω) ∂P := by
  have := h.isProbabilityMeasure
  have c := continuous_pt hc
  have z (ω : Ω) : pt B 0 ω = 0 := by simp [pt, h.zero]
  have h0' (ω : Ω) : 0 < ρ (pt B 0 ω) := by rwa [z]
  have st := isStoppingTime_chain hρ c
  have fin : ∀ᵐ ω ∂P, ∀ k, chain (pt B) ρ k ω < ∞ := by
    filter_upwards [hf] with ω hω k
    exact ((tendsto_chain hρ (c ω) (h0' ω) hd hω).1 k).trans hω
  -- Step 2: `E v(S_k) = v(0)` for all `k`
  have step2 (k : ℕ) : ∫ ω, v (pt B (chain (pt B) ρ k ω).toNNReal ω) ∂P = v 0 := by
    induction k with
    | zero => simp [chain, z]
    | succ k ih =>
      rw [← ih, ← integral_condExp (pastAt_le (st k))]
      exact integral_congr_ae (condExp_next h hc hn hρ (st k) (fin.mono fun ω hω => hω k)
        (fin.mono fun ω hω => hω (k + 1)) (ae_of_all _ fun ω => inside (c ω) (h0' ω) hd k) cv hM mean)
  -- Step 3: the limit
  have lim : Tendsto (fun k => ∫ ω, v (pt B (chain (pt B) ρ k ω).toNNReal ω) ∂P) atTop
      (𝓝 (∫ ω, v (pt B (first {a | ρ a = 0} 0 fun t => pt B t ω).toNNReal ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k =>
      (cv.measurable.comp (measurable_place_at h hc (st k))).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun ω => hM _) ?_
    filter_upwards [hf] with ω hω
    exact (cv.tendsto _).comp (tendsto_chain hρ (c ω) (h0' ω) hd hω).2
  simp_rw [step2] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim

end Arche.Lessons.Brownian.WalkMeans
