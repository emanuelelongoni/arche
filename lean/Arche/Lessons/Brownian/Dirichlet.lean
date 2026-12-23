import Arche.Lessons.Brownian.WalkMeans
import Arche.Lessons.Brownian.BallProblem

/-! Brownian motion solves the Dirichlet problem: `prob.brownian.dirichlet.proof`. The rotations are
in `Rotation.lean` and `SphereUnique.lean`, Step 1 is in `SphereExit.lean`, the chain of points of
Steps 2 and 3 in `WalkOnSpheres.lean`, and its mean values are in `WalkMeans.lean`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Arche.Lessons.Brownian.Dirichlet
open StoppingTimes Restart PathSpace Rotation SphereExit WalkMeans Arche.Lessons.Brownian.Vector
open Arche.Lessons.Pde.MeanValue (E S σ surface Harm means)
open Arche.Lessons.Pde.PoissonBall (K area areaEq areaPos extG extCont extHarm extInside Wform Kpos)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}
  {U : Set (E n)} {x : E n}

/-- The first time at which `x + B_t` is not in `U`. -/
noncomputable def leave (U : Set (E n)) (x : E n) (B : ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω) : ℝ≥0∞ :=
  first Uᶜ 0 fun t => x + pt B t ω

/-- The place `x + B_τ` at this time. -/
noncomputable def place (U : Set (E n)) (x : E n) (B : ℝ≥0 → Ω → Fin n → ℝ) (ω : Ω) : E n :=
  x + pt B (leave U x B ω).toNNReal ω

/-! ### Continuous paths for all outcomes -/

/-- A Brownian motion in `ℝⁿ` can be changed on a set of outcomes of probability `0` such that all
paths are continuous. -/
theorem exists_continuous_vector (h : IsBrownianIn B P) :
    ∃ B' : ℝ≥0 → Ω → Fin n → ℝ, IsBrownianIn B' P ∧ (∀ ω, Continuous fun t => B' t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω := by
  choose C h1 h2 h3 using fun i => exists_continuous (h.coord i)
  have e : ∀ᵐ ω ∂P, ∀ i t, C i t ω = B t ω i := ae_all_iff.2 h3
  refine ⟨fun t ω i => C i t ω, ⟨h1, ?_⟩, fun ω => continuous_pi fun i => h2 i ω, ?_⟩
  · exact h.indep.congr fun i => (h3 i).mono fun ω hω => funext fun t => (hω t).symm
  · filter_upwards [e] with ω hω t
    exact funext fun i => hω i t

omit [MeasurableSpace Ω] in
/-- What happens almost surely does not change, and neither do the first time and the place. -/
theorem place_congr {B' : ℝ≥0 → Ω → Fin n → ℝ} {ω : Ω} (h : ∀ t, B' t ω = B t ω) :
    leave U x B' ω = leave U x B ω ∧ place U x B' ω = place U x B ω := by
  have e (t : ℝ≥0) : pt B' t ω = pt B t ω := by rw [pt, pt, h]
  have e' : leave U x B' ω = leave U x B ω := by simp only [leave, e]
  exact ⟨e', by rw [place, place, e', e]⟩

/-- A continuous path leaves an open set through its border. -/
theorem place_mem (op : IsOpen U) {f : ℝ≥0 → E n} (hf : Continuous f) (h0 : f 0 ∈ U)
    (ht : first Uᶜ 0 f < ∞) : f (first Uᶜ 0 f).toNNReal ∈ closure U \ U := by
  have h1 := (first_mem op.isClosed_compl hf ht).2
  refine ⟨?_, h1⟩
  set T := (first Uᶜ 0 f).toNNReal with hT
  have eT : (T : ℝ≥0∞) = first Uᶜ 0 f := ENNReal.coe_toNNReal ht.ne
  have h2 : T ≠ 0 := fun h => h1 (by rwa [h])
  have h3 : T ∈ closure (Iio T) := by
    rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h2⟩]; exact self_mem_Iic
  refine map_mem_closure hf h3 fun s hs => not_not.1 fun h4 => ?_
  exact (first_le zero_le h4).not_gt (by rw [← eT]; exact_mod_cast hs)

/-- So `x + B_τ` is on the border of `U`. -/
theorem place_border (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (op : IsOpen U)
    (hx : x ∈ U) {ω : Ω} (ht : leave U x B ω < ∞) : place U x B ω ∈ closure U \ U :=
  place_mem op (f := fun t => x + pt B t ω) (continuous_const.add (continuous_pt hc ω))
    (by simpa [pt, h.zero] using hx) ht

theorem leave_finite (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n)
    (bd : Bornology.IsBounded U) (x : E n) : ∀ᵐ ω ∂P, leave U x B ω < ∞ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 bd
  filter_upwards [unbounded h hc hn] with ω hω
  obtain ⟨t, ht⟩ := hω (R + ‖x‖)
  refine (first_le zero_le fun h1 => ?_).trans_lt (ENNReal.coe_lt_top (r := t))
  have h2 := hR _ h1
  have h3 := norm_sub_le (x + pt B t ω) x
  rw [add_sub_cancel_left] at h3
  linarith

theorem measurable_place (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω)
    (op : IsOpen U) (x : E n) : Measurable (place U x B) := by
  have hS : IsClosed {y : E n | x + y ∈ Uᶜ} :=
    op.isClosed_compl.preimage (continuous_const.add continuous_id)
  have e : leave U x B = fun ω => first {y : E n | x + y ∈ Uᶜ} 0 fun t => pt B t ω :=
    funext fun ω => first_congr (fun t => Iff.rfl) 0
  have := measurable_place_at h hc (isStoppingTime_first (continuous_pt hc) hS 0)
  have : Measurable fun ω => pt B (leave U x B ω).toNNReal ω := by simpa only [e] using this
  exact this.const_add x

/-- The Dirichlet problem, if all paths are continuous. -/
theorem formula (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) {u : E n → ℝ} (cu : ContinuousOn u (closure U))
    (hu : Harm U u) (hx : x ∈ U) :
    Integrable (fun ω => u (place U x B ω)) P ∧ u x = ∫ ω, u (place U x B ω) ∂P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := h.isProbabilityMeasure
  have c := continuous_pt hc
  -- `u` on the closure of `U` is bounded; extend it to a bounded continuous function `v`
  obtain ⟨M, hM⟩ := bd.isCompact_closure.exists_bound_of_continuousOn cu
  have xM := (norm_nonneg _).trans (hM x (subset_closure hx))
  obtain ⟨v, h1, h2⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    ⟨(closure U).domRestrict u, continuousOn_iff_continuous_domRestrict.1 cu⟩ (t := Icc (-M) M)
    (fun y => abs_le.1 (hM y y.2)) ⟨0, by simpa using xM⟩ isClosed_closure
  have vu (y : E n) (hy : y ∈ closure U) : v y = u y := congrArg (fun f => f ⟨y, hy⟩) h2
  -- the radius: half of the distance from the complement
  have ne : (Uᶜ).Nonempty := by
    refine nonempty_compl.2 fun e => ?_
    rw [e] at bd
    exact NormedSpace.unbounded_univ ℝ (E n) bd
  let ρ : E n → ℝ := fun y => infDist (x + y) Uᶜ / 2
  have cρ : Continuous ρ := by
    have := continuous_infDist_pt (s := Uᶜ)
    fun_prop
  have pos (y : E n) : 0 < ρ y ↔ x + y ∈ U := by
    rw [← notMem_compl_iff, op.isClosed_compl.notMem_iff_infDist_pos ne]
    exact (div_pos_iff_of_pos_right two_pos)
  have zero (y : E n) : ρ y = 0 ↔ x + y ∈ Uᶜ := by
    rw [← not_iff_not, notMem_compl_iff, ← pos]
    exact (div_nonneg infDist_nonneg zero_le_two).lt_iff_ne'.symm
  have near (a b : E n) (hb : 0 < ρ b) (hd : dist a b ≤ ρ b) : x + a ∈ U := by
    refine not_not.1 fun h3 => ?_
    have h4 := infDist_le_dist_of_mem (x := x + b) (show x + a ∈ Uᶜ from h3)
    rw [dist_add_left, dist_comm] at h4
    have : infDist (x + b) Uᶜ = 2 * ρ b := by ring
    linarith
  have eT (ω : Ω) : first {a | ρ a = 0} 0 (fun t => pt B t ω) = leave U x B ω :=
    first_congr (fun t => zero _) 0
  have fin := leave_finite h hc hn bd x
  have key := mean_first (v := fun y => v (x + y)) h hc hn cρ ((pos 0).2 (by simpa))
    (fun a b hb hd => (pos a).2 (near a b hb hd)) (fin.mono fun ω hω => by rwa [eT])
    (by fun_prop) (M := M) (fun y => abs_le.2 (h1 _)) fun a ha => ?_
  · have ep : ∀ᵐ ω ∂P, v (place U x B ω) = u (place U x B ω) := by
      filter_upwards [fin] with ω hω
      exact vu _ (place_border h hc op hx hω).1
    refine ⟨Integrable.congr (.of_bound (v.continuous.measurable.comp
      (measurable_place h hc op x)).aestronglyMeasurable M (ae_of_all _ fun ω => abs_le.2 (h1 _))) ep, ?_⟩
    · simp only [add_zero, eT] at key
      rw [← vu x (subset_closure hx), key]
      exact integral_congr_ae ep
  · -- the mean value property on the sphere around `x + a` with the radius `ρ a`
    have hs : closedBall (x + a) (ρ a) ⊆ U := fun z hz => by
      have := near (z - x) a ha (by
        rw [← dist_add_left x, add_sub_cancel]; exact hz)
      rwa [add_sub_cancel] at this
    have m := (means op hu ha hs).2
    have e : surface (fun y => v (x + (a + y))) (ρ a) = surface (fun y => u (x + a + y)) (ρ a) := by
      refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      simp only [← add_assoc]
      refine vu _ (subset_closure (hs ?_))
      simp [norm_smul, abs_of_pos ha]
    rw [e, m, ← vu _ (subset_closure ((pos a).1 ha)), areaEq]
    exact inv_mul_cancel_left₀ areaPos.ne' _

theorem integral_density {α : Type*} [MeasurableSpace α] {μ : Measure α} {k g : α → ℝ}
    (mk : AEMeasurable k μ) (k0 : ∀ a, 0 ≤ k a) :
    ∫ a, g a ∂μ.withDensity (fun a => ENNReal.ofReal (k a)) = ∫ a, k a * g a ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ mk.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun a => by simp only [ENNReal.toReal_ofReal (k0 a), smul_eq_mul])

theorem integral_sphere {ν : Measure (S n)} {g : E n → ℝ} (cg : Continuous g) :
    ∫ y, g y ∂ν.map Subtype.val = ∫ θ : S n, g θ.1 ∂ν :=
  integral_map measurable_subtypeVal.aemeasurable cg.aestronglyMeasurable

/-- For the unit ball the Poisson kernel is the density of the place, with respect to the surface
measure. -/
theorem density (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n)
    (hx : x ∈ ball (0 : E n) 1) : P.map (place (ball 0 1) x B) =
      ((σ n).withDensity fun θ => ENNReal.ofReal ((area n)⁻¹ * K x θ.1)).map Subtype.val := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := h.isProbabilityMeasure
  have mp := measurable_place h hc isOpen_ball (U := ball 0 1) x
  have iK := (Arche.Lessons.Pde.PoissonBall.intK hx).const_mul (area n)⁻¹
  have := isFiniteMeasure_withDensity_ofReal iK.2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  -- the solution `f` with the values `g` on the sphere
  let g' : S n → ℝ := fun θ => g θ.1
  have cg : Continuous g' := g.continuous.comp continuous_subtypeVal
  have f1 := (formula h hc hn isOpen_ball isBounded_ball (u := extG g')
    (by rw [closure_ball _ one_ne_zero]; exact extCont cg) (extHarm cg) hx).2
  have e1 : ∀ᵐ ω ∂P, extG g' (place (ball 0 1) x B ω) = g (place (ball 0 1) x B ω) := by
    filter_upwards [leave_finite h hc hn isBounded_ball x] with ω hω
    have h1 := place_border h hc isOpen_ball hx hω
    rw [closure_ball _ one_ne_zero, closedBall_sdiff_ball] at h1
    exact dite_eq_left (show place (ball 0 1) x B ω ∈ S n from h1)
  have e2 : ∫ y, g y ∂P.map (place (ball 0 1) x B) = ∫ ω, g (place (ball 0 1) x B ω) ∂P :=
    integral_map mp.aemeasurable g.continuous.aestronglyMeasurable
  have e3 := (extInside g' hx).symm.trans f1
  rw [Wform, integral_congr_ae e1] at e3
  refine e2.trans (e3.symm.trans ?_)
  refine Eq.trans ?_ (integral_sphere g.continuous).symm
  exact (integral_density (g := g') iK.1.aemeasurable fun θ =>
    mul_nonneg (inv_nonneg.2 areaPos.le) (Kpos hx _)).symm

/-- `prob.brownian.dirichlet.proof`. Here `leave U x B` is the first time `τ` with `x + B_τ ∉ U`,
`place U x B` is `x + B_τ`, and `n ≥ 1`. The last two parts are the second paragraph of the
statement: each continuous function on the border of a ball belongs to such a `u`, and for the unit
ball the distribution of `x + B_τ` has the density `P(x, θ) = (1 - |x|²) / (n v_n |x - θ|ⁿ)` with
respect to the surface measure `σ`. -/
theorem dirichlet (hn : 0 < n) (h : IsBrownianIn B P) :
    (∀ (U : Set (E n)), IsOpen U → Bornology.IsBounded U → ∀ u : E n → ℝ,
      ContinuousOn u (closure U) → Harm U u → ∀ x ∈ U,
        (∀ᵐ ω ∂P, leave U x B ω < ∞) ∧ Integrable (fun ω => u (place U x B ω)) P ∧
          u x = ∫ ω, u (place U x B ω) ∂P) ∧
    (∀ (a : E n) (r : ℝ), 0 < r → ∀ g : E n → ℝ, ContinuousOn g (sphere a r) →
      ∃ u : E n → ℝ, ContinuousOn u (closedBall a r) ∧ Harm (ball a r) u ∧ EqOn u g (sphere a r)) ∧
    ∀ x ∈ ball (0 : E n) 1, P.map (place (ball 0 1) x B) =
      ((σ n).withDensity fun θ =>
        ENNReal.ofReal ((n * volume.real (ball (0 : E n) 1))⁻¹ *
          ((1 - ‖x‖ ^ 2) / ‖x - θ.1‖ ^ n))).map Subtype.val := by
  -- Change `B` on a set of probability `0` such that all paths are continuous.
  obtain ⟨B', h', hc, e⟩ := exists_continuous_vector h
  refine ⟨fun U op bd u cu hu x hx => ?_, fun a r hr g cg => BallProblem.exists_solution hn a hr cg,
    fun x hx => ?_⟩
  · have e1 : ∀ᵐ ω ∂P, u (place U x B' ω) = u (place U x B ω) := by
      filter_upwards [e] with ω hω using by rw [(place_congr hω).2]
    obtain ⟨h1, h2⟩ := formula h' hc hn op bd cu hu hx
    refine ⟨?_, h1.congr e1, h2.trans (integral_congr_ae e1)⟩
    filter_upwards [e, leave_finite h' hc hn bd x] with ω h3 h4
    rwa [← (place_congr h3).1]
  · refine (Measure.map_congr ?_).trans (density h' hc hn hx)
    filter_upwards [e] with ω hω using (place_congr hω).2.symm

end Arche.Lessons.Brownian.Dirichlet
