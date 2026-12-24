import Arche.Lessons.PlaneFlows.SharedB
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Arche.Lessons.PlaneFlows.Lyapunov
open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {f : E → E} {V : E → ℝ} {U : Set E} {p : E}

/-- The hypotheses on `f` and `V`. -/
structure Setting (f : E → E) (V : E → ℝ) (U : Set E) (p : E) : Prop where
  isOpen : IsOpen U
  mem : p ∈ U
  smooth : ContDiffOn ℝ 1 f U
  zero : f p = 0
  smoothV : ContDiffOn ℝ 1 V U
  zeroV : V p = 0
  pos : ∀ y ∈ U, y ≠ p → 0 < V y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- A continuous function that is positive on a compact set is at least a positive number there. -/
lemma positive_min {S : Set E} (hS : IsCompact S) (hV : ContinuousOn V S) (pos : ∀ y ∈ S, 0 < V y) :
    ∃ m > 0, ∀ y ∈ S, m ≤ V y := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨y, hy, h⟩ := hS.exists_isMinOn ne hV
    exact ⟨V y, pos y hy, fun z hz => h hz⟩

/-- Step 1, the wall: a solution that starts near `p` does not reach the sphere of radius `ε`. -/
lemma wall (h : Setting f V U p) (hle : ∀ y ∈ U, lie f V y ≤ 0) {ε : ℝ} (e0 : 0 < ε)
    (hB : closedBall p ε ⊆ U) :
    ∃ δ > 0, δ < ε ∧ ∀ (x : ℝ → E) (I : Set ℝ), I.OrdConnected → I ⊆ Ici 0 → (0:ℝ) ∈ I →
      IsSol f U x I → ‖x 0 - p‖ < δ → ∀ t ∈ I, ‖x t - p‖ < ε := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨m, m0, hm⟩ := positive_min (isCompact_sphere p ε)
    (h.smoothV.continuousOn.mono (sphere_subset_closedBall.trans hB))
    (fun y hy => h.pos y (hB (sphere_subset_closedBall hy))
      (ne_of_mem_sphere hy e0.ne'))
  have near : ∀ᶠ y in 𝓝 p, V y < m := by
    have := h.smoothV.continuousOn.continuousAt (h.isOpen.mem_nhds h.mem)
    exact this.eventually_lt continuousAt_const (by rwa [h.zeroV])
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 near
  refine ⟨min δ (ε / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro x I hI hI0 h0 hx hx0 t ht
  by_contra! far
  have sub : Icc 0 t ⊆ I := hI.out h0 ht
  have c : ContinuousOn (fun s => ‖x s - p‖) (Icc 0 t) :=
    ((hx.continuousOn.mono sub).sub continuousOn_const).norm
  have e : ε ∈ Icc ‖x 0 - p‖ ‖x t - p‖ :=
    ⟨(hx0.trans_le (min_le_right _ _)).le.trans (by linarith), far⟩
  obtain ⟨s, hs, hsε⟩ := intermediate_value_Icc (hI0 ht) c e
  have a := (hx.antitone' h.isOpen h.smoothV hI.convex fun t ht => hle _ (hx t ht).1)
    h0 (sub hs) hs.1
  have b := hδ (y := x 0) (by rw [dist_eq_norm]; exact hx0.trans_le (min_le_left _ _))
  exact absurd (hm (x s) (by rw [mem_sphere_iff_norm]; exact hsε)) (not_le.2 (a.trans_lt b))

/-- Step 1. Part (a). -/
theorem step1 (h : Setting f V U p) (hle : ∀ y ∈ U, lie f V y ≤ 0) : Stable f U p := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine ⟨⟨h.mem, h.zero⟩, fun ε e0 => ?_⟩
  obtain ⟨r, r0, hr⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds h.mem)
  have hB : closedBall p (min ε r) ⊆ U := (closedBall_subset_closedBall (min_le_right _ _)).trans hr
  obtain ⟨δ, d0, dε, hδ⟩ := wall h hle (by positivity) hB
  refine ⟨δ, d0, fun y _ hy => ?_⟩
  obtain ⟨x, hx, x0, -⟩ := exists_forward h.isOpen h.smooth (isCompact_closedBall p (min ε r)) hB
    (y := y) (by rw [mem_closedBall_iff_norm]; exact (hy.trans dε).le)
    fun T hT x hx x0 t ht => by
      rw [mem_closedBall_iff_norm]
      exact (hδ x (Icc 0 T) ordConnected_Icc (fun s hs => hs.1) ⟨le_rfl, hT⟩ hx (x0 ▸ hy) t ht).le
  exact ⟨x, hx, x0, fun t ht => (hδ x (Ici 0) ordConnected_Ici Subset.rfl self_mem_Ici hx
    (x0 ▸ hy) t ht).trans_le (min_le_left _ _)⟩

/-- Step 2. Part (b). -/
theorem step2 (h : Setting f V U p) (hlt : ∀ y ∈ U, y ≠ p → lie f V y < 0) :
    AsympStable f U p := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hle (y) (hy : y ∈ U) : lie f V y ≤ 0 := by
    by_cases e : y = p
    · simp [e, lie, h.zero]
    · exact (hlt y hy e).le
  refine ⟨step1 h hle, ?_⟩
  obtain ⟨ε, e0, hB⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds h.mem)
  obtain ⟨δ, d0, dε, hδ⟩ := wall h hle e0 hB
  refine ⟨δ, d0, fun x hx hx0 => ?_⟩
  have inB := hδ x (Ici 0) ordConnected_Ici Subset.rfl self_mem_Ici hx hx0
  have V0 (y) (hy : y ∈ U) : 0 ≤ V y := by
    by_cases e : y = p
    · rw [e, h.zeroV]
    · exact (h.pos y hy e).le
  obtain ⟨l, l0, hl, lim⟩ := tendsto_of_antitone
    (hx.antitone' h.isOpen h.smoothV (convex_Ici 0) fun t ht => hle _ (hx t ht).1)
    (fun t ht => V0 _ (hx t ht).1)
  -- the compact sets between two spheres
  have ann (η : ℝ) : IsCompact (closedBall p ε \ ball p η) := (isCompact_closedBall p ε).diff isOpen_ball
  have annU (η : ℝ) : closedBall p ε \ ball p η ⊆ U := sdiff_subset.trans hB
  have annp {η : ℝ} (hη : 0 < η) (y) (hy : y ∈ closedBall p ε \ ball p η) : y ≠ p := by
    rintro rfl; exact hy.2 (mem_ball_self hη)
  have mem {η t : ℝ} (ht : 0 ≤ t) (hη : η ≤ ‖x t - p‖) : x t ∈ closedBall p ε \ ball p η :=
    ⟨mem_closedBall_iff_norm.2 (inB t ht).le, by rw [mem_ball_iff_norm]; exact not_lt.2 hη⟩
  have lz : l = 0 := by
    by_contra ne
    have lp : 0 < l := lt_of_le_of_ne l0 (Ne.symm ne)
    have near : ∀ᶠ y in 𝓝 p, V y < l :=
      (h.smoothV.continuousOn.continuousAt (h.isOpen.mem_nhds h.mem)).eventually_lt
        continuousAt_const (by rwa [h.zeroV])
    obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff.1 near
    have out (t) (ht : 0 ≤ t) : η ≤ ‖x t - p‖ := by
      by_contra! c
      exact (hl t ht).not_gt (hη (by rwa [dist_eq_norm]))
    obtain ⟨c, c0, hc⟩ := positive_min (V := fun y => -lie f V y) (ann η)
      ((lie_continuousOn h.isOpen h.smooth.continuousOn h.smoothV).mono (annU η)).neg
      (fun y hy => neg_pos.2 (hlt y (annU η hy) (annp η0 y hy)))
    have dec := hx.antitone h.isOpen h.smoothV (convex_Ici 0) (c := c)
      fun t ht => by linarith [hc _ (mem ht (out t ht))]
    have T0 : 0 ≤ (V (x 0) + 1) / c := by
      have := V0 _ (hx 0 self_mem_Ici).1; positivity
    have a := dec self_mem_Ici T0 T0
    simp only [mul_zero, add_zero, mul_div_cancel₀ _ c0.ne'] at a
    linarith [V0 _ (hx _ T0).1]
  rw [lz] at lim
  rw [Metric.tendsto_atTop']
  intro ε₁ e1
  obtain ⟨m, m0, hm⟩ := positive_min (ann ε₁) (h.smoothV.continuousOn.mono (annU ε₁))
    (fun y hy => h.pos y (annU ε₁ hy) (annp e1 y hy))
  obtain ⟨T, hT⟩ := eventually_atTop.1 (lim.eventually_lt_const m0)
  refine ⟨max T 0, fun t ht => ?_⟩
  rw [dist_eq_norm]
  by_contra! c
  have t0 := (le_max_right T 0).trans ht.le
  exact (hT t ((le_max_left T 0).trans ht.le)).not_ge (hm _ (mem t0 c))

/-- ana.plane-flows.lyapunov.proof. Both parts of the theorem in `ℝⁿ`, with
`V̇(x) = ⟨∇V(x), f(x)⟩`. -/
theorem lyapunov {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f U)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ U) (fp : f p = 0)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V U) (Vp : V p = 0)
    (pos : ∀ x ∈ U, x ≠ p → 0 < V x) :
    ((∀ x ∈ U, inner ℝ (gradient V x) (f x) ≤ 0) → Stable f U p) ∧
    ((∀ x ∈ U, x ≠ p → inner ℝ (gradient V x) (f x) < 0) → AsympStable f U p) :=
  have h : Setting f V U p := ⟨hU, hp, hf, fp, hV, Vp, pos⟩
  ⟨step1 h, step2 h⟩
end Arche.Lessons.PlaneFlows.Lyapunov
