import Arche.Lessons.Brownian.RingExit
import Arche.Lessons.MeasureTheory.BorelCantelli

/-! In the plane Brownian motion comes back near every point again and again but hits no given point,
and in space it goes to infinity: `prob.brownian.recurrence.proof`. Step 1 is in `RingExit.lean`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Recurrence
open StoppingTimes Restart PathSpace Rotation SphereExit WalkMeans Dirichlet RingExit
open Arche.Lessons.Brownian.Vector Arche.Lessons.MeasureTheory.BorelCantelli
open Arche.Lessons.Pde.MeanValue (E)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}
  {x y : E n} {r : ℝ}

/-- The events that a path `a + w` meets a closed set, as subsets of `ℝⁿ` and the path space. -/
theorem measurableSet_meets {S : Set (E n)} (hS : IsClosed S) :
    MeasurableSet {p : E n × Paths (E n) | ∃ t, p.1 + p.2.1 t ∈ S} := by
  have h1 : IsClosed {q : E n × E n | q.1 + q.2 ∈ S} := hS.preimage continuous_add
  have h2 := measurable_first h1 (measurableSet_Iio (a := ∞))
  convert h2 using 1
  ext p
  simp [first_lt_iff]

omit [MeasurableSpace Ω] in
/-- The motion after `τ`, seen from the place at the time `τ`. -/
theorem later_add (hc : ∀ ω, Continuous fun t => pt B t ω) (τ : Ω → ℝ≥0∞) (z : E n) (ω : Ω) (t : ℝ≥0) :
    pt B (τ ω).toNNReal ω - z + (later hc τ ω).1 t = pt B ((τ ω).toNNReal + t) ω - z := by
  simp only [later, toPaths, after]; abel

/-- A path that starts outside the ball of radius `r` and does not meet the sphere stays outside. -/
theorem stays {f : ℝ≥0 → E n} (hf : Continuous f) (h0 : r < ‖f 0‖) (h : ∀ t, ‖f t‖ ≠ r) (t : ℝ≥0) :
    r < ‖f t‖ := by
  by_contra h1
  obtain ⟨s, -, -, h2⟩ := Reflection.exists_eq (f := fun t => -‖f t‖) hf.norm.neg
    (zero_le : 0 ≤ t) (a := -r) (by linarith) (by linarith)
  exact h s (neg_injective h2)

/-! ### Step 2: the plane -/

/-- From each point the path hits the disc of radius `r` around `0` almost surely. -/
theorem hits_disc {B : ℝ≥0 → Ω → Fin 2 → ℝ} (h : IsBrownianIn B P)
    (hc : ∀ ω, Continuous fun t => B t ω) (hr : 0 < r) (x : E 2) :
    ∀ᵐ ω ∂P, ∃ t, ‖x + pt B t ω‖ ≤ r := by
  have := h.isProbabilityMeasure
  rcases le_or_gt ‖x‖ r with h1 | h1
  · exact ae_of_all _ fun ω => ⟨0, by simpa [pt, h.zero] using h1⟩
  have lim : Tendsto (fun N : ℕ => (g 2 ‖x‖ - g 2 N) / (g 2 r - g 2 N)) atTop (𝓝 1) := by
    -- `g(R) → -∞`
    have h2 : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun N : ℕ => (g 2 ‖x‖ - g 2 r) / (g 2 r - g 2 N)) atTop (𝓝 0) := by
      refine Tendsto.const_div_atTop ?_ _
      simp only [g, ite_true, sub_neg_eq_add]
      exact tendsto_atTop_add_const_left _ _ h2
    have h4 := h3.const_add 1
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop r] with N hN
    have := (sub_pos.2 (g_lt le_rfl hr hN)).ne'
    field_simp
    ring
  have h5 := tendsto_nhds_unique (tendsto_ring h hc le_rfl hr h1) lim
  have h6 : ∀ᵐ ω ∂P, exitTime r (fun t => x + pt B t ω) < ∞ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt (measurable_exitTime h hc x r) measurable_const)).2
      ((ENNReal.toReal_eq_one_iff _).1 h5)
  filter_upwards [h6] with ω hω
  obtain ⟨t, -, ht, -⟩ := first_lt_iff.1 hω
  exact ⟨t, (mem_sphere_zero_iff_norm.1 ht).le⟩

/-- Part (a): one event of probability `1` for all open sets `V`. -/
theorem part_a {B : ℝ≥0 → Ω → Fin 2 → ℝ} (h : IsBrownianIn B P)
    (hc : ∀ ω, Continuous fun t => B t ω) :
    ∀ᵐ ω ∂P, ∀ V : Set (E 2), IsOpen V → V.Nonempty → ¬ BddAbove {t : ℝ≥0 | pt B t ω ∈ V} := by
  have := h.isProbabilityMeasure
  have c := continuous_pt hc
  -- after each integer time the path hits the disc around `z` with the radius `r`
  have disc (N : ℕ) (z : E 2) {r : ℝ} (hr : 0 < r) :
      ∀ᵐ ω ∂P, ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ dist (pt B t ω) z ≤ r := by
    have hτ : IsStoppingTime (pt B) fun _ => ((N : ℝ≥0) : ℝ≥0∞) := isStoppingTime_const _
    have key := freeze_ae (Rotation.restarts h hc) hτ (ae_of_all _ fun _ => ENNReal.coe_lt_top)
      ((measurable_at (measurable_pt h) c hτ).sub_const z)
      (measurableSet_meets (isClosed_closedBall (x := (0 : E 2)) (ε := r)))
      (ae_of_all _ fun ω => (hits_disc h hc hr _).mono fun ω' ⟨t, ht⟩ =>
        ⟨t, mem_closedBall_zero_iff.2 ht⟩)
    filter_upwards [key] with ω ⟨t, ht⟩
    replace ht : _ + (later c _ ω).1 t ∈ closedBall 0 r := ht
    rw [later_add c (fun _ => ((N : ℝ≥0) : ℝ≥0∞)), ENNReal.toNNReal_coe, mem_closedBall_zero_iff,
      ← dist_eq_norm] at ht
    exact ⟨N + t, le_self_add, ht⟩
  -- countably many discs
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (E 2)
  have all : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ z ∈ D, ∀ m : ℕ,
      ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ dist (pt B t ω) z ≤ 1 / ((m : ℝ) + 1) :=
    ae_all_iff.2 fun N => (ae_ball_iff hD).2 fun z _ => ae_all_iff.2 fun m => disc N z (by positivity)
  filter_upwards [all] with ω hω V hV ⟨v, hv⟩ ⟨T, hT⟩
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.1 hV v hv
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  obtain ⟨z, hz, hz'⟩ := hd.exists_dist_lt v (half_pos hδ)
  obtain ⟨N, hN⟩ := exists_nat_gt T
  obtain ⟨t, h1, h2⟩ := hω N z hz m
  refine (hN.trans_le h1).not_ge (hT (hs ?_))
  rw [mem_ball]
  linarith [dist_triangle (pt B t ω) z v, dist_comm v z]

/-! ### Step 3: points -/

/-- A path that starts at `x ≠ 0` never hits `0`. -/
theorem misses_zero (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 2 ≤ n)
    (hx : x ≠ 0) : ∀ᵐ ω ∂P, ∀ t, x + pt B t ω ≠ 0 := by
  have := h.isProbabilityMeasure
  have px := norm_pos_iff.2 hx
  have c (ω : Ω) : Continuous fun t => x + pt B t ω := continuous_const.add (continuous_pt hc ω)
  have z (ω : Ω) : x + pt B 0 ω = x := by simp [pt, h.zero]
  -- `0` is not hit before the sphere of radius `R`
  have before (R : ℝ) (hR : ‖x‖ < R) :
      ∀ᵐ ω ∂P, ¬ exitTime 0 (fun t => x + pt B t ω) < exitTime R fun t => x + pt B t ω := by
    have lim : Tendsto (fun r => ENNReal.ofReal ((g n ‖x‖ - g n R) / (g n r - g n R))) (𝓝[>] 0)
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp (Tendsto.const_div_atTop ?_ _)
      exact tendsto_atTop_add_const_right _ _ (tendsto_g_zero hn)
    refine measure_mono_null (t := {ω | exitTime 0 (fun t => x + pt B t ω) <
      exitTime R fun t => x + pt B t ω}) (fun ω hω => not_not.1 hω) (le_antisymm (ge_of_tendsto lim ?_) zero_le)
    filter_upwards [Ioo_mem_nhdsGT px] with r hr
    rw [← ring h hc hn hr.1 hr.2 hR, ofReal_measureReal]
    refine measure_mono fun ω hω => ?_
    refine lt_of_le_of_lt ?_ (mem_ofPred_eq ▸ hω)
    -- on the way to `0` the path meets the sphere of radius `r`
    refine le_iInf fun t => ?_
    have h1 : ‖x + pt B t.1 ω‖ = 0 := mem_sphere_zero_iff_norm.1 t.2.2
    obtain ⟨s, -, h2, h3⟩ := Reflection.exists_eq (f := fun t => -‖x + pt B t ω‖) (c ω).norm.neg
      (zero_le : 0 ≤ t.1) (a := -r) (by rw [z]; linarith [hr.2]) (by rw [h1]; linarith [hr.1])
    exact (first_le zero_le (mem_sphere_zero_iff_norm.2 (neg_injective h3))).trans
      (by exact_mod_cast h2)
  have all : ∀ᵐ ω ∂P, ∀ N : ℕ, ‖x‖ < N →
      ¬ exitTime 0 (fun t => x + pt B t ω) < exitTime N fun t => x + pt B t ω :=
    ae_all_iff.2 fun N => by
      by_cases hN : ‖x‖ < N
      · filter_upwards [before N hN] with ω hω _ using hω
      · exact ae_of_all _ fun ω h1 => (hN h1).elim
  filter_upwards [all] with ω hω t ht
  -- the path is bounded up to the time `t`
  obtain ⟨M, hM⟩ := late_exit (c ω) t
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ M)
  refine hω N ((le_max_left _ _).trans_lt hN) (lt_of_le_of_lt ?_ (hM N ((le_max_right _ _).trans_lt hN)))
  exact first_le zero_le (mem_sphere_zero_iff_norm.2 (by rw [ht, norm_zero]))

/-- Part (b): first let `y` be different from the start `0`; for the start itself consider the path
from a time `ε > 0` on. -/
theorem part_b (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 2 ≤ n) (y : E n) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → pt B t ω ≠ y := by
  have := h.isProbabilityMeasure
  have c := continuous_pt hc
  rcases ne_or_eq y 0 with hy | rfl
  · filter_upwards [misses_zero h hc hn (neg_ne_zero.2 hy)] with ω hω t _ ht
    exact hω t (by rw [ht, neg_add_cancel])
  have from_ (ε : ℝ≥0) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ t, pt B (ε + t) ω ≠ 0 := by
    have hτ : IsStoppingTime (pt B) fun _ => (ε : ℝ≥0∞) := isStoppingTime_const _
    have h0 : ∀ᵐ ω ∂P, pt B ε ω - 0 ≠ 0 := by
      filter_upwards [Reflection.null_point (h.coord ⟨0, by omega⟩) hε 0] with ω hω h1
      exact hω (congrArg (fun z : E n => z ⟨0, by omega⟩) (sub_eq_zero.1 h1))
    have key := freeze_ae (Rotation.restarts h hc) hτ (ae_of_all _ fun _ => ENNReal.coe_lt_top)
      ((measurable_at (measurable_pt h) c hτ).sub_const 0)
      (measurableSet_meets (isClosed_singleton (x := (0 : E n)))).compl
      (h0.mono fun ω hω => (misses_zero h hc hn hω).mono fun ω' h1 ⟨t, ht⟩ => h1 t ht)
    filter_upwards [key] with ω hω t ht
    refine hω ⟨t, ?_⟩
    simp only
    rw [later_add c (fun _ => (ε : ℝ≥0∞)), ENNReal.toNNReal_coe, ht, sub_self]
    rfl
  filter_upwards [ae_all_iff.2 fun m : ℕ => from_ (1 / ((m : ℝ≥0) + 1)) (by positivity)] with ω hω t ht
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht
  obtain ⟨s, rfl⟩ := exists_add_of_le hm.le
  exact hω m s

/-! ### Step 4: space -/

/-- For `n ≥ 3` a path that starts at `x` hits the ball of radius `r < |x|` with the probability
`(r / |x|)^{n-2}`. -/
theorem prob_hit (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 3 ≤ n)
    (hr : 0 < r) (h1 : r < ‖x‖) :
    P.real {ω | exitTime r (fun t => x + pt B t ω) < ∞} = (r / ‖x‖) ^ (n - 2) := by
  refine tendsto_nhds_unique (tendsto_ring h hc (by omega) hr h1) ?_
  have h2 : n ≠ 2 := by omega
  -- `g(R) → 0`
  have h3 : Tendsto (fun N : ℕ => g n N) atTop (𝓝 0) := by
    simp only [g, h2, ite_false]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  have h4 : g n r - 0 ≠ 0 := by simp only [g, h2, ite_false, sub_zero]; positivity
  have h5 := (tendsto_const_nhds (x := g n ‖x‖)).sub h3 |>.div (tendsto_const_nhds.sub h3) h4
  convert h5 using 2
  simp only [g, h2, ite_false, sub_zero, div_pow]
  rw [inv_div_inv]

/-- Part (c). -/
theorem part_c (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 3 ≤ n) :
    ∀ᵐ ω ∂P, Tendsto (fun t => ‖pt B t ω‖) atTop atTop := by
  have := h.isProbabilityMeasure
  have c := continuous_pt hc
  -- `τ_k` is the first time with `|B| = 4^k`
  let τ (k : ℕ) (ω : Ω) : ℝ≥0∞ := exitTime (4 ^ k) fun t => pt B t ω
  have hτ (k : ℕ) : IsStoppingTime (pt B) (τ k) := isStoppingTime_first c isClosed_sphere 0
  have hτ' : ∀ᵐ ω ∂P, ∀ k, τ k ω < ∞ ∧ ‖pt B (τ k ω).toNNReal ω‖ = 4 ^ k := by
    filter_upwards [unbounded h hc (by omega)] with ω hω k
    obtain ⟨t, ht⟩ := hω (4 ^ k)
    have h1 := exitTime_lt (c ω) (by simp [pt, h.zero]) (by positivity) ht.le
    exact ⟨h1.1.trans_lt ENNReal.coe_lt_top, h1.2⟩
  -- the event that `|B|` takes the value `2^k` after `τ_k`
  let A (k : ℕ) : Set Ω := {ω | ∃ t, ‖pt B ((τ k ω).toNNReal + t) ω‖ = 2 ^ k}
  have hA (k : ℕ) (hk : 0 < k) : P (A k) = ENNReal.ofReal (((1 / 2) ^ k) ^ (n - 2)) := by
    have hlt : (2 : ℝ) ^ k < 4 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne'
    have key := freeze_prob (Rotation.restarts h hc) (hτ k) (hτ'.mono fun ω hω => (hω k).1)
      (measurable_at (measurable_pt h) c (hτ k))
      (measurableSet_meets (isClosed_sphere (x := (0 : E n)) (ε := 2 ^ k)))
    have e : A k = {ω | (pt B (τ k ω).toNNReal ω, later c (τ k) ω) ∈
        {p : E n × Paths (E n) | ∃ t, p.1 + p.2.1 t ∈ sphere 0 (2 ^ k)}} := by
      ext ω
      refine exists_congr fun t => ?_
      have := later_add c (τ k) 0 ω t
      simp only [sub_zero] at this
      simp only [this, mem_sphere_zero_iff_norm]
    rw [e, key]
    have e2 : ∀ᵐ ω ∂P, P {ω' | (pt B (τ k ω).toNNReal ω, toPaths (pt B) c ω') ∈
        {p : E n × Paths (E n) | ∃ t, p.1 + p.2.1 t ∈ sphere 0 (2 ^ k)}} =
          ENNReal.ofReal (((1 / 2) ^ k) ^ (n - 2)) := by
      filter_upwards [hτ'] with ω hω
      have h1 := prob_hit h hc hn (r := 2 ^ k) (x := pt B (τ k ω).toNNReal ω) (by positivity)
        (hlt.trans_eq (hω k).2.symm)
      rw [(hω k).2, ← div_pow, show (2 / 4 : ℝ) = 1 / 2 by norm_num] at h1
      rw [← h1, ofReal_measureReal]
      congr 1
      ext ω'
      simp [exitTime, first_lt_iff, toPaths]
    rw [lintegral_congr_ae e2]; simp
  -- the sum of these probabilities is finite
  have sum : ∑' k, P (A k) ≠ ∞ := by
    have h1 (k : ℕ) : P (A k) ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using prob_le_one
      · rw [hA k hk]
        refine ENNReal.ofReal_le_ofReal ?_
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have bc : ∀ᵐ ω ∂P, ω ∉ often A := measure_eq_zero_iff_ae_notMem.1 (finiteSum sum)
  filter_upwards [bc, hτ'] with ω h1 h2
  simp only [often, mem_iInter, mem_iUnion, not_forall, not_exists] at h1
  obtain ⟨K, hK⟩ := h1
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M (one_lt_two : (1 : ℝ) < 2)
  let k := m + 1 + K
  have hk : (2 : ℝ) ^ k < 4 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  filter_upwards [eventually_ge_atTop (τ k ω).toNNReal] with t ht
  obtain ⟨s, rfl⟩ := exists_add_of_le ht
  have h3 := stays (r := 2 ^ k) (f := fun s => pt B ((τ k ω).toNNReal + s) ω)
    ((c ω).comp (continuous_const.add continuous_id)) (by simpa [(h2 k).2] using hk)
    (fun t ht => hK (m + 1) ⟨t, ht⟩) s
  exact (hm.trans_le (pow_le_pow_right₀ one_le_two (by omega))).le.trans h3.le

/-- `prob.brownian.recurrence.proof`. Here `pt B t ω` is the point `B_t` of the Euclidean space. In
(a) there is one event of probability `1` for all nonempty open sets. -/
theorem recurrence (h : IsBrownianIn B P) :
    (n = 2 → ∀ᵐ ω ∂P, ∀ V : Set (E n), IsOpen V → V.Nonempty →
      ¬ BddAbove {t : ℝ≥0 | pt B t ω ∈ V}) ∧
    (2 ≤ n → ∀ y : E n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → pt B t ω ≠ y) ∧
    (3 ≤ n → ∀ᵐ ω ∂P, Tendsto (fun t => ‖pt B t ω‖) atTop atTop) := by
  -- Change `B` on a set of probability `0` such that all paths are continuous.
  obtain ⟨B', h', hc, e⟩ := exists_continuous_vector h
  have e' : ∀ᵐ ω ∂P, ∀ t, pt B' t ω = pt B t ω := e.mono fun ω hω t => by rw [pt, pt, hω]
  refine ⟨fun hn => ?_, fun hn y => ?_, fun hn => ?_⟩
  · subst hn
    filter_upwards [e', part_a h' hc] with ω h1 h2
    simpa only [h1] using h2
  · filter_upwards [e', part_b h' hc hn y] with ω h1 h2
    simpa only [h1] using h2
  · filter_upwards [e', part_c h' hc hn] with ω h1 h2
    simpa only [h1] using h2

end Arche.Lessons.Brownian.Recurrence
