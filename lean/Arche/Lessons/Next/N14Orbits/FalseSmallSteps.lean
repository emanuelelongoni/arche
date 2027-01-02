import Mathlib.Analysis.PSeries
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.Shared

/-! An orbit whose steps tend to zero and which goes round a cylinder for ever. -/

namespace Arche.Lessons.Next.N14Orbits.FalseSmallSteps

open Filter Topology Arche.Lessons.Next.N14Orbits.Shared

/-- The cylinder `[0,1] × ℝ/ℤ`. -/
abbrev Cyl : Type := Set.Icc (0 : ℝ) 1 × UnitAddCircle

/-- `s ↦ s / (1 + s)` maps `[0,1]` to itself. -/
noncomputable def sink (s : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(s : ℝ) / (1 + s), by
    have h := s.2.1
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩⟩

/-- The map `T(s, θ) = (s / (1 + s), θ + s)`. -/
noncomputable def T (p : Cyl) : Cyl := (sink p.1, p.2 + ((p.1 : ℝ) : UnitAddCircle))

/-- The start `(1, 0)`. -/
noncomputable def start : Cyl := (⟨1, by norm_num, le_rfl⟩, 0)

/-- The harmonic numbers, `H 0 = 0`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := Finset.sum_range_succ _ _

lemma H_mono : Monotone H := monotone_nat_of_le_succ fun n => by
  rw [H_succ]; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma continuous_T : Continuous T := by
  have hs : Continuous sink := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtypeVal.div (continuous_const.add continuous_subtypeVal) ?_
    intro s; have h := s.2.1; exact (by linarith : (0 : ℝ) < 1 + s).ne'
  exact (hs.comp continuous_fst).prodMk
    (continuous_snd.add ((AddCircle.continuous_mk' 1).comp
      (continuous_subtypeVal.comp continuous_fst)))

/-- The rim consists of fixed points. -/
lemma rim_fixed (p : Cyl) (hp : (p.1 : ℝ) = 0) : T p = p := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [T, sink, hp]
  · simp [T, hp]

/-- `T^n(1, 0) = (1/(n+1), H_n)`, by induction. -/
lemma orbit (n : ℕ) : ((T^[n] start).1 : ℝ) = 1 / ((n : ℝ) + 1) ∧
    (T^[n] start).2 = (H n : UnitAddCircle) := by
  induction n with
  | zero => simp [start, H]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · change ((T^[n] start).1 : ℝ) / (1 + ((T^[n] start).1 : ℝ)) = _
      rw [ih.1]; push_cast; field_simp
    · change (T^[n] start).2 + (((T^[n] start).1 : ℝ) : UnitAddCircle) = _
      rw [ih.1, ih.2, H_succ, AddCircle.coe_add]

/-- The distance on the circle is at most the distance of representatives. -/
lemma circle_dist (a b : ℝ) : dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The bound for one step, for the sum of the two distances. -/
lemma step_le (n : ℕ) :
    |((T^[n] start).1 : ℝ) - ((T^[n + 1] start).1 : ℝ)|
        + dist (T^[n] start).2 (T^[n + 1] start).2
      ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1) := by
  have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : dist (T^[n] start).2 (T^[n + 1] start).2 ≤ 1 / ((n : ℝ) + 1) := by
    rw [(orbit n).2, (orbit (n + 1)).2]
    refine (circle_dist _ _).trans ?_
    rw [H_succ, sub_add_cancel_left, abs_neg, abs_of_pos h1]
  have h4 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [(orbit n).1, (orbit (n + 1)).1, h4, abs_of_nonneg (by linarith)]
  linarith

lemma steps_sum_tendsto : Tendsto (fun n : ℕ => |((T^[n] start).1 : ℝ) - ((T^[n + 1] start).1 : ℝ)|
    + dist (T^[n] start).2 (T^[n + 1] start).2) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero (fun n => by positivity) (fun n => (step_le n).trans ?_) h0
  have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

lemma steps_tendsto :
    Tendsto (fun n => dist (T^[n] start) (T^[n + 1] start)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) steps_sum_tendsto
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Subtype.dist_eq, Real.dist_eq]; exact le_add_of_nonneg_right dist_nonneg
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- The numbers `H n` grow beyond every bound. -/
lemma H_unbounded (r : ℝ) : ∃ n, r < H n :=
  (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop r).exists

/-- After every index the orbit comes near to every point of the rim: take the last index `n` with
`H n ≤ θ + m`. -/
lemma rim_near (θ : ℝ) {ε : ℝ} (N : ℕ) (hN : 1 / ((N : ℝ) + 1) < ε) :
    ∃ n ≥ N, ∃ m : ℤ, H n ≤ θ + m ∧ θ + m - H n < 1 / ((n : ℝ) + 1) ∧
      1 / ((n : ℝ) + 1) < ε := by
  classical
  obtain ⟨m, hm⟩ := exists_int_gt (H N - θ)
  have hex := H_unbounded (θ + m)
  have hpos : N < Nat.find hex := by
    by_contra h
    have h1 := H_mono (not_lt.mp h)
    have h2 := Nat.find_spec hex
    linarith
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hle : H n ≤ θ + m := not_lt.mp (Nat.find_min hex (by omega))
  have hlt := Nat.find_spec hex
  rw [hn, H_succ] at hlt
  have hNn : N ≤ n := by omega
  refine ⟨n, hNn, m, hle, by linarith, lt_of_le_of_lt ?_ hN⟩
  have : (N : ℝ) ≤ n := by exact_mod_cast hNn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma rim_subset (p : Cyl) (hp : (p.1 : ℝ) = 0) : p ∈ limitSet T start := by
  intro ε hε N
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective p.2
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  have hK' : 1 / (((max N K : ℕ) : ℝ) + 1) < ε := by
    refine lt_of_le_of_lt ?_ hK
    have : (K : ℝ) ≤ (max N K : ℕ) := by exact_mod_cast le_max_right N K
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨n, hn, m, h1, h2, h3⟩ := rim_near θ (max N K) hK'
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  rw [Prod.dist_eq]
  refine max_lt ?_ ?_
  · rw [Subtype.dist_eq, Real.dist_eq, (orbit n).1, hp, sub_zero, abs_of_pos (by positivity)]
    exact h3
  · have e : p.2 = ((θ + m : ℝ) : UnitAddCircle) := by
      rw [← hθ, AddCircle.coe_add]
      have : ((m : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
      rw [this, add_zero]
    rw [(orbit n).2, e]
    refine (circle_dist _ _).trans_lt ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

/-- Every limit point lies on the rim. -/
lemma limit_on_rim (p : Cyl) (hp : p ∈ limitSet T start) : (p.1 : ℝ) = 0 := by
  by_contra h
  have h0 : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm h)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos h0)
  obtain ⟨n, hn, hd⟩ := hp _ (half_pos h0) K
  have h1 : |1 / ((n : ℝ) + 1) - (p.1 : ℝ)| < (p.1 : ℝ) / 2 := by
    rw [← (orbit n).1, ← Real.dist_eq, ← Subtype.dist_eq]
    exact lt_of_le_of_lt (le_max_left _ _) hd
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
    have : (K : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have := (abs_lt.mp h1).1
  linarith

/-- If the orbit converged, there would be only one limit point. -/
lemma not_convergent : ¬ ∃ p, Tendsto (fun n => T^[n] start) atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  have key : ∀ q ∈ limitSet T start, q = p := by
    intro q hq
    by_contra hne
    have hd : 0 < dist q p / 2 := half_pos (dist_pos.mpr hne)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp _ hd
    obtain ⟨n, hn, h⟩ := hq _ hd N
    have h1 := hN n hn
    have h2 := dist_triangle_left q p (T^[n] start)
    linarith
  have h0 := key (⟨0, le_rfl, zero_le_one⟩, ((0 : ℝ) : UnitAddCircle)) (rim_subset _ rfl)
  have h1 := key (⟨0, le_rfl, zero_le_one⟩, ((1 / 2 : ℝ) : UnitAddCircle)) (rim_subset _ rfl)
  have h2 : ((1 / 2 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) :=
    congrArg Prod.snd (h1.trans h0.symm)
  rw [AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨k, hk⟩ := h2
  have h3 : (2 * k : ℝ) = 1 := by simp at hk; linarith
  have h4 : 2 * k = 1 := by exact_mod_cast h3
  omega

/-- `top.orbits.false-small-steps.witness`. The example with all properties that the prose states,
and with it the negation of `top.orbits.false-small-steps`. -/
theorem witness :
    CompactSpace Cyl ∧ Continuous T ∧ (∀ θ : UnitAddCircle, T (⟨0, le_rfl, zero_le_one⟩, θ)
        = (⟨0, le_rfl, zero_le_one⟩, θ)) ∧
    (∀ n : ℕ, ((T^[n] start).1 : ℝ) = 1 / ((n : ℝ) + 1) ∧
        (T^[n] start).2 = (H n : UnitAddCircle)) ∧
    (∀ n : ℕ, |((T^[n] start).1 : ℝ) - ((T^[n + 1] start).1 : ℝ)|
        + dist (T^[n] start).2 (T^[n + 1] start).2
      ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1)) ∧
    Tendsto (fun n : ℕ => |((T^[n] start).1 : ℝ) - ((T^[n + 1] start).1 : ℝ)|
        + dist (T^[n] start).2 (T^[n + 1] start).2) atTop (𝓝 0) ∧
    Tendsto (fun n => dist (T^[n] start) (T^[n + 1] start)) atTop (𝓝 0) ∧
    limitSet T start = {p | (p.1 : ℝ) = 0} ∧
    (∀ p ∈ limitSet T start, T p = p) ∧
    (¬ ∃ p, Tendsto (fun n => T^[n] start) atTop (𝓝 p)) ∧
    (¬ Summable fun n => dist (T^[n] start) (T^[n + 1] start)) ∧
    ¬ (∀ (X : Type) [MetricSpace X] [CompactSpace X] (S : X → X) (x : X), Continuous S →
        Tendsto (fun n => dist (S^[n] x) (S^[n + 1] x)) atTop (𝓝 0) →
        ∃ p, Tendsto (fun n => S^[n] x) atTop (𝓝 p)) := by
  refine ⟨inferInstance, continuous_T, fun θ => rim_fixed _ rfl, orbit, step_le,
    steps_sum_tendsto, steps_tendsto, Set.ext fun p => ⟨limit_on_rim p, rim_subset p⟩,
    fun p hp => rim_fixed p (limit_on_rim p hp), not_convergent, fun h => ?_, fun h => ?_⟩
  · exact not_convergent (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h))
  · exact not_convergent (h Cyl T start continuous_T steps_tendsto)

end Arche.Lessons.Next.N14Orbits.FalseSmallSteps
