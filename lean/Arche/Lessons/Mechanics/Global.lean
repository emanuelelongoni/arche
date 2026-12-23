import Arche.Lessons.Mechanics.FlowMap
import Mathlib.Tactic

/-!
Auxiliary facts on `y' = f(y)` for the second half of the family: a function with the derivative
zero on an interval is constant, a solution starts at every point, and a solution that stays
bounded on bounded intervals exists for all times.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Arche.Lessons.Mechanics.Global

open Solutions FlowMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function on an interval of any kind with the derivative zero is constant. -/
lemma constant {g : ℝ → E} {I : Set ℝ} (hI : I.OrdConnected)
    (d : ∀ t ∈ I, HasDerivWithinAt g 0 I t) : ∀ s ∈ I, ∀ t ∈ I, g s = g t := by
  intro s hs t ht
  have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d (by simp) ht hs
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- A continuous function without zeros on an interval keeps its sign. -/
lemma keeps_sign {g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (c : ContinuousOn g I)
    (nz : ∀ t ∈ I, g t ≠ 0) {s : ℝ} (hs : s ∈ I) (pos : 0 < g s) : ∀ t ∈ I, 0 < g t := by
  intro t ht
  by_contra! neg
  obtain ⟨r, hr, e⟩ := hI.isPreconnected.intermediate_value ht hs c ⟨neg, pos.le⟩
  exact nz r hr e

variable [FiniteDimensional ℝ E] {f : E → E} {U : Set E} {x : E}

omit [FiniteDimensional ℝ E] in
/-- The solution that stands still for the time `0`. -/
lemma sol_zero (hx : x ∈ U) : Sol f U 0 fun _ => x := by
  intro s hs
  refine ⟨hx, ?_⟩
  obtain rfl : s = 0 := le_antisymm hs.2 hs.1
  rw [Icc_self]
  exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton

/-- Through each point of `U` there is a solution. -/
lemma exists_local (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : x ∈ U) :
    ∃ ε > 0, ∃ y, y 0 = x ∧ Sol f U ε y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, ρ, L, B, h⟩ := exists_tube hU hf (sol_zero hx)
  have := h.pos
  refine ⟨ρ / (|B| + 1), by positivity, h.start hU hf h.pos (h.ball 0 ⟨le_rfl, le_rfl⟩)
    (by positivity) ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg B]

/-- If all solutions from `x` on intervals inside `[0, T]` stay in one ball, there is a solution
on `[0, T]`: continue by a length that depends only on the ball. -/
lemma exists_of_bounded (hf : ContDiff ℝ 1 f) {T R : ℝ} (hT : 0 ≤ T)
    (bound : ∀ τ ∈ Icc 0 T, ∀ z, z 0 = x → Sol f univ τ z → ‖z τ‖ ≤ R) :
    ∃ y, y 0 = x ∧ Sol f univ T y := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have cK : IsCompact (closedBall (0 : E) (R + 1)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := cK.exists_bound_of_continuousOn (hf.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hx : ‖x‖ ≤ R := bound 0 ⟨le_rfl, hT⟩ _ rfl (sol_zero (mem_univ x))
  have near : ∀ p : E, ‖p‖ ≤ R → closedBall p 1 ⊆ closedBall (0 : E) (R + 1) := fun p hp =>
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have tube : Tube f univ 0 (fun _ => x) (closedBall (0 : E) (R + 1)) 1 M.toNNReal B :=
    ⟨one_pos, cK, subset_univ _, fun _ _ => near x hx,
      fun y hy => (hM y hy).trans (Real.le_coe_toNNReal M), hB⟩
  let ε := 1 / (|B| + 1)
  have hε : 0 < ε := by positivity
  have hBε : |B| * ε ≤ 1 := by
    simp only [ε]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have grow : ∀ n : ℕ, ∃ z, z 0 = x ∧ Sol f univ (min (n * ε) T) z := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, min_eq_left hT]
      exact ⟨fun _ => x, rfl, sol_zero (mem_univ x)⟩
    | succ n ih =>
      obtain ⟨z, z0, hz⟩ := ih
      have hτ0 : 0 ≤ min (n * ε) T := le_min (by positivity) hT
      obtain ⟨w, w0, hw⟩ := tube.start isOpen_univ hf.contDiffOn one_pos
        (near _ (bound _ ⟨hτ0, min_le_right _ _⟩ z z0 hz)) hε.le hBε
      obtain ⟨v, v0, hv⟩ := glue hτ0 hε.le hz hw w0
      refine ⟨v, v0.trans z0, hv.mono ?_⟩
      push_cast
      rw [add_mul, one_mul]
      rcases le_total (n * ε) T with c | c
      · rw [min_eq_left c]
        exact min_le_left _ _
      · rw [min_eq_right c]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (T / ε)
  obtain ⟨z, z0, hz⟩ := grow n
  rw [min_eq_right ((div_le_iff₀ hε).mp hn)] at hz
  exact ⟨z, z0, hz⟩

/-- If the solutions from `x` for `f` and for `-f` stay bounded on bounded intervals, there is a
solution for all times. -/
theorem exists_global (hf : ContDiff ℝ 1 f)
    (bound : ∀ T, ∃ R, ∀ τ ∈ Icc 0 T, ∀ z, z 0 = x → Sol f univ τ z ∨ Sol (-f) univ τ z →
      ‖z τ‖ ≤ R) :
    ∃ y : ℝ → E, y 0 = x ∧ ∀ t, HasDerivAt y (f (y t)) t := by
  have reach : ∀ T, Reaches f univ T x := by
    intro T
    rcases le_total 0 T with hT | hT
    · obtain ⟨R, hR⟩ := bound T
      exact (reaches_iff hT).mpr
        (exists_of_bounded hf hT fun τ hτ z z0 hz => hR τ hτ z z0 (Or.inl hz))
    · obtain ⟨R, hR⟩ := bound (-T)
      obtain ⟨y, y0, hy⟩ := exists_of_bounded (f := -f) hf.neg (neg_nonneg.mpr hT)
        fun τ hτ z z0 hz => hR τ hτ z z0 (Or.inr hz)
      rw [Sol, ← uIcc_of_le (neg_nonneg.mpr hT)] at hy
      have r := reverse hy
      rw [neg_neg, neg_neg] at r
      exact ⟨fun s => y (-s), by simpa using y0, r⟩
  have hf' : ContDiffOn ℝ 1 f univ := hf.contDiffOn
  -- the values of the flow form one solution
  have piece : ∀ T, ∀ s ∈ uIcc 0 T, HasDerivWithinAt (fun s => flow f univ s x)
      (f (flow f univ s x)) (uIcc 0 T) s := fun T s hs =>
    ((flow_solves isOpen_univ hf' (reach T)).2 s hs).2.2
  refine ⟨fun s => flow f univ s x, (flow_solves isOpen_univ hf' (reach 0)).1, fun t => ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := piece (t - 1) t (by rw [uIcc_of_ge (by linarith)]; constructor <;> linarith)
    refine h.hasDerivAt ?_
    rw [uIcc_of_ge (by linarith)]
    exact Icc_mem_nhds (by linarith) ht
  · have h1 := piece 1 0 left_mem_uIcc
    have h2 := piece (-1) 0 left_mem_uIcc
    refine (h1.union h2).hasDerivAt ?_
    rw [uIcc_of_le zero_le_one, uIcc_of_ge (by norm_num), union_comm,
      Icc_union_Icc_eq_Icc (by norm_num) zero_le_one]
    exact Icc_mem_nhds (by norm_num) one_pos
  · have h := piece (t + 1) t (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)
    refine h.hasDerivAt ?_
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds ht (by linarith)

/-- Two solutions for all times with the same start are equal. -/
lemma unique_global (hf : ContDiff ℝ 1 f) {y z : ℝ → E} (hy : ∀ t, HasDerivAt y (f (y t)) t)
    (hz : ∀ t, HasDerivAt z (f (z t)) t) (e : z 0 = y 0) : z = y := by
  funext t
  exact unique_path isOpen_univ hf.contDiffOn
    (fun s _ => ⟨mem_univ _, (hy s).hasDerivWithinAt⟩)
    (fun s _ => ⟨mem_univ _, (hz s).hasDerivWithinAt⟩) e

end Arche.Lessons.Mechanics.Global
