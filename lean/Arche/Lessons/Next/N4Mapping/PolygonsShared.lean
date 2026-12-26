import Arche.Lessons.Next.N4Mapping.Attempts
import Mathlib.Analysis.ODE.ExistUnique

/-!
Helpers for `Polygons.lean`: the times `t_i = a + i h / k` that divide `[a, a + h]`, the last of these
times that is not later than a given time, the greatest difference of the values of a law at two near
points, and the uniqueness of solutions under a bound for the differences.
-/

open Set Filter Topology Metric

namespace Arche.Lessons.Next.N4Mapping.PolygonsShared

open Arche.Lessons.Contractions.Picard (motion)

variable {E : Type*} [NormedAddCommGroup E] {a h r M : ℝ} {p : E} {F : ℝ × E → E} {k : ℕ}

/-! ### The times -/

/-- The time `t_i = a + i h / k`. -/
noncomputable def time (a h : ℝ) (k i : ℕ) : ℝ := a + i * (h / k)

/-- The number `i < k` of the last of the times `t_0, …, t_{k-1}` that is not later than `s`. -/
noncomputable def last (a h : ℝ) (k : ℕ) (s : ℝ) : ℕ := min ⌊(s - a) / (h / k)⌋₊ (k - 1)

theorem time_zero : time a h k 0 = a := by simp [time]

theorem time_succ (i : ℕ) : time a h k (i + 1) = time a h k i + h / k := by
  simp only [time]; push_cast; ring

theorem time_end (hk : 0 < k) : time a h k k = a + h := by
  have : (k : ℝ) ≠ 0 := by positivity
  simp only [time]; field_simp

theorem time_mono (hh : 0 < h) {i j : ℕ} (hij : i ≤ j) : time a h k i ≤ time a h k j := by
  unfold time; gcongr

theorem time_mem (hh : 0 < h) (hk : 0 < k) {i : ℕ} (hi : i ≤ k) :
    time a h k i ∈ Icc a (a + h) := by
  have h1 := time_mono (a := a) (k := k) hh (Nat.zero_le i)
  have h2 := time_mono (a := a) (k := k) hh hi
  rw [time_zero] at h1
  rw [time_end hk] at h2
  exact ⟨h1, h2⟩

theorem last_lt (hk : 0 < k) (s : ℝ) : last a h k s < k := by unfold last; omega

theorem last_eq (hh : 0 < h) {i : ℕ} (hi : i < k) {s : ℝ}
    (hs : s ∈ Ico (time a h k i) (time a h k (i + 1))) : last a h k s = i := by
  have hd : 0 < h / k := div_pos hh (by exact_mod_cast (by omega : 0 < k))
  have h1 : (i : ℝ) ≤ (s - a) / (h / k) := by
    rw [le_div_iff₀ hd]; have := hs.1; unfold time at this; linarith
  have h2 : (s - a) / (h / k) < i + 1 := by
    rw [div_lt_iff₀ hd]; have := hs.2; unfold time at this; push_cast at this; linarith
  have : ⌊(s - a) / (h / k)⌋₊ = i := (Nat.floor_eq_iff (by linarith [(i.cast_nonneg : (0:ℝ) ≤ i)])).2 ⟨h1, h2⟩
  unfold last; omega

/-- Each time lies in the part with the number `last`. -/
theorem last_mem (hh : 0 < h) (hk : 0 < k) {s : ℝ} (hs : s ∈ Icc a (a + h)) :
    s ∈ Icc (time a h k (last a h k s)) (time a h k (last a h k s + 1)) := by
  have hd : 0 < h / k := div_pos hh (by exact_mod_cast hk)
  have h0 : 0 ≤ (s - a) / (h / k) := div_nonneg (by linarith [hs.1]) hd.le
  constructor
  · have h1 : ((last a h k s : ℕ) : ℝ) ≤ (s - a) / (h / k) :=
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
    rw [le_div_iff₀ hd] at h1
    unfold time; linarith
  · rcases le_total ⌊(s - a) / (h / k)⌋₊ (k - 1) with hl | hl
    · have h1 := Nat.lt_floor_add_one ((s - a) / (h / k))
      rw [div_lt_iff₀ hd] at h1
      rw [last, min_eq_left hl]
      unfold time; push_cast; linarith
    · rw [last, min_eq_right hl, Nat.sub_add_cancel hk, time_end hk]
      exact hs.2

/-! ### The differences of a law at near points -/

/-- The greatest difference (as a least upper bound) of the values of `F` at two points of
`[a, a + h] × B` with a distance in time of at most `δ` and in place of at most `ρ`. -/
noncomputable def eta (a h : ℝ) (p : E) (r : ℝ) (F : ℝ × E → E) (δ ρ : ℝ) : ℝ :=
  sSup {d | ∃ z ∈ Icc a (a + h) ×ˢ closedBall p r, ∃ w ∈ Icc a (a + h) ×ˢ closedBall p r,
    |z.1 - w.1| ≤ δ ∧ ‖z.2 - w.2‖ ≤ ρ ∧ d = ‖F z - F w‖}

theorem le_eta (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) {δ ρ : ℝ}
    {z w : ℝ × E} (hz : z ∈ Icc a (a + h) ×ˢ closedBall p r) (hw : w ∈ Icc a (a + h) ×ˢ closedBall p r)
    (h1 : |z.1 - w.1| ≤ δ) (h2 : ‖z.2 - w.2‖ ≤ ρ) : ‖F z - F w‖ ≤ eta a h p r F δ ρ := by
  refine le_csSup ⟨M + M, ?_⟩ ⟨z, hz, w, hw, h1, h2, rfl⟩
  rintro _ ⟨z, hz, w, hw, -, -, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (bd _ hz.1 _ hz.2) (bd _ hw.1 _ hw.2))

/-- Step 1: the greatest differences tend to `0`, because `F` is uniformly continuous. -/
theorem eta_tendsto [ProperSpace E] (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) {δ ρ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => eta a h p r F (δ k) (ρ k)) atTop (𝓝 0) := by
  have uc := (isCompact_Icc.prod (isCompact_closedBall p r)).uniformContinuousOn_of_continuous cf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, near⟩ := Metric.uniformContinuousOn_iff.1 uc (ε / 2) (half_pos hε)
  filter_upwards [hδ.eventually_lt_const hc, hρ.eventually_lt_const hc] with k h1 h2
  have h0 : 0 ≤ eta a h p r F (δ k) (ρ k) :=
    Real.sSup_nonneg (by rintro _ ⟨z, -, w, -, -, -, rfl⟩; exact norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine lt_of_le_of_lt (Real.sSup_le ?_ (half_pos hε).le) (half_lt_self hε)
  rintro _ ⟨z, hz, w, hw, h3, h4, rfl⟩
  rw [← dist_eq_norm]
  refine (near z hz w hw ?_).le
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
  exact ⟨h3.trans_lt h1, h4.trans_lt h2⟩

/-- A bound for the law on `[a, a + h] × B` is not negative. -/
theorem speed_nonneg (hh : 0 < h) (hr : 0 ≤ r)
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) : 0 ≤ M :=
  (norm_nonneg _).trans (bd a (left_mem_Icc.2 (by linarith)) p (mem_closedBall_self hr))

/-! ### Uniqueness, cited in the prose -/

/-- The theorem of Picard and Lindelöf, uniqueness on the whole interval, from Mathlib. -/
theorem unique [NormedSpace ℝ E] {L : ℝ} (hL : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r,
      ‖F (t, z) - F (t, w)‖ ≤ L * ‖z - w‖) {x y : ℝ → E}
    (hx : motion a (a + h) p r F x) (hy : motion a (a + h) p r F y) : EqOn y x (Icc a (a + h)) := by
  have cont {x : ℝ → E} (hx : motion a (a + h) p r F x) : ContinuousOn x (Icc a (a + h)) :=
    fun t ht => (hx.2.2 t ht).continuousWithinAt
  have right {x : ℝ → E} (hx : motion a (a + h) p r F x) (t : ℝ) (ht : t ∈ Ico a (a + h)) :
      HasDerivWithinAt x (F (t, x t)) (Ici t) t :=
    ((hx.2.2 t (Ico_subset_Icc_self ht)).mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE ht.2)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t z => F (t, z)) (s := fun _ => closedBall p r)
    (K := L.toNNReal) (fun t ht => ?_) (cont hy) (right hy) (fun t ht => hy.1 (Ico_subset_Icc_self ht))
    (cont hx) (right hx) (fun t ht => hx.1 (Ico_subset_Icc_self ht)) (hy.2.1.trans hx.2.1.symm)
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (hL t (Ico_subset_Icc_self ht) z hz w hw).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))

end Arche.Lessons.Next.N4Mapping.PolygonsShared
