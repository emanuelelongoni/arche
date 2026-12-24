import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-!
Euler's polygons with finitely many steps of the length `h / n`, their two formulas, and the
convergence of the Riemann sums for the same steps.
-/

open Filter Topology Set MeasureTheory Metric
namespace Arche.Lessons.Nonstandard.Polygons
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a h r M : ℝ} {p : E}
  {F : ℝ × E → E}

/-- `tₖ = a + k h/n`. -/
def node (a h : ℝ) (n k : ℕ) : ℝ := a + k * (h / n)

/-- `uⁿ(tₖ)`, with `u(t₀) = p` and `u(tₖ₊₁) = u(tₖ) + (h/n) F(tₖ, u(tₖ))`. -/
def euler (F : ℝ × E → E) (a h : ℝ) (p : E) (n : ℕ) : ℕ → E
  | 0 => p
  | k + 1 => euler F a h p n k + (h / n) • F (node a h n k, euler F a h p n k)

lemma node_mem (hh : 0 ≤ h) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : node a h n k ∈ Icc a (a + h) := by
  have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : (k : ℝ) * (h / n) ≤ h := by
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right hh ((div_le_one h1).mpr (Nat.cast_le.mpr hk))
  exact ⟨le_add_of_nonneg_right (by positivity), by unfold node; linarith⟩

lemma node_sub (n j k : ℕ) : node a h n k - node a h n j = ((k : ℝ) - j) * (h / n) := by
  unfold node; ring

lemma node_mono (hh : 0 ≤ h) (n : ℕ) : Monotone (node a h n) := fun j k hjk => by
  have : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
  unfold node; gcongr

lemma node_succ (n k : ℕ) : node a h n (k + 1) = node a h n k + h / n := by
  unfold node; push_cast; ring

/-- The hypotheses of the theorem on `[a, a + h]`, where `h` is at most `r / M`. -/
structure Speed (F : ℝ × E → E) (a h : ℝ) (p : E) (r M : ℝ) : Prop where
  posh : 0 < h
  posM : 0 < M
  size : h * M ≤ r
  cont : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)
  bound : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M

/-- `|uⁿ(tₖ) - p| ≤ k δ M ≤ r`, so all these points are in `B`. -/
lemma euler_mem (S : Speed F a h p r M) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    euler F a h p n k ∈ closedBall p r := by
  have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 < h / n := div_pos S.posh h1
  have small : ∀ k ≤ n, k * (h / n) * M ≤ r := fun k hk => by
    have := (node_mem (a := a) S.posh.le hn hk).2
    unfold node at this
    exact (mul_le_mul_of_nonneg_right (by linarith) S.posM.le).trans S.size
  suffices ∀ k ≤ n, ‖euler F a h p n k - p‖ ≤ k * (h / n) * M from
    mem_closedBall_iff_norm.mpr ((this k hk).trans (small k hk))
  intro k
  induction k with
  | zero => intro _; simp [euler]
  | succ k ih =>
    intro hk
    have hk' := Nat.le_of_succ_le hk
    have hB := S.bound _ (node_mem S.posh.le hn hk') _
      (mem_closedBall_iff_norm.mpr ((ih hk').trans (small k hk')))
    rw [euler, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add (ih hk') (norm_smul_le _ _)).trans ?_)
    rw [Real.norm_of_nonneg h0.le]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hB h0.le]

/-- The second formula: `uⁿ(tₖ) - uⁿ(tⱼ) = ∑ δ F(tᵢ, uⁿ(tᵢ))`. -/
lemma euler_sum (F : ℝ × E → E) (a h : ℝ) (p : E) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    euler F a h p n k - euler F a h p n j =
      ∑ i ∈ Finset.Ico j k, (h / n) • F (node a h n i, euler F a h p n i) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [Finset.sum_Ico_succ_top hjk, ← ih, euler]; abel

/-- The first formula: `|uⁿ(tₖ) - uⁿ(tⱼ)| ≤ M |tₖ - tⱼ|`. -/
lemma euler_lip (S : Speed F a h p r M) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    ‖euler F a h p n k - euler F a h p n j‖ ≤ M * |node a h n k - node a h n j| := by
  have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 < h / n := div_pos S.posh h1
  rw [euler_sum F a h p n hjk, abs_of_nonneg (sub_nonneg.mpr (node_mono S.posh.le n hjk)), node_sub]
  refine (norm_sum_le_of_le _ (f := fun i => (h / n) • F (node a h n i, euler F a h p n i))
    (n := fun _ => h / n * M) fun i hi => ?_).trans ?_
  · have hin : i ≤ n := (Finset.mem_Ico.mp hi).2.le.trans hk
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg h0.le]
    exact mul_le_mul_of_nonneg_left
      (S.bound _ (node_mem S.posh.le hn hin) _ (euler_mem S hn hin)) h0.le
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjk]
    exact le_of_eq (by ring)

/-! ### Riemann sums -/

/-- The Riemann sum of `G` between `tⱼ` and `tₖ`. -/
def riemann (G : ℝ → E) (a h : ℝ) (n j k : ℕ) : E :=
  ∑ i ∈ Finset.Ico j k, (h / n) • G (node a h n i)

/-- The largest `k` with `tₖ ≤ t`. -/
def index (a h : ℝ) (n : ℕ) (t : ℝ) : ℕ := ⌊(t - a) / (h / n)⌋₊

variable {s t : ℝ}

lemma index_spec (hh : 0 < h) {n : ℕ} (hn : 0 < n) (ht : t ∈ Icc a (a + h)) :
    index a h n t ≤ n ∧ node a h n (index a h n t) ≤ t ∧ t ≤ node a h n (index a h n t) + h / n := by
  have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 < h / n := div_pos hh h1
  have hq : 0 ≤ (t - a) / (h / n) := div_nonneg (sub_nonneg.mpr ht.1) h0.le
  have l := (le_div_iff₀ h0).mp (Nat.floor_le hq)
  have u := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one ((t - a) / (h / n)))
  refine ⟨Nat.floor_le_of_le ?_, ?_, ?_⟩
  · rw [div_le_iff₀ h0, mul_div_cancel₀ _ h1.ne']; linarith [ht.2]
  · unfold node index; linarith
  · unfold node index; linarith

lemma index_mono (hh : 0 < h) (n : ℕ) (hst : s ≤ t) : index a h n s ≤ index a h n t :=
  Nat.floor_mono (by gcongr)

lemma step_tendsto (h : ℝ) : Tendsto (fun n : ℕ => h / n) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat h

/-- `t_k → t` for the largest `k` with `tₖ ≤ t`. -/
lemma node_index_tendsto (hh : 0 < h) (ht : t ∈ Icc a (a + h)) :
    Tendsto (fun n => node a h n (index a h n t)) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n : ℕ => t - h / n) atTop (𝓝 t) := by
    simpa only [sub_zero] using (step_tendsto h).const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  · linarith [(index_spec hh hn ht).2.2]
  · exact (index_spec hh hn ht).2.1

variable [CompleteSpace E] {G : ℝ → E}

/-- A Riemann sum is near to the integral between its end points if the step is small. -/
lemma riemann_near (hh : 0 < h) (cG : ContinuousOn G (Icc a (a + h))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j k, j ≤ k → k ≤ n →
      ‖riemann G a h n j k - ∫ x in node a h n j..node a h n k, G x‖ ≤ ε * h := by
  obtain ⟨δ, hδ, hG⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cG) ε he
  filter_upwards [eventually_gt_atTop 0, (step_tendsto h).eventually_lt_const hδ] with n hn small
  intro j k hjk hk
  have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 < h / n := div_pos hh h1
  have sub : ∀ i, i + 1 ≤ n → Icc (node a h n i) (node a h n (i + 1)) ⊆ Icc a (a + h) :=
    fun i hi => Icc_subset_Icc (node_mem hh.le hn (Nat.le_of_succ_le hi)).1 (node_mem hh.le hn hi).2
  have int : ∀ i, i + 1 ≤ n →
      IntervalIntegrable G volume (node a h n i) (node a h n (i + 1)) := fun i hi =>
    (cG.mono (sub i hi)).intervalIntegrable_of_Icc (node_mono hh.le n (Nat.le_succ i))
  rw [riemann, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hjk
    fun i hi => int i ((Nat.succ_le_of_lt hi.2).trans hk), ← Finset.sum_sub_distrib]
  -- each of the summands is at most `ε h/n`
  refine (norm_sum_le_of_le _ (n := fun _ => ε * (h / n)) fun i hi => ?_).trans ?_
  · have hin : i + 1 ≤ n := (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2).trans hk
    have len : node a h n (i + 1) - node a h n i = h / n := by rw [node_succ]; ring
    have le := node_mono (a := a) hh.le n (Nat.le_succ i)
    have e : (h / n) • G (node a h n i) = ∫ _ in node a h n i..node a h n (i + 1), G (node a h n i) := by
      rw [intervalIntegral.integral_const, len]
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const (int i hin)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun x hx => ?_).trans ?_
    · rw [uIoc_of_le le] at hx
      rw [← dist_eq_norm]
      refine (hG _ (sub i hin (left_mem_Icc.mpr le)) _ (sub i hin (Ioc_subset_Icc_self hx)) ?_).le
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      linarith [hx.2]
    · rw [len, abs_of_pos h0]
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h2 : ((k - j : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr ((Nat.sub_le k j).trans hk)
    calc ((k - j : ℕ) : ℝ) * (ε * (h / n)) ≤ n * (ε * (h / n)) := by gcongr
      _ = ε * h := by field_simp

/-- The Riemann sums of a continuous function between `s` and `t` tend to the integral. -/
theorem riemann_tendsto (hh : 0 < h) (cG : ContinuousOn G (Icc a (a + h)))
    (hs : s ∈ Icc a (a + h)) (ht : t ∈ Icc a (a + h)) (hst : s ≤ t) :
    Tendsto (fun n => riemann G a h n (index a h n s) (index a h n t)) atTop
      (𝓝 (∫ x in s..t, G x)) := by
  have le : a ≤ a + h := le_add_of_nonneg_right hh.le
  have int : ∀ x ∈ Icc a (a + h), IntervalIntegrable G volume a x := fun x hx =>
    (cG.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  -- the integrals between the nodes tend to the integral
  have prim : ContinuousOn (fun x => ∫ y in a..x, G y) (Icc a (a + h)) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := G) (a := a) (b := a + h)
      (by rw [uIcc_of_le le]; exact cG.integrableOn_Icc)
    rwa [uIcc_of_le le] at this
  have lim : ∀ x ∈ Icc a (a + h), Tendsto (fun n => ∫ y in a..node a h n (index a h n x), G y) atTop
      (𝓝 (∫ y in a..x, G y)) := fun x hx =>
    (prim x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨node_index_tendsto hh hx, by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact node_mem hh.le hn (index_spec hh hn hx).1⟩)
  have h1 := (lim t ht).sub (lim s hs)
  rw [intervalIntegral.integral_interval_sub_left (int t ht) (int s hs)] at h1
  -- the differences tend to `0`
  refine (tendsto_iff_of_dist (Metric.tendsto_atTop'.mpr fun ε he => ?_)).mpr h1
  have h2 := riemann_near hh cG (ε := ε / (2 * h)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h2.and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h3, hn⟩ := hN n hn.le
  have m1 := index_spec hh hn hs
  have m2 := index_spec hh hn ht
  have := h3 _ _ (index_mono hh n hst) m2.1
  rw [intervalIntegral.integral_interval_sub_left (int _ (node_mem hh.le hn m2.1))
    (int _ (node_mem hh.le hn m1.1)), dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
  refine this.trans_lt ?_
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hh.ne']; linarith

end
end Arche.Lessons.Nonstandard.Polygons
