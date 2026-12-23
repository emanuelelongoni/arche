import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.RieszBall

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

-- Extract one coordinate at a time, retaining all earlier limits.
private theorem coordinates {ι : Type} [Fintype ι] (S : Set (ι → ℝ))
    (closed : IsClosed S) (R : ℝ) (bound : ∀ t ∈ S, ‖t‖ ≤ R) : IsCompact S := by
  classical
  apply IsSeqCompact.isCompact
  intro t ht
  have extract (s : Finset ι) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ a : ℝ, Tendsto (fun n => t (φ n) i) atTop (𝓝 a) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨φ, hm, h⟩ := ih
      have inside (n : ℕ) : t (φ n) i ∈ Icc (-R) R :=
        abs_le.mp ((norm_le_pi_norm (t (φ n)) i).trans (bound _ (ht _)))
      obtain ⟨a, _, ψ, hp, ha⟩ := isCompact_Icc.tendsto_subseq inside
      refine ⟨φ ∘ ψ, hm.comp hp, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨a, ha⟩
      obtain ⟨b, hb⟩ := h j hj
      exact ⟨b, hb.comp hp.tendsto_atTop⟩
  obtain ⟨φ, hm, h⟩ := extract Finset.univ
  choose a ha using fun i => h i (Finset.mem_univ _)
  have lim : Tendsto (t ∘ φ) atTop (𝓝 a) := tendsto_pi_nhds.mpr ha
  exact ⟨a, closed.mem_of_tendsto lim (Eventually.of_forall fun _ => ht _), φ, hm, lim⟩

private theorem balls [FiniteDimensional ℝ V] (R : ℝ) :
    IsCompact (closedBall (0 : V) R) := by
  let ι := Fin (Module.finrank ℝ V)
  let b := Module.finBasis ℝ V
  let f : (ι → ℝ) ≃ₗ[ℝ] V := b.equivFun.symm
  have estimate (t s : ι → ℝ) :
      ‖f t - f s‖ ≤ ∑ i, |t i - s i| * ‖b i‖ := by
    rw [← map_sub, show f (t-s) = ∑ i, (t-s) i • b i from b.equivFun_symm_apply _]
    simpa only [norm_smul, Pi.sub_apply, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun i => (t-s) i • b i)
  have cf : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro s ε he
    let g := fun t : ι → ℝ => ∑ i, |t i - s i| * ‖b i‖
    have cg : Continuous g := by unfold g; fun_prop
    have gs : g s = 0 := by simp [g]
    obtain ⟨δ, hd, sub⟩ := Metric.mem_nhds_iff.mp
      (cg.continuousAt (x := s) (gt_mem_nhds (gs.trans_lt he)))
    refine ⟨δ, hd, fun t ht => ?_⟩
    rw [dist_eq_norm]
    exact (estimate t s).trans_lt (sub (mem_ball.mpr ht))
  let S := {t : ι → ℝ | ‖t‖ = 1}
  have cs := coordinates S (isClosed_eq continuous_norm continuous_const) 1
    (fun _ ht => le_of_eq ht)
  have lower : ∃ m : ℝ, 0 < m ∧ ∀ t, m * ‖t‖ ≤ ‖f t‖ := by
    have normed (t : ι → ℝ) (ht : t ≠ 0) : ‖t‖⁻¹ • t ∈ S := by
      change ‖‖t‖⁻¹ • t‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
    by_cases ne : S.Nonempty
    · obtain ⟨u, hu, min⟩ := cs.exists_isMinOn ne cf.norm.continuousOn
      have nz : u ≠ 0 := by
        intro e
        change ‖u‖ = 1 at hu
        simp [e] at hu
      refine ⟨‖f u‖, norm_pos_iff.mpr (f.map_ne_zero_iff.mpr nz), fun t => ?_⟩
      by_cases ht : t = 0
      · simp [ht]
      have h : ‖f u‖ ≤ ‖f (‖t‖⁻¹ • t)‖ := min (normed t ht)
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_eq_div] at h
      exact (le_div_iff₀ (norm_pos_iff.mpr ht)).mp h
    · refine ⟨1, one_pos, fun t => ?_⟩
      have ht : t = 0 := Classical.byContradiction fun h => ne ⟨_, normed t h⟩
      simp [ht]
  obtain ⟨m, hm, low⟩ := lower
  have pre := coordinates (f ⁻¹' closedBall 0 R) (isClosed_closedBall.preimage cf)
    (R / m) (by
      intro t ht
      apply (le_div_iff₀ hm).mpr
      rw [mul_comm]
      exact (low t).trans (by simpa [mem_closedBall] using ht))
  simpa only [image_preimage_eq _ f.surjective] using pre.image cf

private theorem subspaces (W : Submodule ℝ V) [FiniteDimensional ℝ W] :
    IsClosed (W : Set V) := by
  apply IsSeqClosed.isClosed
  intro w v hw hv
  obtain ⟨R, hR⟩ := hv.cauchySeq.isBounded_range.exists_norm_le
  let u := fun n => (⟨w n, hw n⟩ : W)
  have bounded (n) : u n ∈ closedBall (0 : W) R := by
    rw [mem_closedBall, dist_zero_right]
    exact hR _ (mem_range_self n)
  obtain ⟨a, _, φ, hm, ht⟩ := (balls R).tendsto_subseq bounded
  have eq : v = a.val := tendsto_nhds_unique (hv.comp hm.tendsto_atTop)
    ((continuous_subtypeVal.tendsto a).comp ht)
  exact eq.symm ▸ a.property

private theorem spanning (hc : IsCompact (closedBall (0 : V) 1)) :
    FiniteDimensional ℝ V := by
  classical
  let B := closedBall (0 : V) 1
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun x => ball x r) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  let W := Submodule.span ℝ (s : Set V)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  have half (x : V) (hx : x ∈ B) : ∃ w ∈ W, ‖x - w‖ ≤ r := by
    obtain ⟨w, hw, h⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨w, Submodule.subset_span hw, by simpa [dist_eq_norm] using (mem_ball.mp h).le⟩
  have approx (x : V) (hx : x ∈ B) (k : ℕ) : ∃ w ∈ W, ‖x - w‖ ≤ r^k := by
    induction k with
    | zero => exact ⟨0, W.zero_mem, by simpa [B, mem_closedBall] using hx⟩
    | succ k ih =>
      obtain ⟨w, hw, h⟩ := ih
      have hp := pow_pos hr k
      let y := (r^k)⁻¹ • (x-w)
      have hy : y ∈ B := by
        rw [show B = closedBall (0 : V) 1 from rfl, mem_closedBall, dist_zero_right]
        unfold y
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
        exact (div_le_one hp).mpr h
      obtain ⟨z, hz, hz'⟩ := half y hy
      refine ⟨w + r^k • z, W.add_mem hw (W.smul_mem _ hz), ?_⟩
      have eq : x - (w + r^k • z) = r^k • (y-z) := by
        unfold y
        rw [smul_sub, smul_inv_smul₀ hp.ne', sub_add_eq_sub_sub]
      rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos hp, pow_succ]
      exact mul_le_mul_of_nonneg_left hz' hp.le
  have incl (x : V) (hx : x ∈ B) : x ∈ W := by
    apply (subspaces W).closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le
      (by norm_num [r] : r < 1)).eventually (gt_mem_nhds he)).exists
    obtain ⟨w, hw, h⟩ := approx x hx k
    exact ⟨w, hw, by rw [dist_eq_norm]; exact h.trans_lt hk⟩
  apply Module.Finite.of_surjective W.subtype
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp := norm_pos_iff.mpr hx
  have hy : ‖x‖⁻¹ • x ∈ B := by
    unfold B
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  exact ⟨⟨_, W.smul_mem ‖x‖ (incl _ hy)⟩, smul_inv_smul₀ hp.ne' x⟩

/-- top.compact.riesz-ball.proof -/
theorem parts (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (FiniteDimensional ℝ V → IsCompact (closedBall (0 : V) 1)) ∧
    (∀ W : Submodule ℝ V, FiniteDimensional ℝ W → IsClosed (W : Set V)) ∧
    (IsCompact (closedBall (0 : V) 1) → FiniteDimensional ℝ V) :=
  ⟨fun _ => balls 1, fun W _ => subspaces W, spanning⟩


end Arche.Lessons.CompactSpaces.RieszBall
