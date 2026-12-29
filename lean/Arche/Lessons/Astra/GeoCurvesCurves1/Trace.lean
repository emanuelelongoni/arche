import Arche.Lessons.Astra.GeoCurvesCurves1.Shared

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Trace
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves

variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

/-- Cover a smooth piece by m discs using the uniform bound on its speed. -/
lemma smoothNull (ab : a ≤ b) (d : ContDiffOn ℝ 1 γ (Icc a b)) :
    volume (trace γ a b) = 0 := by
  obtain ⟨K, hK⟩ := d.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  have fin := (isCompact_Icc.image_of_continuousOn d.continuousOn).measure_lt_top
    (μ := volume)
  apply (measureReal_eq_zero_iff fin.ne).mp
  refine le_antisymm ?_ measureReal_nonneg
  have lim : Tendsto (fun m : ℕ => π * (K * (b-a))^2 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have pm : 0 < (m : ℝ) := by exact_mod_cast hm
  let r := (b-a) / m
  have pr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ab) pm.le
  let t (i : ℕ) := a + i * r
  have mono : Monotone t := fun i j h => by
    dsimp [t]; gcongr
  have t0 : t 0 = a := by simp [t]
  have tm : t m = b := by unfold t r; field_simp; ring
  have bound (i : ℕ) (hi : i ≤ m) :
      volume.real (trace γ a (t i)) ≤ i * ((K * r)^2 * π) := by
    induction i with
    | zero => simp [t0, trace, Measure.real]
    | succ i ih =>
      have ai := t0 ▸ mono (Nat.zero_le i)
      have endi := (mono hi).trans tm.le
      have sub : trace γ (t i) (t (i+1)) ⊆ closedBall (γ (t i)) (K * r) := by
        rintro _ ⟨s, hs, rfl⟩
        apply mem_closedBall.mpr
        refine (hK.dist_le_mul _ ⟨ai.trans hs.1, hs.2.trans endi⟩ _
          ⟨ai, hs.1.trans (hs.2.trans endi)⟩).trans ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have h : s ≤ t i + r := by
          simpa only [t, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] using hs.2
        gcongr
        linarith
      have area := measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne
      rw [Measure.real, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at area
      rw [trace, ← Icc_union_Icc_eq_Icc ai (mono i.le_succ), image_union, Nat.cast_succ, add_mul,
        one_mul]
      exact (measureReal_union_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hi)) area)
  have q := bound m le_rfl
  rw [tm] at q
  refine q.trans ?_
  unfold r
  apply le_of_eq
  field_simp

theorem null (p : Closed γ a b) : volume (trace γ a b) = 0 := by
  obtain ⟨m, t, mono, rfl, rfl, d⟩ := p.pieces
  suffices ∀ i ≤ m, volume (trace γ (t 0) (t i)) = 0 from this m le_rfl
  intro i hi
  induction i with
  | zero => simp [trace]
  | succ i ih =>
    rw [trace, ← Icc_union_Icc_eq_Icc (mono i.zero_le) (mono i.le_succ), image_union]
    exact measure_union_null (ih (Nat.le_of_succ_le hi)) (smoothNull (mono i.le_succ) (d i hi))
theorem farLimit (p : Closed γ a b) : Tendsto (wind γ a b) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn p.cont).isBounded.exists_norm_le
  obtain ⟨le, i, _⟩ := regular p
  let L := ∫ t in a..b, ‖deriv γ t‖
  have far : Tendsto (fun z : ℂ => ‖z‖ - C) (cobounded ℂ) atTop :=
    tendsto_atTop_add_const_right _ (-C) tendsto_norm_cobounded_atTop
  have lim : Tendsto (fun z : ℂ => (‖z‖ - C)⁻¹ * L) (cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp far).mul_const L
  rw [← mul_zero (2 * π * I)⁻¹]
  refine tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [far.eventually (eventually_gt_atTop 0)] with z hz
  dsimp only [L, along]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le le (.of_forall fun t ht => ?_)
    (i.norm.const_mul _)
  have bd := (sub_le_sub_left (hC (γ t) ⟨t, Ioc_subset_Icc_self ht, rfl⟩) ‖z‖).trans
    (norm_sub_norm_le z (γ t))
  rw [norm_mul, norm_inv, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hz bd)
    (norm_nonneg _)

theorem exterior (p : Closed γ a b) {S : Set ℂ} (h : IsPreconnected S)
    (dis : Disjoint S (trace γ a b)) (unb : ¬ Bornology.IsBounded S) {w : ℂ} (hw : w ∈ S) :
    wind γ a b w = 0 := by
  by_contra hn
  have near := Metric.tendsto_nhds.mp (farLimit p) _ (norm_pos_iff.mpr hn)
  apply unb
  rw [isBounded_def]
  refine mem_of_superset near ?_
  intro z hz hS
  have lt : dist (wind γ a b z) 0 < ‖wind γ a b w‖ := hz
  rw [fixed p h dis hS hw, dist_zero_right] at lt
  exact lt_irrefl _ lt

theorem far (p : Closed γ a b) :
    ∃ R : ℝ, 0 < R ∧ (∀ t ∈ Icc a b, ‖γ t‖ < R) ∧ ∀ z, R ≤ ‖z‖ → wind γ a b z = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn p.cont).isBounded.exists_norm_le
  let B := max C 0
  have pos : 0 ≤ B := le_max_right _ _
  have sub (t) (ht : t ∈ Icc a b) : ‖γ t‖ ≤ B := (hC _ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  refine ⟨B+1, by linarith, fun t ht => by linarith [sub t ht], fun z hz => ?_⟩
  apply exterior p (outside_preconnected B pos) _ _ (show B < ‖z‖ by linarith)
  · rw [disjoint_left]
    rintro _ ht ⟨t, h, rfl⟩
    exact (sub t h).not_gt ht
  · intro hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    let x := max B M + 1
    have h1 : B < x := by unfold x; linarith [le_max_left B M]
    have h2 : M < x := by unfold x; linarith [le_max_right B M]
    have eq : ‖(x : ℂ)‖ = x := by simp [abs_of_pos (pos.trans_lt h1)]
    exact (hM x (show B < ‖(x : ℂ)‖ by rwa [eq])).not_gt (by rwa [eq])

end
end Arche.Lessons.Astra.GeoCurvesCurves1.Trace

