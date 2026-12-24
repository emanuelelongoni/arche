import Mathlib

open Complex Metric Set Filter InnerProductSpace
open scoped Topology
namespace Arche.Lessons.Pde.FalseDirichlet

-- A local harmonic maximum propagates by taking the exponential of a local analytic lift.
lemma flat {f : ℂ → ℝ} {a : ℂ} (h : HarmonicAt f a) (m : IsLocalMax f a) :
    ∀ᶠ z in 𝓝 a, f z = f a := by
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.mp h.eventually
  have hh : HarmonicOnNhd f (ball a r) := fun z hz => H hz
  obtain ⟨F, d, e⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have ea : (F a).re = f a := e (mem_ball_self hr)
  have D : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun w => Complex.exp (F w)) z := by
    filter_upwards [ball_mem_nhds a hr] with z hz using (d z hz).differentiableAt.cexp
  have M : IsLocalMax (norm ∘ fun w => Complex.exp (F w)) a := by
    filter_upwards [ball_mem_nhds a hr, m] with z hz hm
    simpa [Function.comp_apply, Complex.norm_exp, ea, show (F z).re = f z from e hz] using
      (Real.exp_le_exp.mpr hm)
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax D M, ball_mem_nhds a hr] with z he hz
  simpa [Complex.norm_exp, ea, show (F z).re = f z from e hz] using he

lemma maximum {K : Set ℂ} (hk : IsCompact K) {f : ℂ → ℝ} (hc : ContinuousOn f K)
    {b : ℝ} (hi : ∀ z ∈ K, b < f z → K ∈ 𝓝 z ∧ HarmonicAt f z)
    (x : ℂ) (hx : x ∈ K) : f x ≤ b := by
  by_contra! h
  obtain ⟨p, hp, mp⟩ := hk.exists_isMaxOn ⟨x,hx⟩ hc
  have S := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici hk (f p)
  obtain ⟨a, ha, ma⟩ := S.exists_isMaxOn ⟨p,hp,show f p ≤ f p from le_rfl⟩ Complex.continuous_re.continuousOn
  have E : f a = f p := le_antisymm (mp ha.1) ha.2
  obtain ⟨N,H⟩ := hi a ha.1 (by rw [E]; exact h.trans_le (mp hx))
  have L : IsLocalMax f a := by
    filter_upwards [N] with y hy using (mp hy).trans_eq E.symm
  have R : IsLocalMax Complex.re a := by
    filter_upwards [N, flat H L] with y hy ey using ma (show y ∈ _ from ⟨hy,(ey.trans E).ge⟩)
  obtain ⟨r,hr,W⟩ := Metric.eventually_nhds_iff.mp R
  have q := @W (a + ↑(r/2)) (by simp [dist_eq_norm, abs_of_pos hr, half_lt_self hr])
  change (a + ↑(r/2)).re ≤ a.re at q
  simp at q
  linarith

noncomputable def disc := closedBall (0 : ℂ) 1

lemma mem_disc {x : ℂ} : x ∈ disc ↔ ‖x‖ ≤ 1 := by simp [disc]

/-- ana.pde.false-dirichlet.witness. No continuous extension has the prescribed
values and is harmonic throughout the punctured open disc. -/
theorem impossible (u : ℂ → ℝ) (hc : ContinuousOn u disc)
    (hu : ∀ z, z ≠ 0 → ‖z‖ < 1 → HarmonicAt u z)
    (h0 : u 0 = 1) (h1 : ∀ z, ‖z‖ = 1 → u z = 0) : False := by
  have K : IsCompact disc := isCompact_closedBall _ _
  have O : (0 : ℂ) ∈ disc := mem_disc.mpr (by simp)
  obtain ⟨p,_,mp⟩ := K.exists_isMaxOn ⟨0,O⟩ hc
  have compare (x : ℂ) (hx : x ≠ 0) (X : x ∈ disc) (ε : ℝ) (he : 0 < ε) :
      u x ≤ ε * -Real.log ‖x‖ := by
    let δ := min ‖x‖ (Real.exp (-(u p / ε)))
    have hd : 0 < δ := lt_min (norm_pos_iff.mpr hx) (Real.exp_pos _)
    let A := disc ∩ {z : ℂ | δ ≤ ‖z‖}
    have ka : IsCompact A := K.inter_right (isClosed_le continuous_const continuous_norm)
    have nz (z : ℂ) (hz : z ∈ A) := hd.trans_le hz.2
    let v := fun z : ℂ => u z - ε * -Real.log ‖z‖
    have cv : ContinuousOn v A := (hc.mono inter_subset_left).sub
      (continuousOn_const.mul ((continuous_norm.continuousOn.log
        fun z hz => (nz z hz).ne').neg))
    apply sub_nonpos.mp
    refine maximum ka cv ?_ x ⟨X,show δ ≤ ‖x‖ from min_le_left _ _⟩
    intro z hz hv
    change 0 < u z - ε * -Real.log ‖z‖ at hv
    have out := mem_disc.mp hz.1
    have lt : ‖z‖ < 1 := out.lt_of_ne fun e => by simp [h1 z e,e] at hv
    have gt : δ < ‖z‖ := by
      refine lt_of_le_of_ne hz.2 fun e => ?_
      have L := Real.log_le_log (nz z hz) (e ▸ (min_le_right ‖x‖ (Real.exp (-(u p / ε))) :
        δ ≤ Real.exp (-(u p / ε))) : ‖z‖ ≤ Real.exp (-(u p / ε)))
      rw [Real.log_exp] at L
      have B := (div_le_iff₀ he).mp (show u p / ε ≤ -Real.log ‖z‖ by linarith)
      rw [mul_comm] at B
      exact (not_lt_of_ge ((mp hz.1).trans B)) (sub_pos.mp hv)
    constructor
    · filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds gt lt)]
        with y hy using ⟨mem_disc.mpr hy.2.le,hy.1.le⟩
    · have ne := norm_pos_iff.mp (nz z hz)
      have logH : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
        (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) z).harmonicAt_log_norm ne
      exact (hu z ne lt).sub (logH.neg.const_smul (c := ε))
  have bound (x : ℂ) (hx : x ≠ 0) (X : x ∈ disc) : u x ≤ 0 := by
    have t : Tendsto (fun ε : ℝ => ε * -Real.log ‖x‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const (-Real.log ‖x‖)
    exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun ε he => compare x hx X ε he)
  have N : disc ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds _ one_pos
  have F : Tendsto u (𝓝[≠] 0) (𝓝 (u 0)) :=
    ((hc 0 O).continuousAt N).continuousWithinAt
  have Z : u 0 ≤ 0 := le_of_tendsto F (by
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds N]
      with x hx X using bound x hx X)
  linarith

end Arche.Lessons.Pde.FalseDirichlet
