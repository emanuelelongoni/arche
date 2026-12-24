import Mathlib

open Complex Metric Set Filter InnerProductSpace
open scoped Topology
namespace Arche.Lessons.Pde.Square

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

-- Pull back a local analytic lift along a rotation.
lemma rotate {u : ℂ → ℝ} {R : ℂ → ℂ} {z : ℂ}
    (d : AnalyticAt ℂ R z) (h : HarmonicAt u (R z)) :
    HarmonicAt (u ∘ R) z := by
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.mp h.eventually
  have hh : HarmonicOnNhd u (ball (R z) r) := fun w hw => H hw
  obtain ⟨F, a, e⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have eq : (fun w => (F (R w)).re) =ᶠ[𝓝 z] u ∘ R := by
    filter_upwards [d.continuousAt.eventually (ball_mem_nhds (R z) hr)] with w hw using e hw
  exact (harmonicAt_congr_nhds eq).mp (((a _ (mem_ball_self hr)).comp d).harmonicAt_re)

noncomputable def turn (c z : ℂ) := c + I * (z - c)

/-- x.ana.pde.square.solution. We use only compactness, containment of the
centre and invariance under a quarter turn, so arbitrary orientations work. -/
theorem centre (Q : Set ℂ) (c : ℂ) (k : IsCompact Q) (hc : c ∈ Q)
    (rot : MapsTo (turn c) Q Q) (u : ℂ → ℝ) (C : ContinuousOn u Q)
    (H : HarmonicOnNhd u (interior Q))
    (B : ∀ z ∈ frontier Q,
      u z + u (turn c z) + u (turn c (turn c z)) +
        u (turn c (turn c (turn c z))) = 100) : u c = 25 := by
  let R := turn c
  have D (z : ℂ) : AnalyticAt ℂ R z := by unfold R turn; fun_prop
  have A : Continuous R := continuous_iff_continuousAt.mpr fun z => (D z).continuousAt
  have ri : MapsTo R (interior Q) (interior Q) := by
    have op : IsOpenMap R := by
      have t : IsOpenMap (fun z : ℂ => z - c) := isOpenMap_sub_right c
      exact (isOpenMap_add_left c).comp (((Homeomorph.mulLeft₀ I I_ne_zero).isOpenMap).comp t)
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (op.image_mem_nhds (mem_interior_iff_mem_nhds.mp hz))
        rot.image_subset)
  let v := u + u ∘ R + (u ∘ R) ∘ R + ((u ∘ R) ∘ R) ∘ R
  have cr {f : ℂ → ℝ} (h : ContinuousOn f Q) : ContinuousOn (f ∘ R) Q :=
    h.comp A.continuousOn rot
  have cv : ContinuousOn v Q := ((C.add (cr C)).add (cr (cr C))).add (cr (cr (cr C)))
  have hr {f : ℂ → ℝ} (h : HarmonicOnNhd f (interior Q)) :
      HarmonicOnNhd (f ∘ R) (interior Q) := fun z hz => rotate (D z) (h _ (ri hz))
  have hv : HarmonicOnNhd v (interior Q) :=
    ((H.add (hr H)).add (hr (hr H))).add (hr (hr (hr H)))
  have inside (z : ℂ) (hz : z ∈ Q) (ne : v z ≠ 100) : z ∈ interior Q := by
    by_contra hn
    exact ne (B z ⟨subset_closure hz,hn⟩)
  have constant (x : ℂ) (hx : x ∈ Q) : v x = 100 := by
    apply le_antisymm
    · refine maximum k cv ?_ x hx
      intro z hz h
      have i := inside z hz h.ne'
      exact ⟨mem_interior_iff_mem_nhds.mp i,hv z i⟩
    · apply neg_le_neg_iff.mp
      refine maximum k cv.neg ?_ x hx
      intro z hz h
      have i := inside z hz (neg_lt_neg_iff.mp h).ne
      exact ⟨mem_interior_iff_mem_nhds.mp i,(hv z i).neg⟩
  have eq := constant c hc
  simp [v,R,turn] at eq
  linarith

end Arche.Lessons.Pde.Square
