import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Powers
open Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Shared
open Filter Topology

def Scales (V : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ {x : ℝ → ℝ} {h T : ℝ}, Motion V 0 h x → Least x T →
    Motion V 0 (h/2) (fun t => x (t/c) / 2) ∧ Least (fun t => x (t/c) / 2) (c*T)

def Diverges (V : ℝ → ℝ) : Prop :=
  ∀ B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ T, Period V 0 h T → B < T

private lemma scale {V : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, deriv V (x/2) = deriv V x / c / (2*c)) : Scales V c := by
  intro x h T hm ht
  obtain ⟨h0,v0,ode⟩ := hm
  have dt (t : ℝ) : HasDerivAt (fun s => s/c) (1/c) t :=
    (hasDerivAt_id' t).div_const c
  have dx (t : ℝ) : HasDerivAt (fun s => x (s/c) / 2) (deriv x (t/c) / (2*c)) t := by
    convert (((ode (t/c)).1.comp t (dt t)).div_const 2) using 1 <;> first | rfl | ring
  have eq : deriv (fun s => x (s/c) / 2) = fun t => deriv x (t/c) / (2*c) :=
    funext fun t => (dx t).deriv
  refine ⟨⟨by simp [h0], by rw [eq]; simp [v0], fun t => ?_⟩,
    ⟨mul_pos hc ht.1.1, fun t => ?_⟩, fun s hs => ?_⟩
  · rw [eq]
    refine ⟨dx t, ?_⟩
    rw [hf]
    convert (((ode (t/c)).2.comp t (dt t)).div_const (2*c)) using 1 <;> first | rfl | ring
  · dsimp only
    rw [add_div, mul_div_cancel_left₀ _ hc.ne', ht.1.2]
  · rw [mul_comm, ← le_div_iff₀ hc]
    refine ht.2 ⟨div_pos hs.1 hc, fun t => ?_⟩
    have e := hs.2 (t*c)
    simpa [add_div, hc.ne'] using e

private lemma large {V : ℝ → ℝ} (hd : Differentiable ℝ V) (hn : ∀ x, 0 ≤ V x)
    (hz : ∀ x, deriv V x = 0 → x = 0)
    (hb : ∀ h : ℝ, 0 < h → h < 1 → V h ≤ h^4) : Diverges V := by
  intro B
  have ev : ∀ᶠ h in 𝓝 (0:ℝ), 2*h*B < 1 :=
    (show Continuous (fun h : ℝ => 2*h*B) by fun_prop).continuousAt.eventually
      (eventually_lt_nhds (by simp : 2*(0:ℝ)*B < 1))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    ev.filter_mono nhdsWithin_le_nhds] with h hh hh1 he
  change 0 < h at hh
  rintro T ⟨x,⟨hx,hv,ode⟩,ht⟩
  rw [zero_add] at hx
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (ode t).1.continuousAt
  have cv : Continuous (deriv x) :=
    continuous_iff_continuousAt.mpr fun t => (ode t).2.continuousAt
  let E := fun t => deriv x t ^ 2 / 2 + V (x t)
  have dE (t : ℝ) : HasDerivAt E 0 t := by
    convert (((ode t).2.pow 2).div_const 2).add ((hd (x t)).hasDerivAt.comp t (ode t).1) using 1
    · rfl
    norm_num
    ring
  have speed (t : ℝ) : -(2*h^2) ≤ deriv x t := by
    have eq := is_const_of_deriv_eq_zero (f := E) (fun z => (dE z).differentiableAt)
      (fun z => (dE z).deriv) t 0
    simp only [E, hx, hv] at eq
    have sq : (deriv x t)^2 ≤ (2*h^2)^2 := by
      nlinarith [hn (x t), hb h hh hh1, sq_nonneg (h^2)]
    exact (abs_le.mp ((sq_le_sq.mp sq).trans_eq (abs_of_nonneg (by positivity)))).1
  obtain ⟨r,hr,hr0⟩ := exists_deriv_eq_zero ht.1.1 cx.continuousOn
    (by simpa using (ht.1.2 0).symm)
  obtain ⟨z,hz',hz0⟩ := exists_hasDerivAt_eq_zero (f' := fun t => -deriv V (x t))
    hr.1 cv.continuousOn (hv.trans hr0.symm) (fun t _ => (ode t).2)
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope x (deriv x) hz'.1 cx.continuousOn
    (fun t _ => (ode t).1)
  rw [hz _ (neg_eq_zero.mp hz0), hx, sub_zero, zero_sub] at hu
  have hu' := (le_div_iff₀ hz'.1).mp ((speed u).trans_eq hu)
  have hzB : B < z := by
    by_contra! hzB
    nlinarith [mul_lt_mul_of_pos_left he hh, mul_le_mul_of_nonneg_left hzB (sq_nonneg h)]
  exact hzB.trans (hz'.2.trans hr.2)

theorem powers :
    Scales (fun x => x^4) 2 ∧ Scales (fun x => x^6) 4 ∧
    Diverges (fun x => x^4) ∧ Diverges (fun x => x^6) := by
  have d4 (x : ℝ) : deriv (fun x : ℝ => x^4) x = 4*x^3 := by
    simp
  have d6 (x : ℝ) : deriv (fun x : ℝ => x^6) x = 6*x^5 := by
    simp
  refine ⟨scale (by norm_num) ?_, scale (by norm_num) ?_,
    large (by fun_prop) (fun x => by positivity) ?_ (fun _ _ _ => le_rfl),
    large (by fun_prop) (fun x => by positivity) ?_ ?_⟩
  · intro x; rw [d4,d4]; ring
  · intro x; rw [d6,d6]; ring
  · intro x; simp [d4]
  · intro x; simp [d6]
  · intro h hh hh1
    exact pow_le_pow_of_le_one hh.le hh1.le (by decide)

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Powers
