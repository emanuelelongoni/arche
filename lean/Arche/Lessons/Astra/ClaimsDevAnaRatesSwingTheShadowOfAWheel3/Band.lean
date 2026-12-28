import Arche.Lessons.Astra.AnaRates1.Small

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Band

open AnaRates1 Real Set Filter Topology
noncomputable section

variable {F : ℝ → ℝ} {m g d κ R : ℝ}

/-- The load is inverted on a branch that stays near the given equilibrium. -/
lemma compliance (df : HasDerivAt F κ d) (hk : 0 < κ) (eq : F d = m*g)
    (s : ℝ → ℝ) (hs : Tendsto s (𝓝[≠] 0) (𝓝 0))
    (load : ∀ᶠ w in 𝓝[≠] (0:ℝ), F (d + s w) = m*g + w) :
    Tendsto (fun w => s w / w) (𝓝[≠] 0) (𝓝 (1/κ)) := by
  have nz : ∀ᶠ w in 𝓝[≠] (0:ℝ), s w ≠ 0 := by
    filter_upwards [load, self_mem_nhdsWithin] with w hw hn
    intro e
    rw [e, add_zero, eq] at hw
    exact hn (show w = 0 by linarith)
  have t : Tendsto s (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,nz⟩
  rw [one_div]
  refine ((df.tendsto_slope_zero.comp t).inv₀ hk.ne').congr' ?_
  filter_upwards [load] with w hw
  simp [Function.comp_apply, hw, eq, div_eq_mul_inv, mul_comm]

private lemma primitive {G : ℝ → ℝ} (hr : 0 < R)
    (c : ContDiffOn ℝ 1 G (Ioo (-R) R)) :
    ∃ V : ℝ → ℝ, ContDiffOn ℝ 2 V (Ioo (-R) R) ∧ EqOn (deriv V) G (Ioo (-R) R) := by
  let V := fun x => ∫ y in (0:ℝ)..x, G y
  have h0 : (0:ℝ) ∈ Ioo (-R) R := ⟨by linarith,hr⟩
  have dc := c.continuousOn
  have dv (x) (hx : x ∈ Ioo (-R) R) : HasDerivAt V (G x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((dc.mono ((ordConnected_Ioo : OrdConnected (Ioo (-R) R)).uIcc_subset h0 hx)).intervalIntegrable)
      (dc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (dc.continuousAt (isOpen_Ioo.mem_nhds hx))
  have e : EqOn (deriv V) G (Ioo (-R) R) := fun x hx => (dv x hx).deriv
  refine ⟨V,?_,e⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun x hx => (dv x hx).differentiableAt.differentiableWithinAt,
    by simp, c.congr e⟩

def Motion (F : ℝ → ℝ) (m g y₀ : ℝ) (y : ℝ → ℝ) :=
  y 0 = y₀ ∧ deriv y 0 = 0 ∧ ∀ t, HasDerivAt y (deriv y t) t ∧
    HasDerivAt (deriv y) ((m*g - F (y t))/m) t

def Periods (F : ℝ → ℝ) (m g d T : ℝ) :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
    ∃ y, Motion F m g (d+h) y ∧ (∀ z, Motion F m g (d+h) z → z = y) ∧
      ∃ P, IsLeast {p | 0 < p ∧ Function.Periodic y p} P ∧ |P - T| < ε

private lemma periods {V : ℝ → ℝ} {ω : ℝ} (hr : 0 < R) (hw : 0 < ω)
    (cv : ContDiffOn ℝ 2 V (Ioo (-R) R)) (v0 : deriv V 0 = 0)
    (v2 : deriv (deriv V) 0 = ω^2)
    (slope : ∀ x, |x| < R → deriv V x = (F (d+x) - m*g)/m) :
    Periods F m g d (2*π/ω) := by
  intro ε he
  have ct : ContinuousAt (fun w => 2*π/w) ω := continuousAt_const.div continuousAt_id hw.ne'
  obtain ⟨s,hs,hs'⟩ := Metric.continuousAt_iff.mp ct ε he
  obtain ⟨η,hη,lt⟩ := exists_between (lt_min hs hw)
  obtain ⟨hηs,hηw⟩ := lt_min_iff.mp lt
  have low := hs' (x := ω+η) (by rw [Real.dist_eq]; simpa [abs_of_pos hη] using hηs)
  have high := hs' (x := ω-η) (by rw [Real.dist_eq]; simpa [abs_of_pos hη] using hηs)
  rw [Real.dist_eq,abs_lt] at low high
  obtain ⟨δ,hδ,main⟩ := Small.corrected hr cv v0 v2 hw hη hηw
  obtain ⟨dv,c,dz⟩ := Small.regularity hr cv v2
  obtain ⟨r,u,_,hrR,hu,hur,_,_,_,barrier⟩ :=
    Well.well hr (sub_pos.mpr hηw) (sub_lt_self ω hη) (lt_add_of_pos_right ω hη)
      dv c.continuousOn v0 dz
  refine ⟨min δ u,lt_min hδ hu,?_⟩
  intro h hn hh
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
  obtain ⟨x,⟨x0,vx,sol⟩,uniq,T,least,t1,t2⟩ := main h hn h1
  let y := fun t => d + x t
  have dy (t) : HasDerivAt y (deriv x t) t := (sol t).2.1.const_add d
  have vy : deriv y = deriv x := funext fun t => (dy t).deriv
  refine ⟨y,?_,?_,T,?_,?_⟩
  · unfold Motion
    rw [vy]
    refine ⟨by simp [y,x0],vx,fun t => ⟨dy t,?_⟩⟩
    have ht := (sol t).2.2
    rwa [slope _ (sol t).1, ← neg_div, neg_sub] at ht
  · rintro z ⟨z0,vz,zsol⟩
    let a := fun t => z t - d
    have a0 : a 0 = h := by simp [a,z0]
    have da (t) : HasDerivAt a (deriv z t) t := (zsol t).1.sub_const d
    have acc (t) (htr : |a t| < R) : HasDerivAt (deriv z) (-deriv V (a t)) t := by
      rw [slope _ htr, ← neg_div, neg_sub, show d+a t = z t by simp [a]]
      exact (zsol t).2
    have cont : Continuous (deriv z) :=
      continuous_iff_continuousAt.mpr fun t => (zsol t).2.continuousAt
    obtain ⟨_,lo,hi⟩ := barrier h hn h2
    have trapped := Trap.confined (h2.trans_le hur) lo hi
      (fun b hb => dv b (hb.trans_lt hrR)) a0 vz da cont
      (fun t ht => acc t (ht.trans_lt hrR))
    have rel : Small.Released V R h a := by
      unfold Small.Released
      rw [show deriv a = deriv z from funext fun t => (da t).deriv]
      refine ⟨a0,vz,fun t => ?_⟩
      have htr := (trapped t).1.trans hrR
      exact ⟨htr, da t, acc t htr⟩
    funext t
    change z t = d + x t
    rw [← uniq a rel]
    simp [a]
  · have pe : {p | 0 < p ∧ Function.Periodic y p} =
        {p | 0 < p ∧ Function.Periodic x p} := by
      ext p
      simp [Function.Periodic,y]
    rwa [pe]
  · exact abs_lt.mpr ⟨by linarith [low.1], by linarith [high.2]⟩

def Branch (F : ℝ → ℝ) (m g d : ℝ) (s : ℝ → ℝ) :=
  Tendsto s (𝓝[≠] 0) (𝓝 0) ∧ ∀ᶠ w in 𝓝[≠] (0:ℝ), F (d+s w) = m*g+w

private lemma branch (df : HasStrictDerivAt F κ d) (hk : 0 < κ) (eq : F d = m*g) :
    ∃ s, Branch F m g d s := by
  let ψ := df.localInverse F κ d hk.ne'
  have ψ0 : ψ (F d) = d := (df.eventually_left_inverse hk.ne').self_of_nhds
  have shift : Tendsto (fun w => F d + w) (𝓝[≠] 0) (𝓝 (F d)) := by
    simpa using (tendsto_const_nhds (x := F d)).add
      (show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨fun w => ψ (F d + w) - d, ?_, ?_⟩
  · have t : Tendsto ψ (𝓝 (F d)) (𝓝 (ψ (F d))) := (df.to_localInverse hk.ne').hasDerivAt.continuousAt
    rw [ψ0] at t
    simpa [Function.comp_def] using (t.comp shift).sub_const d
  · filter_upwards [shift.eventually (df.eventually_right_inverse hk.ne')] with w hw
    rw [add_sub_cancel, ← eq]
    exact hw

theorem certificate (m g d κ R : ℝ) (F : ℝ → ℝ) (hm : 0 < m) (hg : 0 < g) (hd : 0 < d)
    (hk : 0 < κ) (hr : 0 < R) (hf : ContDiffOn ℝ 1 F (Ioo (d-R) (d+R)))
    (eq : F d = m*g) (der : deriv F d = κ) :
    (∃ s, Branch F m g d s) ∧
    (∀ s, Branch F m g d s → Tendsto (fun w => s w / w) (𝓝[≠] 0) (𝓝 (1/κ))) ∧
    Periods F m g d (2*π*√(m/κ)) ∧
    (2*π*√(d/g) < 2*π*√(m/κ) ↔ d/(m*g) < 1/κ) := by
  have cf : ContDiffAt ℝ 1 F d :=
    hf.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))
  have df : HasStrictDerivAt F κ d := der ▸ cf.hasStrictDerivAt_deriv one_ne_zero
  refine ⟨branch df hk eq, fun s h => compliance df.hasDerivAt hk eq s h.1 h.2,?_,?_⟩
  · let G := fun x => (F (d+x) - m*g)/m
    have cv : ContDiffOn ℝ 1 G (Ioo (-R) R) := by
      have h : ContDiffOn ℝ 1 (fun x => F (d+x)) (Ioo (-R) R) :=
        hf.comp (f := fun x => d+x) (by fun_prop)
          (by rintro x ⟨a,b⟩; constructor <;> dsimp <;> linarith)
      unfold G
      exact (h.sub contDiffOn_const).div_const m
    obtain ⟨V,c,e⟩ := primitive hr cv
    have near : Ioo (-R) R ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) hr
    have dz : HasDerivAt G (κ/m) 0 := by
      have hh : HasDerivAt F κ (d+0) := by simpa using df.hasDerivAt
      simpa [G,Function.comp_def] using
        ((hh.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add d)).sub_const (m*g)).div_const m
    rw [show 2*π*√(m/κ) = 2*π/√(κ/m) by rw [div_eq_mul_inv (2*π), ← Real.sqrt_inv, inv_div]]
    refine periods hr (by positivity) c ?_ ?_ (fun x hx => e (abs_lt.mp hx))
    · rw [e (mem_of_mem_nhds near)]
      simp [G,eq]
    · rw [Real.sq_sqrt (by positivity)]
      exact (dz.congr_of_eventuallyEq (e.eventuallyEq_of_mem near)).deriv
  · rw [mul_lt_mul_iff_right₀ (by positivity : 0 < 2*π), Real.sqrt_lt_sqrt_iff (by positivity)]
    field_simp

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Band
