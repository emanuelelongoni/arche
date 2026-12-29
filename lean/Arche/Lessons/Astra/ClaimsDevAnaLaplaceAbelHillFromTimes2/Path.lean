import Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Tracks
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Path
open Set Real MeasureTheory
noncomputable section
def time (g : ℝ) (v : ℝ → ℝ) (h : ℝ) :=
  (∫ y in Ioo 0 h, v y / √(h-y)) / √(2*g)

structure Track (H : ℝ) (s v : ℝ → ℝ) : Prop where
  cont : ContinuousOn s (Icc 0 H)
  foot : s 0 = 0
  d : ∀ x ∈ Ioo 0 H, HasDerivAt s (v x) x
  slope : ∀ x ∈ Ioo 0 H, 1 ≤ v x

theorem straight (g c : ℝ) (one : time g (fun _ => c) 1 = 1) :
    time g (fun _ => c) 4 = 2 ∧ time g (fun _ => c) 9 = 3 ∧
      time g (fun _ => c) (1/4) = 1/2 := by
  have e (h : ℝ) (hp : 0 < h) : time g (fun _ => c) h = c*(2*√h)/√(2*g) := by
    unfold time
    simp_rw [show ∀ y : ℝ, c / √(h-y) = c*(1/√(h-y)) by intro;ring]
    rw [integral_const_mul,Shared.kernel hp]
  rw [e _ zero_lt_one,sqrt_one] at one
  have T (a : ℝ) (ha : 0 < a) : time g (fun _ => c) (a^2) = a := by
    rw [e _ (by positivity),sqrt_sq ha.le]
    linear_combination a * one
  exact ⟨by convert T 2 (by norm_num) using 2;norm_num,
    by convert T 3 (by norm_num) using 2;norm_num,
    by convert T (1/2) (by norm_num) using 2;norm_num⟩

variable {H g : ℝ} {s v : ℝ → ℝ}

lemma recover (hg : 0 < g) (a : Track H s v) {y : ℝ} (hy : y ∈ Ioc 0 H) :
    (∫ h in Ioo 0 y, (time g v h * √(2*g))/√(y-h)) = s y * π := by
  have sub : Ioo 0 y ⊆ Ioo 0 H := Ioo_subset_Ioo_right hy.2
  have c := a.cont.mono (Icc_subset_Icc_right hy.2)
  have d := fun x hx => a.d x (sub hx)
  have i := intervalIntegral.integrableOn_deriv_of_nonneg c d
    (fun x hx => zero_le_one.trans (a.slope _ (sub hx)))
  have j : IntervalIntegrable v volume 0 y := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1.le).mpr i
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1.le c d j
  rw [a.foot,sub_zero,intervalIntegral.integral_of_le hy.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at z
  simp only [time,div_mul_cancel₀ _ (show √(2*g) ≠ 0 by positivity)]
  rw [Shared.twice _ (i.mono_set Ioo_subset_Ioc_self),z]

theorem equal (hg : 0 < g) (a : Track H s v) (high : 9 ≤ H)
    (one : s 1 = 8) (τ : ℝ) (e : ∀ h ∈ Ioc 0 H, time g v h = τ) :
    (∀ y ∈ Ioc 0 H, s y = 8*√y) ∧ s 4 = 16 ∧ s 9 = 24 ∧ s (1/4) = 4 := by
  have law (y : ℝ) (hy : y ∈ Ioc 0 H) : s y * π = τ * √(2*g) * (2*√y) := by
    rw [← recover hg a hy,← Shared.kernel hy.1,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro h hh
    dsimp only
    rw [e h ⟨hh.1,hh.2.le.trans hy.2⟩]
    ring
  have base := law 1 ⟨by norm_num,by linarith⟩
  rw [one,sqrt_one] at base
  have all (y : ℝ) (hy : y ∈ Ioc 0 H) : s y = 8*√y := by
    apply mul_right_cancel₀ pi_ne_zero
    linear_combination law y hy - √y * base
  refine ⟨all,?_,?_,?_⟩
  all_goals
    rw [all _ ⟨by norm_num,by linarith⟩]
    norm_num [Real.sqrt_div]

def Angle (v θ : ℝ → ℝ) :=
  ContinuousOn θ (Icc 0 1) ∧ ∀ x ∈ Ioo 0 1, θ x ∈ Icc (0:ℝ) (π/2) ∧ sin (θ x) = 1/v x

lemma same (hg : 0 < g) (s v r w θ ψ : ℝ → ℝ)
    (a : Track 1 s v) (b : Track 1 r w) (av : Angle v θ) (bw : Angle w ψ)
    (e : ∀ h ∈ Ioc 0 1, time g v h = time g w h) :
    EqOn s r (Icc 0 1) ∧ EqOn θ ψ (Icc 0 1) := by
  have lengths : EqOn s r (Icc 0 1) := by
    intro y hy
    rcases hy.1.eq_or_lt with z|p
    · rw [← z,a.foot,b.foot]
    have mem : y ∈ Ioc (0:ℝ) 1 := ⟨p,hy.2⟩
    apply mul_right_cancel₀ pi_ne_zero
    rw [← recover hg a mem,← recover hg b mem]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro h hh
    dsimp only
    rw [e h ⟨hh.1,hh.2.le.trans hy.2⟩]
  have angles : EqOn θ ψ (Ioo 0 1) := by
    intro x hx
    have der := (a.d x hx).unique ((b.d x hx).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun _ hz => lengths hz))
    obtain ⟨⟨al,au⟩,sa⟩ := av.2 x hx
    obtain ⟨⟨bl,bu⟩,sb⟩ := bw.2 x hx
    exact strictMonoOn_sin.injOn ⟨by linarith [pi_pos],au⟩ ⟨by linarith [pi_pos],bu⟩
      (by rw [sa,sb,der])
  exact ⟨lengths,angles.of_subset_closure av.1 bw.1 Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])⟩

theorem certificate : (type_of% @same) ∧ Tracks.Example := ⟨@same, Tracks.exampleTracks⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes2.Path
