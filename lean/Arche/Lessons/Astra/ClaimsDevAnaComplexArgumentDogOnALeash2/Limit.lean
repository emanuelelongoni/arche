import Arche.Lessons.ComplexAnalysis.Rouche
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Limit
open Set Metric Filter ComplexAnalysis.Argument
open scoped Topology
noncomputable section

abbrev disc := closedBall (0:ℂ) 1

structure Data (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  an : AnalyticOnNhd ℂ f disc
  ans : ∀ n, AnalyticOnNhd ℂ (F n) disc
  un : TendstoUniformlyOn F f atTop disc
  zero : ∀ z ∈ disc, f z = 0 ↔ z = 0
  ord : analyticOrderAt f 0 = 2

lemma positive {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (h : Data F f) :
    ∀ᶠ n in atTop, count (F n) (ball 0 1) = 2 ∧
      ∀ z ∈ ball (0:ℂ) 1, F n z = 0 → ‖z‖ < 1/100 := by
  let K := disc ∩ {z : ℂ | 1/100 ≤ ‖z‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have kn : K.Nonempty := ⟨1,by norm_num [K,disc]⟩
  obtain ⟨w,hw,hmin⟩ := hk.exists_isMinOn kn (h.an.continuousOn.norm.mono inter_subset_left)
  have hw0 : w ≠ 0 := by
    intro e
    have := hw.2
    norm_num [e] at this
  have hp := norm_pos_iff.mpr (mt (h.zero w hw.1).mp hw0)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.un _ hp] with n hn
  have bound (z : ℂ) (hz : z ∈ K) : ‖F n z - f z‖ < ‖f z‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact (hn z hz.1).trans_le (hmin hz)
  have close (z : ℂ) (hz : z ∈ disc) (e : F n z = 0) : ‖z‖ < 1/100 := by
    by_contra! le
    have := bound z ⟨hz,le⟩
    simp [e] at this
  have ro := ComplexAnalysis.Rouche.rouche (by norm_num : (0:ℝ) ≤ 1) h.an
    (g := fun z => F n z - f z) (fun z hz => (h.ans n z hz).sub (h.an z hz))
    (fun z hz => bound z ⟨sphere_subset_closedBall hz,by
      have : ‖z‖ = 1 := by simpa using hz
      change 1/100 ≤ ‖z‖
      rw [this]; norm_num⟩)
  rw [show (fun z => f z + (F n z - f z)) = F n by ext z; simp] at ro
  have same : zeros (F n) (ball 0 1) = zeros (F n) disc := by
    ext z
    refine ⟨fun hz => ⟨ball_subset_closedBall hz.1,hz.2⟩,fun hz => ⟨?_,hz.2⟩⟩
    simpa using (close z hz.1 hz.2).trans (by norm_num : (1:ℝ)/100 < 1)
  have only : zeros f disc = {0} := by
    ext z
    exact ⟨fun hz => (h.zero z hz.1).mp hz.2,fun hz => by
      obtain rfl : z = 0 := hz
      exact ⟨by simp [disc],(h.zero _ (by simp [disc])).mpr rfl⟩⟩
  refine ⟨?_,fun z hz => close z (ball_subset_closedBall hz)⟩
  rw [show count (F n) (ball 0 1) = count (F n) disc by unfold count; rw [same],← ro]
  rw [count,only,dite_eq_left (Set.finite_singleton _),Set.Finite.toFinset_singleton,Finset.sum_singleton]
  simp [analyticOrderNatAt,h.ord]

def RealOn (g : ℂ → ℂ) := ∀ x : ℝ, (g x).im = 0

def eps (n : ℕ) : ℝ := 1/(n+1)
def exampleF (n : ℕ) (z : ℂ) := z^2 + (eps n : ℂ)

lemma exampleData : Data exampleF (fun z => z^2) := by
  refine ⟨fun z _ => by fun_prop,fun n z _ => by unfold exampleF; fun_prop,?_,
    fun z _ => by simp,?_⟩
  · have h : Tendsto eps atTop (𝓝 0) := by
      unfold eps
      simpa [Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [h.eventually (gt_mem_nhds he)] with n hn
    intro z _
    have pos : 0 < eps n := by unfold eps; positivity
    simpa [exampleF,dist_eq_norm,abs_of_pos pos] using hn
  · change analyticOrderAt ((id : ℂ → ℂ)^2) 0 = 2
    rw [analyticOrderAt_pow analyticAt_id]
    simp

theorem what_survives :
    (∀ (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ), Data F f →
      ∀ᶠ n in atTop, count (F n) (ball 0 1) = 2 ∧
        ∀ z ∈ ball (0:ℂ) 1, F n z = 0 → ‖z‖ < 1/100) ∧
    (∃ (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ), Data F f ∧ RealOn f ∧ ∀ n, RealOn (F n) ∧
      (∀ x : ℝ, F n x ≠ 0) ∧ (∀ z : ℂ, F n z = 0 → analyticOrderAt (F n) z = 1)) := by
  refine ⟨fun _ _ => positive,exampleF,_,exampleData,fun x => by simp [sq],fun n => ?_⟩
  have pos : 0 < eps n := by unfold eps; positivity
  refine ⟨fun x => by simp [exampleF,sq],?_,?_⟩
  · intro x
    have hp : 0 < x^2 + eps n := by positivity
    unfold exampleF
    exact_mod_cast hp.ne'
  · intro z hz
    have nz : z ≠ 0 := by
      rintro rfl
      simp [exampleF,pos.ne'] at hz
    have ha : AnalyticAt ℂ (exampleF n) z := by unfold exampleF; fun_prop
    apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    rw [show deriv (exampleF n) z = _ from (((hasDerivAt_id' z).pow 2).add_const (eps n:ℂ)).deriv]
    simp [nz]

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Limit
