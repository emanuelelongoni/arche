import Mathlib

open Metric Set Filter
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Limits

def disc := ball (0:ℂ) 1

def Hyp (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  (∀ n, DifferentiableOn ℂ (F n) disc) ∧ TendstoUniformlyOn F f atTop disc

def powers (n : ℕ) (z : ℂ) := z^(n+1) / ((n:ℂ)+1)

lemma powers_deriv (n : ℕ) (z : ℂ) : HasDerivAt (powers n) (z^n) z := by
  refine ((hasDerivAt_pow (n+1) z).div_const ((n:ℂ)+1)).congr_deriv ?_
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  simp [mul_div_cancel_left₀ _ hn]

lemma power_limit : Hyp powers (fun _ => 0) := by
  refine ⟨fun n z _ => (powers_deriv n z).differentiableAt.differentiableWithinAt,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn
  intro z hz
  have b : ‖z‖ ≤ 1 := by simpa [disc] using (mem_ball.mp hz).le
  rw [dist_zero_left,powers,norm_div,norm_pow,
    show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
      exact_mod_cast (show ‖(↑((n:ℝ)+1) : ℂ)‖ = (n:ℝ)+1 by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)])]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) b) (by positivity)) hn

lemma edge : (1:ℂ) ∈ closure disc := by
  rw [disc,closure_ball _ one_ne_zero]
  simp

lemma deriv_fails : ¬ TendstoUniformlyOn (deriv ∘ powers) (deriv (fun _ : ℂ => (0:ℂ))) atTop disc := by
  intro h
  obtain ⟨n,hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) (1/2) (by norm_num)).exists
  have sub : disc ⊆ {z : ℂ | ‖z^n‖ ≤ 1/2} := by
    intro z hz
    have e := hn z hz
    rw [Function.comp_apply,(powers_deriv n z).deriv,deriv_const',dist_zero_left] at e
    exact e.le
  have cl : IsClosed {z : ℂ | ‖z^n‖ ≤ 1/2} := isClosed_le (by fun_prop) continuous_const
  have h1 : ‖(1:ℂ)^n‖ ≤ 1/2 := closure_minimal sub cl edge
  norm_num at h1

def pole (z : ℂ) := 1/(z-1)

lemma pole_limit : Hyp (fun _ => pole) pole := by
  refine ⟨fun n z hz => ?_,?_⟩
  · unfold pole
    refine DifferentiableWithinAt.div (by fun_prop) (by fun_prop) ?_
    apply sub_ne_zero.mpr
    intro e
    simp [disc,e] at hz
  · rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε he => Eventually.of_forall fun _ _ _ => by simpa using he

def Extends (f : ℂ → ℂ) := ∃ R : ℝ, 1 < R ∧
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ EqOn g f disc

lemma pole_fails : ¬ Extends pole := by
  rintro ⟨R,hR,g,hg,eq⟩
  have h : EqOn (fun z => g z * (z-1)) (fun _ => 1) disc := by
    intro z hz
    have ne : z ≠ 1 := by intro e; simp [disc,e] at hz
    exact (congrArg (· * (z-1)) (eq hz)).trans (div_mul_cancel₀ _ (sub_ne_zero.mpr ne))
  have sub : closure disc ⊆ ball (0:ℂ) R := by
    rw [disc,closure_ball _ one_ne_zero]
    exact closedBall_subset_ball hR
  have bad := h.of_subset_closure
    ((hg.continuousOn.mono sub).mul (continuous_id.sub continuous_const).continuousOn)
    continuousOn_const subset_closure (Subset.rfl) edge
  simp at bad

theorem what_survives :
    (∀ F f, Hyp F f → DifferentiableOn ℂ f disc ∧
      (∀ z ∈ disc, Tendsto (fun n => deriv (F n) z) atTop (𝓝 (deriv f z))) ∧
      (∀ K ⊆ disc, IsCompact K → TendstoUniformlyOn (deriv ∘ F) (deriv f) atTop K)) ∧
    (∃ F f, Hyp F f ∧ ¬ TendstoUniformlyOn (deriv ∘ F) (deriv f) atTop disc) ∧
    (∃ F f, Hyp F f ∧ ¬ Extends f) := by
  refine ⟨?_,⟨_,_,power_limit,deriv_fails⟩,⟨_,_,pole_limit,pole_fails⟩⟩
  rintro F f ⟨d,h⟩
  have loc := h.tendstoLocallyUniformlyOn
  have op : IsOpen disc := isOpen_ball
  have l := loc.deriv (Eventually.of_forall d) op
  exact ⟨loc.differentiableOn (Eventually.of_forall d) op, fun _ hz => l.tendsto_at hz,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact op).mp l⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Limits
