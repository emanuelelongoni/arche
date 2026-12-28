import Mathlib

open Complex Set Metric
noncomputable section
namespace Arche.Lessons.Astra.AnaPiecesComputation4.Maximum

def box := {z : ℂ | |z.re| ≤ 1 ∧ |z.im| ≤ 1}
def inside := {z : ℂ | |z.re| < 1 ∧ |z.im| < 1}

lemma compact : IsCompact box := by
  have hc : IsClosed box :=
    (isClosed_le continuous_re.abs continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const)
  refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hc ?_
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_abs_re_add_abs_im _).trans (by linarith [hz.1, hz.2])

/-- An interior maximum is attained throughout some ball. -/
lemma localMax {f : ℂ → ℝ} (hh : InnerProductSpace.HarmonicOnNhd f inside)
    {z : ℂ} (hz : z ∈ inside) (hm : IsMaxOn f box z) :
    ∃ r : ℝ, 0 < r ∧ ball z r ⊆ box ∧ ∀ w ∈ ball z r, f w = f z := by
  have ho : IsOpen inside := (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp ho z hz
  have hs : ball z r ⊆ box := fun w hw => ⟨(h hw).1.le, (h hw).2.le⟩
  have ha : InnerProductSpace.HarmonicOnNhd f (ball z r) := fun w hw => hh w (h hw)
  obtain ⟨F, hd, he⟩ := ha.exists_analyticOnNhd_ball_re_eq
  have eq (w : ℂ) (hw : w ∈ ball z r) : ‖cexp (F w)‖ = Real.exp (f w) := by
    rw [norm_exp, show (F w).re = f w from he hw]
  have hz' := mem_ball_self (x := z) hr
  have hmax : IsMaxOn (norm ∘ fun w => cexp (F w)) (ball z r) z := by
    intro w hw
    change ‖cexp (F w)‖ ≤ ‖cexp (F z)‖
    rw [eq w hw, eq z hz']
    exact Real.exp_le_exp.mpr (hm (hs hw))
  have hc := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball z r).isPreconnected isOpen_ball hd.differentiableOn.cexp hz' hmax
  refine ⟨r, hr, hs, fun w hw => Real.exp_injective ?_⟩
  rw [← eq w hw, ← eq z hz']
  exact hc hw

/-- A rightmost maximizer on the compact square must lie on its boundary. -/
theorem principle (f : ℂ → ℝ) (hc : ContinuousOn f box)
    (hh : InnerProductSpace.HarmonicOnNhd f inside) (C : ℝ)
    (hb : ∀ z ∈ box, z ∉ inside → f z ≤ C) : f 0 ≤ C := by
  have h0 : (0 : ℂ) ∈ box := by simp [box]
  obtain ⟨p,hp,hmax⟩ := compact.exists_isMaxOn ⟨0,h0⟩ hc
  let K := {z ∈ box | f p ≤ f z}
  have hk : IsCompact K := compact.of_isClosed_subset
    (compact.isClosed.isClosed_le continuousOn_const hc) (fun _ hz => hz.1)
  obtain ⟨z,hz,hright⟩ := hk.exists_isMaxOn ⟨p,hp,le_rfl⟩ continuous_re.continuousOn
  have hm : IsMaxOn f box z := fun _ hw => (hmax hw).trans hz.2
  refine (hm h0).trans (hb z hz.1 ?_)
  intro hin
  obtain ⟨r,hr,hs,eq⟩ := localMax hh hin hm
  let w := z + ↑(r/2 : ℝ)
  have hw : w ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    unfold w
    rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hle : w.re ≤ z.re := hright (show w ∈ K from ⟨hs hw, (eq w hw).symm ▸ hz.2⟩)
  simp [w] at hle
  linarith

end Arche.Lessons.Astra.AnaPiecesComputation4.Maximum
