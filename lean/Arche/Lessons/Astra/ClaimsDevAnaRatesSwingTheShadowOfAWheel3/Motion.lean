import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Shared
import Arche.Lessons.Astra.PhysForce1.Turning

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Motion
open Shared Real Set MeasureTheory

private lemma slope (x : ℝ) : deriv V x = 2*x^3*(2-3*x^2) := by
  unfold V
  refine (((hasDerivAt_id' x).pow 4).sub ((hasDerivAt_id' x).pow 6)).deriv.trans ?_
  norm_num
  ring

private lemma oddSlope (x : ℝ) : deriv V (-x) = -deriv V x := by
  rw [slope, slope]
  ring

private lemma ascending {x : ℝ} (h : Good x) : 0 < deriv V x := by
  rw [slope]
  have hx := h.1
  have hs : x^2 < (2:ℝ)/3 := (Real.lt_sqrt hx.le).mp h.2
  exact mul_pos (by positivity) (by linarith)

lemma motion (A : ℝ) (h : Good A) :
    IntervalIntegrable (f A) volume (-A) A ∧ Released A (2*(∫ x in (-A)..A, f A x)) := by
  have ha := h.1
  have sm : ContDiff ℝ 2 V := by unfold V; fun_prop
  have mono : StrictMonoOn V (Icc 0 A) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) sm.continuous.continuousOn
    rw [interior_Icc]
    exact fun x hx => ascending ⟨hx.1, hx.2.trans h.2⟩
  have low (x : ℝ) (hx : x ∈ Ioo (-A) A) : V x < V A := by
    have lt := abs_lt.mpr hx
    have e : V |x| = V x := by unfold V; rw [Even.pow_abs (by decide : Even 4), Even.pow_abs (by decide : Even 6)]
    rw [← e]
    exact mono ⟨abs_nonneg x, lt.le⟩ ⟨ha.le, le_rfl⟩ lt
  have left : V (-A) = V A := by unfold V; ring
  have da : deriv V (-A) < 0 := by rw [oddSlope]; exact neg_neg_of_pos (ascending h)
  obtain ⟨integrable, _, x, v, x0, v0, path, _, ran, per, uniq⟩ :=
    PhysForce1.Turning.turning isOpen_univ convex_univ (mem_univ (-A)) (mem_univ A)
      (by linarith) sm.contDiffOn zero_lt_one left rfl low da (ascending h)
  refine ⟨integrable, -x, -v, ⟨by simp [x0], by simp [v0], fun t => (path.dx t).neg,
    fun t => ?_⟩, ?_, ?_, ?_⟩
  · simpa only [Pi.neg_apply, oddSlope, div_one] using (path.dv t).neg
  · ext y
    have eq : y ∈ range (-x) ↔ -y ∈ range x := by
      simp only [mem_range, Pi.neg_apply, neg_eq_iff_eq_neg]
    rw [eq, ran]
    simp only [mem_Icc]
    constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
  · have eq : {P | 0 < P ∧ Function.Periodic (-x) P} =
        {P | 0 < P ∧ Function.Periodic x P} := by
      ext P
      simp [Function.Periodic]
    rwa [eq]
  · rintro y u ⟨y0, u0, dy, du⟩
    obtain ⟨ey, eu⟩ := uniq (-y) (-u) (by simp [y0]) (by simp [u0])
      ⟨fun t => (dy t).neg, fun t => by
        simpa only [Pi.neg_apply, oddSlope, div_one] using (du t).neg⟩ (fun _ => mem_univ _)
    exact ⟨neg_eq_iff_eq_neg.mp ey, neg_eq_iff_eq_neg.mp eu⟩

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Motion
