import Arche.Developments.FourCorners.Claim6
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseSymmetricFourCorners1.Roads
open Arche.Developments.FourCorners.Basic Arche.Developments.FourCorners.Claim6 Set Real
noncomputable section

abbrev Plane := ℝ × ℝ
def line (a b : Plane) (t : ℝ) : Plane :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

def leg (a b : Plane) : ℝ := ∫ t in (0 : ℝ)..1, g (line a b t) (b - a)

lemma neg_leg (a b : Plane) : leg (-a) (-b) = leg a b := by
  unfold leg
  apply intervalIntegral.integral_congr
  intro t _
  simp only [line, g, form_apply, p, q, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
  ring

lemma evaluate (a b : Plane) (h : ∀ t : ℝ, line a b t ∈ cutPlane) :
    leg a b = angle b - angle a := by
  have d (t : ℝ) : HasDerivAt (line a b) (b - a) t := by
    have aux (x y : ℝ) : HasDerivAt (fun s : ℝ => x + s * (y - x)) (y - x) t := by
      simpa using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
    exact (aux a.1 b.1).prodMk (aux a.2 b.2)
  have cont : Continuous (fun t => g (line a b t) (b - a)) := by
    have nz (t : ℝ) : (line a b t).1 ^ 2 + (line a b t).2 ^ 2 ≠ 0 := by
      apply (sq_pos _).ne'
      intro he
      apply h t
      rw [he]
      exact ⟨rfl, le_rfl⟩
    simp only [g, form_apply, p, q]
    have lc : Continuous (line a b) := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
    fun_prop (disch := exact nz _)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := angle ∘ line a b) (f' := fun t => g (line a b t) (b - a))
    (fun t _ => (hasFDerivAt_angle (h t)).comp_hasDerivAt t (d t))
    (cont.intervalIntegrable 0 1)
  have l0 : line a b 0 = a := by simp [line]
  have l1 : line a b 1 = b := by simp [line]
  simpa only [leg, Function.comp_apply, l0, l1] using e

