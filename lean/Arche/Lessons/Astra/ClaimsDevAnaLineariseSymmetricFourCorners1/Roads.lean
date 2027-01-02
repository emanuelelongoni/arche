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

def road (u v : ℝ) := leg (1, 0) (u, v) + leg (u, v) (-1, 0)

lemma difference (u v : ℝ) (hv : v ≠ 0) :
    road u v = angle (u, v) - angle (-u, -v) := by
  have first : ∀ t, line (1, 0) (u, v) t ∈ cutPlane := by
    intro t
    simp [cutPlane, line, hv]
    rintro rfl; norm_num
  have second : ∀ t, line (-u, -v) (1, 0) t ∈ cutPlane := by
    intro t
    rintro ⟨eq, le⟩
    simp only [line] at eq le
    have e : (t - 1) * v = 0 := by linarith
    have := (mul_eq_zero.mp e).resolve_right hv
    rw [sub_eq_zero.mp this] at le
    linarith
  have neg : leg (u, v) (-1, 0) = leg (-u, -v) (1, 0) := by
    convert neg_leg (-u, -v) (1, 0) using 2 <;> ext <;> simp
  unfold road
  rw [evaluate _ _ first, neg, evaluate _ _ second]
  ring

lemma through (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, line (a, 0) (b, 0) t = (0, 0) := by
  have h : Continuous (fun t : ℝ => a + t * (b - a)) := by fun_prop
  obtain ⟨t, ht, eq⟩ := intermediate_value_Icc' zero_le_one h.continuousOn
    (show (0 : ℝ) ∈ Icc (a + 1 * (b - a)) (a + 0 * (b - a)) from by simp [ha, hb])
  exact ⟨t, ht, by simp [line, eq]⟩

theorem certificate (u v : ℝ) :
    (0 < v → road u v = π) ∧ (v < 0 → road u v = -π) ∧
    (v = 0 → ∃ t ∈ Icc (0 : ℝ) 1, line (1, 0) (u, v) t = (0, 0) ∨
      line (u, v) (-1, 0) t = (0, 0)) := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [difference u v h.ne', angle_upper u h, angle_lower _ (neg_neg_of_pos h), neg_div_neg_eq]
    ring
  · rw [difference u v h.ne, angle_lower u h, angle_upper _ (neg_pos.mpr h), neg_div_neg_eq]
    ring
  · rintro rfl
    rcases le_total u 0 with h | h
    · obtain ⟨t, ht, e⟩ := through 1 u zero_le_one h
      exact ⟨t, ht, Or.inl e⟩
    · obtain ⟨t, ht, e⟩ := through u (-1) h (by norm_num)
      exact ⟨t, ht, Or.inr e⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaLineariseSymmetricFourCorners1.Roads
