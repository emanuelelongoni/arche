import Mathlib

namespace Arche.Lessons.Astra.ClaimsNearest1.Corners
noncomputable section

/-- A nonconstant affine parametrisation of the line is injective, so distinct
parameters correspond to distinct points. -/
def Many (f : ℝ → ℝ) : Prop :=
  ∃ s t : ℝ, s ≠ t ∧ (∀ u, f s ≤ f u) ∧ (∀ u, f t ≤ f u)

def taxicab (x y a b t : ℝ) := |x + a*t| + |y + b*t|

lemma estimate (x y a b s t : ℝ) (hs : x + a*s = 0) :
    taxicab x y a b s + (|a|-|b|)*|s-t| ≤ taxicab x y a b t := by
  have h := abs_add_le (y+b*t) (b*(s-t))
  rw [show y + b*t + b*(s-t) = y + b*s by ring, abs_mul] at h
  have e : |x+a*t| = |a| * |s-t| := by
    rw [← abs_mul, show a*(s-t) = -(x+a*t) by linarith, abs_neg]
  unfold taxicab
  rw [hs, abs_zero, e]
  linarith

lemma unique {x y a b : ℝ} (h : |b| < |a|) : ¬ Many (taxicab x y a b) := by
  have ha := abs_pos.mp ((abs_nonneg b).trans_lt h)
  let r := -x / a
  have hr : x+a*r = 0 := by unfold r; field_simp; ring
  have eq (s : ℝ) (hs : ∀ u, taxicab x y a b s ≤ taxicab x y a b u) : s = r := by
    by_contra he
    have hp := mul_pos (sub_pos.mpr h) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he)))
    linarith [estimate x y a b r s hr, hs r]
  rintro ⟨s,t,hne,hs,ht⟩
  exact hne ((eq s hs).trans (eq t ht).symm)

lemma one (x y a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (off : ∀ t : ℝ, ¬ (x+a*t = 0 ∧ y+b*t = 0)) :
    Many (taxicab x y a b) ↔ |a| = |b| := by
  have swap : taxicab x y a b = taxicab y x b a := by
    funext t
    exact add_comm _ _
  constructor
  · intro hm
    rcases lt_trichotomy |a| |b| with h|h|h
    · rw [swap] at hm
      exact (unique h hm).elim
    · exact h
    · exact (unique h hm).elim
  · intro he
    have ha : a ≠ 0 := by intro h; simp [h, eq_comm] at he; tauto
    have hb : b ≠ 0 := by intro h; simp [h] at he; tauto
    have hx : x+a*(-x/a) = 0 := by field_simp; ring
    have hy : y+b*(-y/b) = 0 := by field_simp; ring
    refine ⟨-x/a, -y/b, fun h => off _ ⟨hx,h.symm ▸ hy⟩, ?_, ?_⟩
    · intro u
      simpa [he] using estimate x y a b _ u hx
    · rw [swap]
      intro u
      simpa [he] using estimate y x b a _ u hy

lemma rotated (x y : ℝ) : |x+y| + |x-y| = 2 * max |x| |y| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> grind

/-- The line is (x,y) + t(a,b) in coordinates relative to the target point. -/
theorem certificate (x y a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0)
    (off : ∀ t : ℝ, ¬ (x+a*t = 0 ∧ y+b*t = 0)) :
    (Many (taxicab x y a b) ↔ a = b ∨ a = -b) ∧
    (Many (fun t => max |x+a*t| |y+b*t|) ↔ a = 0 ∨ b = 0) := by
  refine ⟨(one x y a b hab off).trans abs_eq_abs, ?_⟩
  have he (t : ℝ) : taxicab (x+y) (x-y) (a+b) (a-b) t = 2 * max |x+a*t| |y+b*t| := by
    rw [← rotated, taxicab]
    ring_nf
  have hr := one (x+y) (x-y) (a+b) (a-b)
    (by by_contra! h; rcases hab with h'|h' <;> apply h' <;> linarith)
    (by intro t h; apply off t; constructor <;> linarith [h.1,h.2])
  rw [abs_eq_abs] at hr
  unfold Many at *
  simp_rw [he, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)] at hr
  refine hr.trans ?_
  constructor <;> rintro (h|h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

end
end Arche.Lessons.Astra.ClaimsNearest1.Corners
#check intervalIntegral.integral_pos_of_continuousOn_nonneg_on
#check intervalIntegral.integral_pos_of_continuousOn_nonneg_on'
#check intervalIntegral.integral_mono_on
#check Set.Ioo_infinite
#check exists_polynomial_near_of_continuousOn
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check intervalIntegral.sum_integral_adjacent_intervals
#check intervalIntegral.integral_congr_ae
