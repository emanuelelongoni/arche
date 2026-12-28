import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Tent
open Set

noncomputable def tent (s x : ℝ) := min x s * (1 - max x s)

/-- The two affine pieces have independently chosen slopes and intercepts. -/
def Fits (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
    ∃ a b c d : ℝ, (∀ x ∈ Icc 0 s, f x = a*x + b) ∧
      (∀ x ∈ Icc s 1, f x = c*x + d) ∧ a - c = 1

theorem certificate (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    (∀ x ≤ s, tent s x = x*(1-s)) ∧
    (∀ x ≥ s, tent s x = s*(1-x)) ∧
    Fits s (tent s) ∧
    ∀ f : ℝ → ℝ, Fits s f → EqOn f (tent s) (Icc 0 1) := by
  have left (x : ℝ) (h : x ≤ s) : tent s x = x*(1-s) := by
    rw [tent, min_eq_left h, max_eq_right h]
  have right (x : ℝ) (h : s ≤ x) : tent s x = s*(1-x) := by
    rw [tent, min_eq_right h, max_eq_left h]
  refine ⟨left, right, ⟨?_, ?_, ?_, 1-s, 0, -s, s, ?_, ?_, ?_⟩, ?_⟩
  · unfold tent
    fun_prop
  · rw [left _ hs.le, zero_mul]
  · rw [right _ ht.le, sub_self, mul_zero]
  · intro x hx
    rw [left x hx.2]
    ring
  · intro x hx
    rw [right x hx.1]
    ring
  · ring
  · rintro f ⟨_, h0, h1, a, b, c, d, hl, hr, jump⟩ x hx
    have hb : b = 0 := by simpa [h0] using (hl 0 ⟨le_rfl, hs.le⟩).symm
    have hd : c + d = 0 := by simpa [h1] using (hr 1 ⟨ht.le, le_rfl⟩).symm
    have meet := (hl s ⟨hs.le, le_rfl⟩).symm.trans (hr s ⟨le_rfl, ht.le⟩)
    have ds : d = s := by linarith [congrArg (fun z : ℝ => z*s) jump]
    have cs : c = -s := by linarith
    have aslope : a = 1-s := by linarith
    rcases le_total x s with h | h
    · rw [hl x ⟨hx.1, h⟩, left x h, aslope, hb]
      ring
    · rw [hr x ⟨h, hx.2⟩, right x h, cs, ds]
      ring

end Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Tent
