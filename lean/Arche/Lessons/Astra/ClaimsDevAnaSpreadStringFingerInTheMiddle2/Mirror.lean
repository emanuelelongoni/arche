import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle2.Mirror
open Real Set
noncomputable section

def fold (f : ℝ → ℝ) (y : ℝ) := if y ≤ 1 then f y else -f (2 - y)
def extend (f : ℝ → ℝ) (x : ℝ) := fold f (2 * Int.fract (x/2))

def Reflection (f F : ℝ → ℝ) : Prop :=
  EqOn F f (Icc 0 1) ∧ (∀ x, F (-x) = -F x) ∧ Function.Periodic F 2

lemma reflection {f : ℝ → ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) :
    Reflection f (extend f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold extend fold
    rw [Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      show 2 * (x/2) = x by ring, ite_eq_left hx.2]
  · intro x
    unfold extend
    rw [neg_div]
    by_cases h : Int.fract (x/2) = 0
    · simp [Int.fract_neg_eq_zero.mpr h, h, fold, h0]
    rw [Int.fract_neg h, show 2*(1-Int.fract (x/2)) = 2-2*Int.fract (x/2) by ring]
    generalize 2*Int.fract (x/2) = y
    unfold fold
    rcases lt_trichotomy y 1 with hy|rfl|hy
    · rw [ite_eq_right (by linarith), ite_eq_left hy.le, sub_sub_cancel]
    · norm_num [h1]
    · rw [ite_eq_left (by linarith), ite_eq_right hy.not_ge, neg_neg]
  · intro x
    unfold extend
    rw [show (x+2)/2 = x/2+1 by ring, Int.fract_add_one]

/-- D'Alembert motion at unit speed and zero initial velocity. -/
def motion (F : ℝ → ℝ) (x t : ℝ) := (F (x+t) + F (x-t))/2

lemma half {f F : ℝ → ℝ} (h : Reflection f F) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    motion F x 1 = -f (1-x) := by
  have h' := h.1 (show 1-x ∈ Icc (0:ℝ) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  unfold motion
  rw [show x + 1 = (x-1)+2 by ring, h.2.2, show x-1 = -(1-x) by ring, h.2.1, h']
  ring

def pluck (x : ℝ) := if x ≤ 1/4 then 4*x else (1-x)/(3/4)

theorem middle_point :
    Reflection pluck (extend pluck) ∧
    ∀ F, Reflection pluck F →
      motion F (1/2) (1/5) = 2/3 ∧ motion F (1/2) (1/2) = 0 ∧
      motion F (1/2) 1 = -2/3 ∧ motion F (1/2) 2 = 2/3 := by
  refine ⟨reflection (by norm_num [pluck]) (by norm_num [pluck]), ?_⟩
  intro F h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold motion
    rw [h.1 (show (1/2+1/5:ℝ) ∈ Icc 0 1 by norm_num), h.1 (show (1/2-1/5:ℝ) ∈ Icc 0 1 by norm_num)]
    norm_num [pluck]
  · unfold motion
    rw [h.1 (show (1/2+1/2:ℝ) ∈ Icc 0 1 by norm_num), h.1 (show (1/2-1/2:ℝ) ∈ Icc 0 1 by norm_num)]
    norm_num [pluck]
  · rw [half h (by norm_num)]
    norm_num [pluck]
  · unfold motion
    rw [h.2.2, h.2.2.sub_eq, h.1 (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)]
    norm_num [pluck]

def Back (f F : ℝ → ℝ) (t : ℝ) := ∀ x ∈ Icc (0:ℝ) 1, motion F x t = f x

def tone (x : ℝ) := sin (2*π*x)

private lemma standing (x t : ℝ) : motion tone x t = tone x * cos (2*π*t) := by
  unfold motion tone
  rw [mul_add, mul_sub, sin_add, sin_sub]
  ring

private lemma reject {f : ℝ → ℝ} (hn : f (1/2) ≠ 0) :
    ¬ ∃ F, Reflection f F ∧ Back f F 1 := by
  rintro ⟨F,h,back⟩
  have hm : (1/2:ℝ) ∈ Icc 0 1 := by norm_num
  have e := back _ hm
  rw [half h hm, show (1:ℝ) - 1/2 = 1/2 by ring] at e
  exact hn (by linarith)

theorem same_after_half :
    (¬ ∃ F, Reflection (fun x => sin (π*x)) F ∧ Back (fun x => sin (π*x)) F 1) ∧
    (¬ ∃ F, Reflection (fun x => x*(1-x)) F ∧ Back (fun x => x*(1-x)) F 1) ∧
    Reflection tone tone ∧ IsLeast {t : ℝ | 0 < t ∧ Back tone tone t} 1 ∧
    tone (1/4) ≠ 0 := by
  have amp : tone (1/4) = 1 := by
    unfold tone
    rw [show 2*π*(1/4) = π/2 by ring, sin_pi_div_two]
  refine ⟨reject ?_, reject (by norm_num), ⟨fun _ _ => rfl, ?_, ?_⟩, ⟨⟨zero_lt_one, ?_⟩, ?_⟩,
    amp.trans_ne one_ne_zero⟩
  · rw [show π*(1/2) = π/2 by ring, sin_pi_div_two]
    exact one_ne_zero
  · intro x
    simp [tone]
  · intro x
    unfold tone
    rw [show 2*π*(x+2) = (2*π*x + 2*π) + 2*π by ring, sin_add_two_pi, sin_add_two_pi]
  · intro x _
    rw [standing, mul_one, cos_two_pi, mul_one]
  · rintro t ⟨ht,back⟩
    by_contra! h
    have e := back (1/4) (by norm_num)
    rw [standing, amp, one_mul] at e
    have hp : 0 < 2*π*t := by positivity
    have hl : 2*π*t < 2*π := mul_lt_of_lt_one_right (by positivity) h
    exact hp.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) hl).mp e)

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle2.Mirror
