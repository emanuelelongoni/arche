import Arche.Lessons.Astra.PhysForce1.Shared

open Set
namespace Arche.Lessons.Astra.PhysForce1.Symmetry
open Shared

variable {m a b H : ℝ} {U x v : ℝ → ℝ}

lemma reflect (p : Shared.Path m U x v) (cu : ContDiff ℝ 2 U) {s : ℝ} (hs : v s = 0)
    (t : ℝ) : x (s+t) = x (s-t) := by
  have f : Shared.Path m U (fun r => x (s+r)) (fun r => v (s+r)) := by
    constructor
    · intro r
      exact ((p.dx _).comp r ((hasDerivAt_id' r).const_add s)).congr_deriv (by simp)
    · intro r
      exact ((p.dv _).comp r ((hasDerivAt_id' r).const_add s)).congr_deriv (by simp)
  have g : Shared.Path m U (fun r => x (s-r)) (fun r => -v (s-r)) := by
    constructor
    · intro r
      exact ((p.dx _).comp r ((hasDerivAt_id' r).const_sub s)).congr_deriv (by simp)
    · intro r
      exact ((p.dv _).comp r ((hasDerivAt_id' r).const_sub s)).neg.congr_deriv (by simp)
  exact congrFun (f.unique cu g (by simp) (by simp [hs])).1 t

theorem period (p : Shared.Path m U x v) (cu : ContDiff ℝ 2 U)
    (x0 : x 0 = a) (v0 : v 0 = 0) (xH : x H = b) (vH : v H = 0)
    (hH : 0 < H) (hab : a < b) (high : ∀ t ∈ Ioo 0 H, a < x t) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} (2*H) := by
  have even (t : ℝ) : x t = x (-t) := by simpa using reflect p cu v0 t
  have mirror (t : ℝ) : x t = x (2*H-t) := by
    convert reflect p cu vH (t-H) using 2 <;> ring
  refine ⟨⟨by linarith,fun t => ?_⟩,?_⟩
  · rw [mirror (t+2*H), show 2*H-(t+2*H) = -t by ring,← even]
  · rintro T ⟨hT,per⟩
    by_contra! h
    have e : x T = a := by simpa [x0] using per 0
    have lt : a < x T := by
      rcases lt_trichotomy T H with l|rfl|g
      · exact high T ⟨hT,l⟩
      · exact xH.symm ▸ hab
      · rw [mirror T]
        exact high _ ⟨by linarith,by linarith⟩
    exact lt.ne e.symm

end Arche.Lessons.Astra.PhysForce1.Symmetry
