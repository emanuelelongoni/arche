import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Wall
open Set
noncomputable def u (F : ℝ → ℝ) (x t : ℝ) := (F (x+t)+F (x-t))/2

variable {F : ℝ → ℝ} (o : ∀ z, F (-z) = -F z) (p : Function.Periodic F 2)
include o p

lemma flip (z : ℝ) : F (2-z) = -F z := by
  rw [show 2-z = -z+2 by ring,p,o]

theorem boundary : (∀ t, u F 0 t = 0 ∧ u F 1 t = 0) ∧
    ∀ x t, u F x (t+1) = -u F (1-x) t := by
  constructor
  · intro t
    unfold u
    rw [zero_add,zero_sub,o,show 1+t = 2-(1-t) by ring,flip o p]
    constructor <;> ring
  intro x t
  unfold u
  rw [show x+(t+1) = 2-(1-x-t) by ring,flip o p,show x-(t+1) = -(1-x+t) by ring,o]
  ring

theorem certificate (L : ∀ z ∈ Icc (0:ℝ) (1/3), F z = 3*z)
    (R : ∀ z ∈ Icc (1/3:ℝ) 1, F z = 3/2*(1-z)) :
    (∀ x t : ℝ, 0 < t → t < 1/3 → 1/3-t < x → x < 1/3+t →
      u F x t = 1 + 3/4*(x-1/3) - 9/4*t) ∧
    (∀ t ∈ Icc (0:ℝ) (1/6), u F (1/2) t = 3/4) ∧
    (∀ t ∈ Icc (1/6:ℝ) (5/6), u F (1/2) t = 3/4 - 9/4*(t-1/6)) ∧
    (∀ t ∈ Icc (5/6:ℝ) (7/6), u F (1/2) t = -3/4) := by
  have A (z : ℝ) (a : -1/3 ≤ z) (b : z ≤ 1/3) : F z = 3*z := by
    rcases le_total 0 z with h|h
    · exact L _ ⟨h,b⟩
    linarith [o z,L (-z) ⟨by linarith,by linarith⟩]
  have B (z : ℝ) (a : 1/3 ≤ z) (b : z ≤ 5/3) : F z = 3/2*(1-z) := by
    rcases le_total z 1 with h|h
    · exact R _ ⟨a,h⟩
    linarith [flip o p z,R (2-z) ⟨by linarith,by linarith⟩]
  refine ⟨?_,?_,?_,?_⟩
  · intro x t ht ht' l r
    rw [u,B _ (by linarith) (by linarith),A _ (by linarith) (by linarith)]
    ring
  · rintro t ⟨l,r⟩
    rw [u,B _ (by linarith) (by linarith),B _ (by linarith) (by linarith)]
    ring
  · rintro t ⟨l,r⟩
    rw [u,B _ (by linarith) (by linarith),A _ (by linarith) (by linarith)]
    ring
  · rintro t ⟨l,r⟩
    have f := o (1/2-t)
    rw [R _ ⟨by linarith,by linarith⟩] at f
    rw [u,B _ (by linarith) (by linarith)]
    linarith
end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Wall
