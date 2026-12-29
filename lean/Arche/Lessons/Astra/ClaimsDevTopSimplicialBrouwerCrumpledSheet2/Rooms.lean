import Arche.Lessons.Simplicial.SpernerChains

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Rooms
open Arche.Lessons.Simplicial.SpernerChains

variable {A : Type}
def tri : List (Fin 3) := [0,1,2]

/-- Orientation of the labels relative to the large triangle, including
the orientation bit of the flag in the subdivision chain. -/
def sign (lab : A → Fin 3) (p : Bool × List A) : ℤ :=
  if p.1 then -coeff tri (p.2.map lab) else coeff tri (p.2.map lab)

def count (lab : A → Fin 3) (k : ℤ) (c : Cells A) :=
  (c.filter fun p => sign lab p == k).length

lemma counts (lab : A → Fin 3) (c : Cells A) :
    count lab 1 c + count lab (-1) c = (full tri c lab).length ∧
    (count lab 1 c : ℤ) - count lab (-1) c = ev c (fun l => coeff tri (l.map lab)) := by
  classical
  induction c with
  | nil => simp [count,full,ev]
  | cons p c ih =>
    have a : |sign lab p| = if (p.2.map lab).Perm tri then 1 else 0 := by
      unfold sign
      split <;> simp only [abs_neg,orientation tri _ (by decide : tri.Nodup)] <;> split <;> simp_all
    have e : ev (p :: c) (fun l => coeff tri (l.map lab)) =
        sign lab p + ev c (fun l => coeff tri (l.map lab)) := rfl
    rw [e]
    unfold count full at ih ⊢
    by_cases h : (p.2.map lab).Perm tri
    · rw [ite_eq_left h] at a
      rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp a with hp|hp <;>
        simp [hp,h] at ih ⊢ <;> omega
    · rw [ite_eq_right h,abs_eq_zero] at a
      simp [a,h] at ih ⊢
      exact ih

theorem certificate (b : List A → A) (r : ℕ) (v : Fin 3 → A) (lab : A → Fin 3)
    (legal : Legal b r v lab tri) (five : (full tri (rooms b r (tri.map v)) lab).length = 5) :
    count lab 1 (rooms b r (tri.map v)) = 3 ∧ count lab (-1) (rooms b r (tri.map v)) = 2 := by
  have h := (signedSperner b r v lab tri (by decide) legal).1
  have eq := counts lab (rooms b r (tri.map v))
  omega

end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Rooms
