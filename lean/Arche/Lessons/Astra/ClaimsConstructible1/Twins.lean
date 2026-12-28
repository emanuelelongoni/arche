import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsConstructible1.Twins

open Polynomial Real

/-- The same two coefficients work at both inputs: changing the sign of
the radical commutes with evaluation of any polynomial over F. -/
lemma simultaneous (F : Subfield ℝ) (d p q : F) (hd : 0 < (d : ℝ)) (P : F[X]) :
    ∃ a b : F, aeval (p + q * √(d : ℝ)) P = (a : ℝ) + b * √(d : ℝ) ∧
      aeval ((p : ℝ) - q * √(d : ℝ)) P = (a : ℝ) - b * √(d : ℝ) := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨c,0,by simp; rfl⟩
  | add P Q hP hQ =>
    obtain ⟨a,b,u,v⟩ := hP
    obtain ⟨s,t,r,w⟩ := hQ
    exact ⟨a+s,b+t,by simp [u,v,r,w]; constructor <;> ring⟩
  | monomial n c ih =>
    obtain ⟨a,b,u,v⟩ := ih
    refine ⟨a*p + b*q*d,a*q+b*p,?_⟩
    rw [pow_succ,← mul_assoc, map_mul, u, map_mul, v, aeval_X, aeval_X]
    push_cast
    constructor <;> linear_combination (b : ℝ) * q * Real.sq_sqrt hd.le

lemma outside {F : Subfield ℝ} (d : F) (hd : 0 < (d : ℝ)) (ns : ¬ IsSquare d) :
    √(d : ℝ) ∉ F := by
  intro h
  apply ns
  refine ⟨⟨_,h⟩, Subtype.ext ?_⟩
  exact (Real.mul_self_sqrt hd.le).symm

/-- Equations cannot tell twins apart. -/
theorem twins (F : Subfield ℝ) (d p q : F) (hd : 0 < (d : ℝ)) (ns : ¬ IsSquare d)
    (P : F[X]) (root : aeval ((p : ℝ) + q * √(d : ℝ)) P = 0) :
    aeval ((p : ℝ) - q * √(d : ℝ)) P = 0 := by
  obtain ⟨a,b,u,v⟩ := simultaneous F d p q hd P
  rw [root] at u
  have hb : (b : ℝ) = 0 := by
    by_contra hn
    have e : √(d : ℝ) = -(a : ℝ) / b := (eq_div_iff hn).mpr (by linarith)
    exact outside d hd ns (e.symm ▸ F.div_mem (F.neg_mem a.property) b.property)
  rw [hb,zero_mul,add_zero] at u
  rw [v,hb,zero_mul,sub_zero,u.symm]

end Arche.Lessons.Astra.ClaimsConstructible1.Twins
