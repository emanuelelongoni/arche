import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! The substitution of ana.integral.weierstrass, used by two of its proofs. -/

namespace Arche.Lessons.SecondProofs.Shared
open Set Polynomial

/-- The statement of ana.integral.weierstrass on the interval [a,b]. -/
def Approximable (a b : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) → ∀ ε : ℝ, 0 < ε →
    ∃ p : ℝ[X], ∀ x ∈ Icc a b, |f x - p.eval x| ≤ ε

/-- The substitution x ↦ a+(b-a)x carries the statement from [0,1] to [a,b]. -/
theorem transport (H : Approximable 0 1) {a b : ℝ} (hab : a < b) : Approximable a b := by
  intro f hf ε he
  have hd := sub_pos.mpr hab
  obtain ⟨p,hp⟩ := H (fun t => f (a+(b-a)*t)) (hf.comp (by fun_prop) (by
    intro t ht
    constructor <;> nlinarith [ht.1,ht.2])) ε he
  refine ⟨p.comp ((X - C a) * C (b-a)⁻¹), fun x hx => ?_⟩
  have ht : (x-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le, (div_le_one hd).mpr (by linarith [hx.2])⟩
  have eq : a+(b-a)*((x-a)/(b-a)) = x := by field_simp; ring
  have h := hp _ ht
  simp only [eq] at h
  simpa only [eval_comp, eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv] using h

end Arche.Lessons.SecondProofs.Shared
