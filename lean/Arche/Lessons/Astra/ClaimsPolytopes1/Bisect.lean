import Mathlib

namespace Arche.Lessons.Astra.ClaimsPolytopes1.Bisect
noncomputable section

abbrev P := EuclideanSpace ℝ (Fin 2)

def score (p x : P) : ℝ :=
  2 * (p 0 * x 0 + p 1 * x 1) - ((p 0)^2 + (p 1)^2)

lemma compare (p q x : P) : dist x p ≤ dist x q ↔ score q x ≤ score p x := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
    EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs,score]
  constructor <;> intro e <;> linarith

/-- With the first site as origin, eliminate the first coordinate of any
other site equidistant from both test points. The remaining quadratic
has the origin as a known root, so its other root is unique. -/
private lemma root {X Y U V a b : ℝ} (hX : X ≠ 0) (ne : ¬ (a = 0 ∧ b = 0))
    (ortho : a * X + b * Y = 0) (eq : a^2 + b^2 = 2 * (a * U + b * V)) :
    (X^2 + Y^2) * b = 2 * X * (X * V - Y * U) := by
  have hb : b ≠ 0 := by
    intro e
    rw [e,zero_mul,add_zero] at ortho
    exact ne ⟨(mul_eq_zero.mp ortho).resolve_right hX,e⟩
  apply mul_left_cancel₀ hb
  linear_combination X^2 * eq + (2 * U * X - a * X + b * Y) * ortho

private lemma unique {X Y U V a b c d : ℝ} (hX : X ≠ 0)
    (ne : ¬ (a = 0 ∧ b = 0)) (ne' : ¬ (c = 0 ∧ d = 0))
    (ortho : a * X + b * Y = 0) (eq : a^2 + b^2 = 2 * (a * U + b * V))
    (ortho' : c * X + d * Y = 0) (eq' : c^2 + d^2 = 2 * (c * U + d * V)) :
    a = c ∧ b = d := by
  have pos : 0 < X^2 + Y^2 := by positivity
  have bd := mul_left_cancel₀ pos.ne' ((root hX ne ortho eq).trans (root hX ne' ortho' eq').symm)
  rw [bd] at ortho
  exact ⟨mul_right_cancel₀ hX (add_right_cancel (ortho.trans ortho'.symm)),bd⟩

lemma triple {p q r x y : P} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hx : x ≠ y)
    (a : score p x = score q x) (b : score p y = score q y)
    (c : score p x = score r x) (d : score p y = score r y) : False := by
  have ext {u v : P} (e : u 0 = v 0) (f : u 1 = v 1) : u = v := by
    ext i
    fin_cases i
    · exact e
    exact f
  have eqs (z : P) (hz : score p x = score z x) (hz' : score p y = score z y) :
      (z 0 - p 0) * (x 0 - y 0) + (z 1 - p 1) * (x 1 - y 1) = 0 ∧
      (z 0 - p 0)^2 + (z 1 - p 1)^2 =
      2 * ((z 0 - p 0) * (x 0 - p 0) + (z 1 - p 1) * (x 1 - p 1)) := by
    unfold score at hz hz'
    constructor
    · linear_combination (hz' - hz) / 2
    linear_combination hz
  have ne (z : P) (hz : p ≠ z) : ¬ (z 0 - p 0 = 0 ∧ z 1 - p 1 = 0) :=
    fun e => hz (ext (sub_eq_zero.mp e.1).symm (sub_eq_zero.mp e.2).symm)
  obtain ⟨oq,eq⟩ := eqs q a b
  obtain ⟨or',er⟩ := eqs r c d
  by_cases h : x 0 - y 0 = 0
  · have h' : x 1 - y 1 ≠ 0 :=
      fun e => hx (ext (sub_eq_zero.mp h) (sub_eq_zero.mp e))
    rw [add_comm] at oq or'
    rw [add_comm,mul_add,add_comm _ (2 * _),← mul_add] at eq er
    obtain ⟨e,f⟩ := unique h' (mt And.symm (ne q hpq)) (mt And.symm (ne r hpr)) oq eq or' er
    exact hqr (ext (sub_right_inj.mp f) (sub_right_inj.mp e))
  obtain ⟨e,f⟩ := unique h (ne q hpq) (ne r hpr) oq eq or' er
  exact hqr (ext (sub_right_inj.mp e) (sub_right_inj.mp f))

end
end Arche.Lessons.Astra.ClaimsPolytopes1.Bisect
