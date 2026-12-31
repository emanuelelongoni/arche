import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Triangle
noncomputable section

abbrev Point := ℝ × ℝ

def area (p q r : Point) :=
  |(q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)| / 2

def circle (p : Point) := p.1^2 + p.2^2 = 1

def ellipse (a b : ℝ) (p : Point) := (p.1/a)^2 + (p.2/b)^2 = 1

def stretch (a b : ℝ) (p : Point) : Point := (a*p.1,b*p.2)

lemma scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q r : Point) :
    area (stretch a b p) (stretch a b q) (stretch a b r) = a*b*area p q r := by
  unfold area stretch
  dsimp only
  rw [show (a*q.1-a*p.1)*(b*r.2-b*p.2) - (b*q.2-b*p.2)*(a*r.1-a*p.1) =
    a*b*((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)) by ring,
    abs_mul,abs_of_pos (mul_pos ha hb)]
  ring

/-- The rotations by ±120 degrees give the other two vertices. -/
lemma through (p : Point) (hp : circle p) :
    ∃ q r : Point, circle q ∧ circle r ∧ area p q r = 3*Real.sqrt 3/4 := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold circle at hp
  refine ⟨((-p.1-s*p.2)/2,(s*p.1-p.2)/2),((-p.1+s*p.2)/2,(-s*p.1-p.2)/2),?_,?_,?_⟩
  · unfold circle
    dsimp only
    linear_combination hp + (p.1^2+p.2^2)/4 * hs
  · unfold circle
    dsimp only
    linear_combination hp + (p.1^2+p.2^2)/4 * hs
  · unfold area
    dsimp only
    have e : ((-p.1-s*p.2)/2-p.1)*((-s*p.1-p.2)/2-p.2) -
        ((s*p.1-p.2)/2-p.2)*((-p.1+s*p.2)/2-p.1) = 3*s/2 := by
      linear_combination (3*s/2)*hp
    rw [e,abs_of_nonneg (by unfold s; positivity)]
    unfold s
    ring

theorem certificate (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (bound : ∀ p q r : Point, circle p → circle q → circle r → area p q r ≤ 3*Real.sqrt 3/4) :
    (∀ p q r : Point, ellipse a b p → ellipse a b q → ellipse a b r →
      area p q r ≤ 3*Real.sqrt 3*a*b/4) ∧
    (∀ p : Point, ellipse a b p → ∃ q r : Point, ellipse a b q ∧ ellipse a b r ∧
      area p q r = 3*Real.sqrt 3*a*b/4) := by
  have pull (p : Point) (hp : ellipse a b p) : ∃ u, circle u ∧ stretch a b u = p :=
    ⟨(p.1/a,p.2/b),hp,by apply Prod.ext <;> dsimp [stretch] <;> field_simp⟩
  have push (u : Point) (hu : circle u) : ellipse a b (stretch a b u) := by
    simpa [circle,ellipse,stretch,ha.ne',hb.ne'] using hu
  constructor
  · intro p q r hp hq hr
    obtain ⟨u,hu,rfl⟩ := pull p hp
    obtain ⟨v,hv,rfl⟩ := pull q hq
    obtain ⟨w,hw,rfl⟩ := pull r hr
    rw [scale ha hb]
    linarith [mul_le_mul_of_nonneg_left (bound u v w hu hv hw) (mul_pos ha hb).le]
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := pull p hp
    obtain ⟨v,w,hv,hw,e⟩ := through u hu
    exact ⟨_,_,push v hv,push w hw,by rw [scale ha hb,e]; ring⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Triangle
