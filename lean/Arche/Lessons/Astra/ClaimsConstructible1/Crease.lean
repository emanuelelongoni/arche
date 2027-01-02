import Mathlib

namespace Arche.Lessons.Astra.ClaimsConstructible1.Crease

/-- The midpoint lies on y = t x + m and the displacement is normal to (1,t). -/
def reflects (t m x y u v : ℝ) : Prop :=
  (y + v) / 2 = t * ((x + u) / 2) + m ∧ (u - x) + t * (v - y) = 0

theorem certificate (a b c t : ℝ) :
    (∃ m u v, reflects t m a 1 u (-1) ∧ reflects t m c b (-c) v) ↔
    t^3 + a*t^2 + b*t + c = 0 := by
  constructor
  · rintro ⟨m,u,v,⟨h₁,h₂⟩,h₃,h₄⟩
    linear_combination -t * h₁ - (t^2 / 2) * h₂ + t * h₃ - h₄ / 2
  · intro h
    refine ⟨-t*(a+t), a+2*t, 2*(-t*(a+t))-b, ⟨?_,?_⟩,?_,?_⟩
    · ring
    · ring
    · ring
    · linear_combination -2 * h

end Arche.Lessons.Astra.ClaimsConstructible1.Crease
