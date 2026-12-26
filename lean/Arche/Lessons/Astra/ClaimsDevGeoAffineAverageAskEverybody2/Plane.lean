import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Plane

noncomputable def turn (p : ℝ × ℝ) : ℝ × ℝ := (p.2, 6 - p.1)

noncomputable def avg (p : ℝ × ℝ) :=
  (1/4 : ℝ) • (p + turn p + turn (turn p) + turn (turn (turn p)))

theorem four_steps :
    turn (1,0) = (0,5) ∧ turn (0,5) = (5,6) ∧ turn (5,6) = (6,1) ∧
    ((1,0) + (0,5) + (5,6) + (6,1) : ℝ × ℝ) = (12,12) ∧ avg (1,0) = (3,3) ∧
    ∀ p : ℝ × ℝ, turn (turn (turn (turn p))) = p ∧ avg p = (3,3) ∧
      (turn p = p ↔ p = (3,3)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [turn]
  · norm_num [turn]
  · norm_num [turn]
  · ext <;> norm_num
  · ext <;> norm_num [avg,turn]
  rintro ⟨x,y⟩
  refine ⟨?_,?_,?_⟩
  · ext <;> simp [turn]
  · ext <;> simp [avg,turn] <;> ring
  · simp only [turn,Prod.mk.injEq]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def proj (v : ℚ × ℚ) := (v.1,v.1)

def mirror (v : ℚ × ℚ) := (1/2 : ℚ) • (proj v + (proj v.swap).swap)

theorem mirror_projection :
    mirror (4,10) = (7,7) ∧
    ∀ x y : ℚ, proj (x,x) = (x,x) ∧ (proj (x,y).swap).swap = (y,y) ∧
      mirror (x,y) = ((x+y)/2) • ((1,1) : ℚ × ℚ) ∧
      (mirror (x,y) = 0 ↔ x = -y) ∧ (x = -y → y = -x) := by
  constructor
  · ext <;> norm_num [mirror,proj]
  intro x y
  refine ⟨rfl,rfl,?_,?_,fun h => by linarith⟩
  · ext <;> simp [mirror,proj] <;> ring
  · rw [Prod.ext_iff]
    simp [mirror,proj] <;> constructor <;> intro h <;> linarith

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Plane
