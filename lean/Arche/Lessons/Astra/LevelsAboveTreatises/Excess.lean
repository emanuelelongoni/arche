import Arche.Lessons.Surfaces.Girard
namespace Arche.Lessons.Astra.LevelsAboveTreatises.Excess
open Real Arche.Lessons.Surfaces.Shared Arche.Lessons.Surfaces.Sphere Arche.Lessons.Surfaces.Girard

def count (p q r : ℤ) := q*r+p*r+p*q-p*q*r

theorem certificate :
    (List.map (count 2 3) [3,4,5,6,7] = [3,2,1,0,-1]) ∧
    (∀ p q r : ℤ, 0 < p → 0 < q → 0 < r →
      (p:ℝ)*q*r*(1/(p:ℝ)+1/(q:ℝ)+1/(r:ℝ)-1) = count p q r) ∧
    (∀ (a b c : Vec) (p q r : ℕ), LinearIndependent ℝ ![a,b,c] →
      ang a b c = π/p → ang b c a = π/q → ang c a b = π/r →
      area 1 (triangle 1 a b c) = π*(1/(p:ℝ)+1/(q:ℝ)+1/(r:ℝ)-1)) ∧
    π*(1/2+1/3+1/5-1) = π/30 ∧ 120*(π/30) = 4*π := by
  refine ⟨by decide,?_,?_,by ring,by ring⟩
  · intro p q r hp hq hr
    unfold count
    push_cast
    field_simp
    <;> ring
  · intro a b c p q r h ha hb hc
    rw [(girard zero_lt_one h).2.2.2.2.2.2,ha,hb,hc]
    ring
end Arche.Lessons.Astra.LevelsAboveTreatises.Excess

