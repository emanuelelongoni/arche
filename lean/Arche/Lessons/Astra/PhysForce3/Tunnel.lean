import Arche.Lessons.Astra.PhysForce3.Projection
import Arche.Lessons.Astra.PhysForce3.Motion
import Arche.Lessons.Astra.PhysForce3.Numbers

namespace Arche.Lessons.Astra.PhysForce3.Tunnel
open Real Motion Projection
open scoped RealInnerProductSpace

theorem tunnel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E) (R g : ℝ) (hr : 0 < R) (hg : 0 < g)
    (ha : ‖A‖ = R) (hb : ‖B‖ = R) (hne : A ≠ B) :
    (∃ (M u : E) (l : ℝ), ‖u‖ = 1 ∧ 0 < l ∧ M + l • u = A ∧ M - l • u = B ∧
      ⟪M,u⟫ = 0 ∧ (M = 0 ↔ l = R) ∧
      (∀ x : ℝ, ⟪gravity g R (M + x • u),u⟫ = -(g/R)*x) ∧
      let w := √(g/R)
      let T := π * √(R/g)
      let X := fun t => l * cos (w*t)
      let V := fun t => -(l*w) * sin (w*t)
      trajectory (g/R) l X V ∧
      (∀ x v, trajectory (g/R) l x v → x = X ∧ v = V) ∧
      0 < T ∧ X T = -l ∧ (∀ t, 0 ≤ t → t < T → -l < X t) ∧
      (∀ t, ‖M + X t • u‖ ≤ R ∧ |V t| ≤ l*w) ∧
      X (T/2) = 0 ∧ |V (T/2)| = l*w ∧ (M = 0 → l*w = √(g*R))) ∧
    (let r : ℝ := 6371 * 1000
     let a : ℝ := 9.81
     |√(r/a) - 806| < 1/2 ∧ |π * √(r/a) - 2532| < 1/2 ∧
     |π * √(r/a) / 60 - 42| < 1/2 ∧ |√(a*r) - 7906| < 1/2 ∧
     |√(a*r) / 1000 - 7.9| < 0.05) := by
  obtain ⟨M,u,l,hu,hl,e,f⟩ := endpoints A B hne
  obtain ⟨ort,_,_,diam,inside,tang,_,_⟩ := chord M u l R g hu hl (e ▸ ha) (f ▸ hb)
  obtain ⟨sol,uniq,pos,arr,first,bound,mid,peak,speed⟩ := motion R g l hr hg hl
  exact ⟨⟨M,u,l,hu,hl,e,f,ort,diam,tang,sol,uniq,pos,arr,first,
    fun t => ⟨(inside _).mpr (bound t).1,(bound t).2⟩,mid,peak,
    fun h => by rw [diam.mp h]; exact speed⟩,Numbers.estimates⟩

end Arche.Lessons.Astra.PhysForce3.Tunnel
