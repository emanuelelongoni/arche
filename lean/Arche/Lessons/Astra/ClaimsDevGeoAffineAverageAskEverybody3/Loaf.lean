import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody3.Loaf

theorem certificate (x y z : ℚ) :
    (x + y + z = 1 ∧ (y,x,z) = (x,y,z) ↔ ∃ t : ℚ, (x,y,z) = (t,t,1-2*t)) ∧
    (x + y + z = 1 ∧ (y,z,x) = (x,y,z) ↔ (x,y,z) = (1/3,1/3,1/3)) ∧
    (x + y + z = 1 →
      (1/3 : ℚ) • ((x,y,z) + (y,z,x) + (z,x,y)) = (1/3,1/3,1/3)) := by
  simp only [Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨h,e,_⟩
    exact ⟨x,rfl,e,by linarith⟩
  · rintro ⟨t,rfl,rfl,rfl⟩
    exact ⟨by ring,rfl,rfl,trivial⟩
  · rintro ⟨h,e,g,k⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨by norm_num,rfl,rfl,rfl⟩
  · intro h
    ext <;> simp <;> linarith

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody3.Loaf
