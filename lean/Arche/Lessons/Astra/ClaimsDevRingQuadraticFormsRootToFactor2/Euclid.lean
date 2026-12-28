import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Euclid
abbrev R := Zsqrtd (-2)

theorem certificate :
    let s : R := ⟨0,1⟩
    (24^2+2 = 578 ∧ 578 = 34*17) ∧
    (∀ x y : ℕ, (0 < x ∧ 0 < y ∧ x^2 + 2*y^2 = 17 ∧
      (x-y*s : R) ∣ 17 ∧ (x-y*s : R) ∣ 24+s) ↔ x = 3 ∧ y = 2) ∧
    (3+2*s) ∣ 17 ∧ (3-2*s) ∣ 17 ∧
    (24+s)*(3-2*s) = 76-45*s ∧ ¬ (17:R) ∣ (24+s)*(3-2*s) ∧
    ¬ (3+2*s) ∣ 24+s ∧ 24+s = (3-2*s)*(4+3*s) := by
  intro s
  have e : (17:R) = (3+2*s)*(3-2*s) := by decide
  have d : (3-2*s) ∣ 17 := ⟨3+2*s,by rw [mul_comm]; exact e⟩
  have f : 24+s = (3-2*s)*(4+3*s) := by decide
  have no : ¬ (17:R) ∣ (24+s)*(3-2*s) := by
    rintro ⟨⟨x,y⟩,h⟩
    have a := congrArg Zsqrtd.re h
    change (76:ℤ) = 17*x + -2*0*y at a
    omega
  refine ⟨by decide,?_,⟨_,e⟩,d,by decide,no,?_,f⟩
  · intro x y
    constructor
    · rintro ⟨a,b,c,_⟩
      have hx : x ≤ 4 := by nlinarith
      have hy : y ≤ 2 := by nlinarith
      interval_cases x <;> interval_cases y <;> norm_num at *
    · rintro ⟨rfl,rfl⟩
      norm_num
      exact ⟨d,_,f⟩
  · intro h
    apply no
    rw [e]
    exact mul_dvd_mul h dvd_rfl

end Arche.Lessons.Astra.ClaimsDevRingQuadraticFormsRootToFactor2.Euclid
