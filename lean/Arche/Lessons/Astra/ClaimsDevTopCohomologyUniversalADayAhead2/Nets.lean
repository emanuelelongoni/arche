import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Nets
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem ringRoad {R : Type*} [CommRing R] (x : R) :
    (∃ a b c d : R, b-a = 3 ∧ c-b = -5 ∧ d-c = 4 ∧ a-d = x) ↔ x = -2 := by
  constructor
  · rintro ⟨a,b,c,d,h,k,l,rfl⟩
    linear_combination -h-k-l
  · rintro rfl
    exact ⟨0,3,-2,2,by norm_num⟩

/-- Coordinates in increasing order 12, 13, 14, 23, 24, 34. -/
def clocks {R : Type*} [AddCommGroup R] (a b c d e f : R) : Prop :=
  ∃ w x y z : R, a = x-w ∧ b = y-w ∧ c = z-w ∧ d = y-x ∧ e = z-x ∧ f = z-y

theorem trips {R : Type*} [AddCommGroup R] :
    (∀ a b c d e f : R, a+d-b = 0 →
      (clocks a b c d e f ↔ a+e-c = 0 ∧ d+f-e = 0)) ∧
    (∀ p q : R, ∃ a b c d e f : R, a+d-b = 0 ∧ a+e-c = p ∧ d+f-e = q) ∧
    (∀ r : R, clocks r 0 0 (-r) (-r) 0) := by
  refine ⟨?_,fun p q => ⟨0,0,0,0,p,q+p,by simp⟩,fun r => ⟨0,r,0,0,by simp⟩⟩
  intro a b c d e f h
  constructor
  · rintro ⟨w,x,y,z,rfl,rfl,rfl,rfl,rfl,rfl⟩
    constructor <;> abel
  · rintro ⟨i,j⟩
    refine ⟨0,a,b,c,by simp,by simp,by simp,?_,?_,?_⟩
    · rw [← sub_eq_zero.mp h]
      abel
    · rw [← sub_eq_zero.mp i]
      abel
    · rw [← sub_eq_zero.mp h, ← sub_eq_zero.mp i, ← sub_eq_zero.mp j]
      abel

/-- Boundary orientation [234] − [134] + [124] − [123]. -/
theorem tetra {R : Type*} [CommRing R] :
    (∀ a b c d e f : R, (d+f-e) + (c-f-b) + (a+e-c) + (b-d-a) = 0) ∧
    (∀ a b c d e f : R, d+f-e = 2 → c-f-b = 5 → a+e-c = -3 → b-d-a = -4) ∧
    (∃ a b c d e f : R, d+f-e = 2 ∧ c-f-b = 5 ∧ a+e-c = -3 ∧ b-d-a = -4) := by
  refine ⟨fun _ _ _ _ _ _ => by ring, ?_, ⟨0,0,0,4,-3,-5,by norm_num⟩⟩
  intro a b c d e f h k l
  linear_combination -h-k-l

theorem evaluate {A B C : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (d₁ : B →ₗ[ℚ] A) (d₂ : C →ₗ[ℚ] B) (f : B →ₗ[ℚ] ℚ) (g : A →ₗ[ℚ] ℚ)
    (hf : f.comp d₂ = 0) (x y : B) (hx : d₁ x = 0) (fx : f x = 4)
    (fy : f y = -1) (c : C) :
    f ((3:ℚ) • x + (5:ℚ) • y + d₂ c) = 7 ∧ (f + g.comp d₁) x = 4 := by
  have hz : f (d₂ c) = 0 := DFunLike.congr_fun hf c
  norm_num [fx,fy,hz,hx]

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead2.Nets
