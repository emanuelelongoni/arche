import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearRings

open Matrix 
noncomputable section

def modTwo : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![3,2,1;2,3,1;1,2,3]

theorem singular : modTwo 0 = modTwo 2 ∧ modTwo.det = 0 ∧ ¬ IsUnit modTwo := by
  have eq : modTwo 0 = modTwo 2 := by ext i; fin_cases i <;> decide
  have h := det_zero_of_row_eq (M := modTwo) (show (0:Fin 3) ≠ 2 by decide) eq
  exact ⟨eq,h,by rw [isUnit_iff_isUnit_det,h]; simp⟩

abbrev R := ZMod 12

def totals (p : ℤ × ℤ × ℤ) : R × R × R :=
  let (x,y,z) := p
  (↑(3*x+2*y+z), ↑(2*x+3*y+z), ↑(x+2*y+3*z))

def param (p : R × R) : R × R × R := (p.1,p.2,7*p.1-4*p.2)

theorem attainable : Set.range totals = Set.range param := by
  ext ⟨a,b,c⟩
  constructor
  · rintro ⟨⟨x,y,z⟩,h⟩
    rw [← h]
    refine ⟨((totals (x,y,z)).1, (totals (x,y,z)).2.1), ?_⟩
    simp [param,totals]
    have h12 : (12:R) = 0 := by decide
    linear_combination (x:R) * h12
  · rintro ⟨⟨u,v⟩,h⟩
    rw [← h]
    refine ⟨(0,(v.val:ℤ)-u.val,3*(u.val:ℤ)-2*v.val),?_⟩
    simp [totals,param]
    constructor
    · ring
    constructor <;> ring

theorem count : Nat.card (Set.range totals) = 144 ∧ Nat.card (R × R × R) = 12^3 := by
  have inj : Function.Injective param := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [param] at h
    exact Prod.ext h.1 h.2.1
  rw [attainable, ← Nat.card_congr (Equiv.ofInjective param inj)]
  norm_num [Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]

theorem polynomial (K : Type*) [Field K] :
    Function.Injective (fun f : Polynomial K => Polynomial.X * f) ∧
    ¬ Function.Surjective (fun f : Polynomial K => Polynomial.X * f) := by
  refine ⟨fun _ _ h => mul_left_cancel₀ Polynomial.X_ne_zero h, ?_⟩
  intro h
  obtain ⟨f,hf⟩ := h 1
  have eq := congrArg (Polynomial.eval (0:K)) hf
  simp at eq

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearRings
