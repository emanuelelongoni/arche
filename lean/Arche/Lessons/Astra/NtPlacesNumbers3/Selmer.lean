import Arche.Lessons.Astra.NtPlacesNumbers3.Coordinates
import Arche.Lessons.Astra.NtPlacesNumbers3.Factor
import Arche.Lessons.Astra.NtPlacesNumbers3.Modulo
import Arche.Lessons.Astra.NtPlacesNumbers3.Primitive
import Arche.Lessons.Places.Selmer

namespace Arche.Lessons.Astra.NtPlacesNumbers3.Selmer
noncomputable section
open Arche.Lessons.Astra.NtPlacesNumbers3 Shared
open Arche.Lessons.Astra.NtPlacesNumbers3.Order Arche.Lessons.Astra.NtPlacesNumbers3.Congruence
open Arche.Lessons.Astra.NtPlacesNumbers3.UnitClasses Arche.Lessons.QuadraticForms.Shared

lemma linear (X Y : ℤ) : (X:E) + Y*θ = ⟨X,Y,0⟩ := by
  change Shared.add ⟨X,0,0⟩ (Shared.mul ⟨Y,0,0⟩ θ) = _
  ext <;> simp [Shared.mul,θ,Shared.add]

lemma epsilon : (1:E)-6*θ+3*θ^2 = V := by
  ext <;> decide

/-- Step 3. Pass from equality of principal ideals to equality up
to a unit, then absorb the cube in that unit in the generator. -/
theorem elements {X Y Z : ℤ} (eq : X^3+6*Y^3 = 10*Z^3)
    (co : IsCoprime X Y) (odd : ¬2 ∣ Z) :
    ∃ i : ℕ, i < 3 ∧ ∃ β : E, (X:E)+Y*θ = (1-6*θ+3*θ^2)^i*(2-θ)*(θ-1)*β^3 := by
  obtain ⟨J,a,v,hv,nv⟩ := Factor.ideal eq co odd
  rw [hv,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton] at a
  have b : (⟨X,Y,0⟩ : E) ∈ principal ⟨X,Y,0⟩ := Ideal.subset_span (by simp)
  rw [a,Ideal.mem_span_singleton] at b
  obtain ⟨η,hη⟩ := b
  have e : (N η).natAbs = 1 := by
    have d := congrArg (fun w => (N w).natAbs) hη
    change (N ⟨X,Y,0⟩).natAbs = (N ((2-θ)*(θ-1)*v^3*η)).natAbs at d
    rw [Factor.linearNorm,Factor.linearAbs eq,nm,nm,Modulo.pair,
      show N ⟨-2,3,-1⟩ = 10 by decide,pow_succ v 2,sq v,nm,nm] at d
    simp only [Int.natAbs_mul,nv,show Int.natAbs 10 = 10 from rfl,← sq Z.natAbs,
      ← pow_succ Z.natAbs 2] at d
    have hz : Z ≠ 0 := fun h => odd (h ▸ dvd_zero _)
    apply mul_left_cancel₀ (show 10*Z.natAbs^3 ≠ 0 by positivity)
    rw [mul_one]
    exact d.symm
  obtain ⟨i,hi,ξ,_,eξ⟩ := classes e
  refine ⟨i,hi,ξ*v,?_⟩
  rw [epsilon,linear,hη,eξ]
  ring

theorem second (x y z : ℚ) (eq : x^3+6*y^3 = 10*z^3) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra ht
  obtain ⟨X,Y,Z,e,co,odd⟩ := Primitive.clearDen x y z eq ht
  obtain ⟨i,_,β,f⟩ := elements e co odd
  rw [linear,epsilon] at f
  exact Modulo.impossible co i β f

theorem first (x y z : ℚ) (eq : 3*x^3+4*y^3+5*z^3 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨a,b,c⟩ := second (2*y) x (-z) (by linear_combination 2*eq)
  exact ⟨b,by linarith,by linarith⟩

/-- Both rational assertions and the failure of the local-global
principle for the original homogeneous cubic. -/
theorem certificate :
    (∀ x y z : ℚ, 3*x^3+4*y^3+5*z^3 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ X Y Z : ℚ, X^3+6*Y^3 = 10*Z^3 → X = 0 ∧ Y = 0 ∧ Z = 0) ∧
    (∀ v : Place, ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ 3*x^3+4*y^3+5*z^3 = 0) :=
  ⟨first,second,Arche.Lessons.Places.Selmer.selmer⟩

end
end Arche.Lessons.Astra.NtPlacesNumbers3.Selmer
