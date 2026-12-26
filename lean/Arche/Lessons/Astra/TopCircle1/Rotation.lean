import Arche.Lessons.Astra.TopCircle1.Shared
import Arche.Lessons.CircleMaps.Continuity

namespace Arche.Lessons.Astra.TopCircle1.Rotation

open Arche.Lessons.CircleMaps
open Arche.Lessons.CircleMaps.Shared

/-- Step 1. Use the identity for equal angles and reflection for opposite angles. -/
theorem conjugate (a b : ℝ) (h : (∃ m : ℤ, a - b = m) ∨ (∃ m : ℤ, a + b = m)) :
    ∃ φ : UnitAddCircle ≃ₜ UnitAddCircle,
      ∀ x : UnitAddCircle, φ (x + a) = φ x + b := by
  rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
  · have e : (b : UnitAddCircle) = a := coe_eq.mpr ⟨m, by linarith⟩
    exact ⟨Homeomorph.refl _, fun x => congrArg (x + ·) e.symm⟩
  · have e : ((-a : ℝ) : UnitAddCircle) = b := coe_eq.mpr ⟨m, by linarith⟩
    rw [AddCircle.coe_neg] at e
    refine ⟨Homeomorph.neg _, fun x => ?_⟩
    change -(x + (a : UnitAddCircle)) = -x + b
    rw [← e, neg_add]

/-- Step 3. Uniqueness up to a constant integer makes the translations
semiconjugate on the line. Apply part (e) of rotation number continuity. -/
theorem increasing (a b : ℝ) (H : Lift)
    (h : ∀ x : ℝ, (H (x+a) : UnitAddCircle) = (H x : UnitAddCircle) + b) :
    ∃ m : ℤ, a - b = m := by
  obtain ⟨m, hm⟩ := lift_unique (F := Lift.shift b * H) (G := H * Lift.shift a)
    (circle_ind fun x => by
      change ((H x + b : ℝ) : UnitAddCircle) = (H (x+a) : UnitAddCircle)
      rw [AddCircle.coe_add, h])
  have eq := Continuity.change (F := Lift.shift a) (G := Lift.shift (b+m))
    H.strictMono.monotone H.map_add_one (fun x => by
      simpa only [Lift.mul_apply, Lift.shift_apply, add_assoc] using hm x)
  rw [Lift.rho_shift, Lift.rho_shift] at eq
  exact ⟨m, by linarith⟩

theorem which_rotation
    (a b : ℝ) :
    (∃ φ : UnitAddCircle ≃ₜ UnitAddCircle, ∀ x : UnitAddCircle, φ (x + a) = φ x + b) ↔
      (∃ m : ℤ, a - b = m) ∨ (∃ m : ℤ, a + b = m) := by
  refine ⟨?_, conjugate a b⟩
  rintro ⟨φ,hφ⟩
  obtain ⟨H, e, d⟩ := Arche.Lessons.Astra.TopCircle1.Shared.lift φ
  have eq (x : ℝ) : (H (x+a) : UnitAddCircle) = (H x : UnitAddCircle) + b := by
    rw [e, e, AddCircle.coe_add, hφ]
  rcases d with ⟨m,p⟩ | ⟨m,p⟩
  · exact Or.inl (increasing a b (Lift.of H H.continuous m p) eq)
  · let K := Lift.of (fun x => -H x) H.continuous.neg
      (fun _ _ h => neg_lt_neg (m h)) (fun x => by rw [p]; ring)
    right
    rw [← sub_neg_eq_add]
    apply increasing a (-b) K
    intro x
    change ((-H (x+a) : ℝ) : UnitAddCircle) = ((-H x : ℝ) : UnitAddCircle) + ((-b : ℝ) : UnitAddCircle)
    simp only [AddCircle.coe_neg, eq, neg_add]

end Arche.Lessons.Astra.TopCircle1.Rotation
