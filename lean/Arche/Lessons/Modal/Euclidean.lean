import Arche.Lessons.Modal.Correspondence

/-! The property of a frame that belongs to `◇p → □◇p`, and equivalence relations. -/

namespace Arche.Lessons.Modal.Euclidean
open Basic Fm

variable {α : Type*} {W : Type*} (R : W → W → Prop) (p : α)

/-- Step 1. The valuation is `V(p) = {v}`. -/
lemma property : Valid R (imp (dia (var p)) (box (dia (var p)))) ↔
    ∀ w u v, R w u → R w v → R u v := by
  constructor
  · intro h w u v r s
    let V : α → Set W := fun _ => {v}
    have t : Truth R V w (dia (var p)) := (truth_dia R V w _).mpr ⟨v, s, rfl⟩
    obtain ⟨x, k, e⟩ := (truth_dia R V u _).mp (h V w t u r)
    obtain rfl : x = v := e
    exact k
  · intro h V w t u r
    obtain ⟨v, s, k⟩ := (truth_dia R V w _).mp t
    exact (truth_dia R V u _).mpr ⟨v, h w u v r s, k⟩

/-- Step 2. -/
lemma with_reflexive : ((∀ w, R w w) ∧ ∀ w u v, R w u → R w v → R u v) ↔ Equivalence R := by
  constructor
  · rintro ⟨rf, eu⟩
    have sy : ∀ {w u}, R w u → R u w := fun {w u} r => eu w u w r (rf w)
    exact ⟨rf, sy, fun {w u v} r s => eu u w v (sy r) s⟩
  · intro h
    exact ⟨h.refl, fun w u v r s => h.trans (h.symm r) s⟩

/-- `x.logic.modal.euclidean.solution`, both parts. -/
theorem euclidean :
    (Valid R (imp (dia (var p)) (box (dia (var p)))) ↔ ∀ w u v, R w u → R w v → R u v) ∧
    ((Valid R (imp (box (var p)) (var p)) ∧ Valid R (imp (dia (var p)) (box (dia (var p))))) ↔
      Equivalence R) := by
  refine ⟨property R p, ?_⟩
  rw [property R p, ← with_reflexive]
  exact and_congr_left' (Correspondence.correspondence R p).1

end Arche.Lessons.Modal.Euclidean
