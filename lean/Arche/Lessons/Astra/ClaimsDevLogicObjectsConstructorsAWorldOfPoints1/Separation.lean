import Init

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevLogicObjectsConstructorsAWorldOfPoints1.Separation

universe u

/-- A point at m, empty on either side. -/
def fibre : Nat → Nat → Type
  | 0, 0 => Unit
  | 0, _ + 1 => Empty
  | _ + 1, 0 => Empty
  | m + 1, n + 1 => fibre m n

def point : (m : Nat) → fibre m m
  | 0 => ()
  | m + 1 => point m

def off : (m n : Nat) → m ≠ n → fibre m n → Empty
  | 0, 0, h, _ => False.elim (h rfl)
  | 0, _ + 1, _, x => x
  | _ + 1, 0, _, x => x
  | m + 1, n + 1, h, x => off m n (fun p => h (congrArg Nat.succ p)) x

def refute {m n : Nat} (F : Nat → Type u) (x : F m) (absent : F n → Empty) :
    ((m = n) → Empty) × ((n = m) → Empty) :=
  ⟨fun p => absent (p ▸ x), fun p => absent (p.symm ▸ x)⟩

theorem certificate (m n : Nat) :
    (m ≠ n → ∃ F : Nat → Type, Nonempty (F m) ∧ (F n → False)) ∧
    (∀ F : Nat → Type u, Nonempty (F m) → (F n → False) →
      Nonempty (((m = n) → Empty) × ((n = m) → Empty))) := by
  constructor
  · intro h
    exact ⟨fibre m, ⟨point m⟩, fun x => (off m n h x).elim⟩
  · intro F hx hn
    obtain ⟨x⟩ := hx
    exact ⟨refute F x (fun y => False.elim (hn y))⟩

example : fibre 2 2 := ()
example : fibre 2 1 → Empty := fun x => x

end Arche.Lessons.Astra.ClaimsDevLogicObjectsConstructorsAWorldOfPoints1.Separation
