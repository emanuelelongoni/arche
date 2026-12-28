import Arche.Lessons.UniversalAlgebra.Free
import Arche.Developments.StrokesAndDigits.Claim1

namespace Arche.Lessons.Astra.ClaimsDevLogicObjectsUnivalenceStrokesAndDigits1.Equations

open Arche.Lessons.UniversalAlgebra.Free Arche.Developments.StrokesAndDigits.Claim1

universe u v w

/-- One symbol with two ordered argument positions. -/
def binary : Signature := ⟨Unit, fun _ => 2⟩

def algebra {A : Type u} (m : A → A → A) : Alg binary :=
  ⟨A, fun _ a => m (a (0 : Fin 2)) (a (1 : Fin 2))⟩

def eval {A : Type u} {X : Type w} (m : A → A → A) (a : X → A) : Term binary X → A :=
  value (A := algebra m) a

example (a : Fin 2 → ℕ) :
    eval Nat.sub a (.app () (fun i => .var i)) = a 0 - a 1 := rfl

/-- m8. First fix the values of the letters, then quantify over all valuations. -/
theorem certificate {A : Type u} {B : Type v} {X : Type w}
    (f : A → B) (hf : Function.Bijective f)
    (m : A → A → A) (m' : B → B → B) (h : Carried f m m')
    (s t : Term binary X) :
    (∀ a : X → A, eval m a s = eval m a t ↔ eval m' (f ∘ a) s = eval m' (f ∘ a) t) ∧
    ((∀ a : X → A, eval m a s = eval m a t) ↔
      ∀ b : X → B, eval m' b s = eval m' b t) := by
  let g : Hom (algebra m) (algebra m') := ⟨f, fun _ a => (h (a (0 : Fin 2)) (a (1 : Fin 2))).symm⟩
  have carry (a : X → A) (r : Term binary X) :
      f (eval m a r) = eval m' (f ∘ a) r := g.map_value a r
  have pointwise (a : X → A) :
      eval m a s = eval m a t ↔ eval m' (f ∘ a) s = eval m' (f ∘ a) t := by
    rw [← carry, ← carry, hf.1.eq_iff]
  refine ⟨pointwise, ?_, fun law a => (pointwise a).mpr (law _)⟩
  intro law b
  choose a ha using fun i => hf.2 (b i)
  rw [← show f ∘ a = b from funext ha]
  exact (pointwise a).mp (law a)

end Arche.Lessons.Astra.ClaimsDevLogicObjectsUnivalenceStrokesAndDigits1.Equations
