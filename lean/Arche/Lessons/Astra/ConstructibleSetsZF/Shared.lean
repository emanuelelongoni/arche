import Arche.Lessons.ModelsOfSetTheory.Reflection
import Arche.Lessons.ModelsOfSetTheory.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Shared
noncomputable section

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory.Reflection
open Arche.Lessons.ModelsOfSetTheory
universe u

def Defined (A x : ZFSet.{u}) : Prop :=
  x ⊆ A ∧ Dfb Set.univ (fun v : Fin 1 → A => (v 0).1 ∈ x)

structure Tower (W : Ordinal.{u} → ZFSet.{u}) : Prop where
  zero : W 0 = ∅
  next : ∀ α x, x ∈ W (α + 1) ↔ Defined (W α) x
  cont : ∀ l, Order.IsSuccLimit l → ∀ x, x ∈ W l ↔ ∃ α < l, x ∈ W α
  tr : ∀ α, (W α).IsTransitive
  mono : Monotone W
  self : ∀ α, W α ∈ W (α + 1)
  ne : Nonempty (Cls W)


end
end Arche.Lessons.Astra.ConstructibleSetsZF.Shared
