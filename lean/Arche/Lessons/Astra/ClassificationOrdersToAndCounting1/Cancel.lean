import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Shared
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Count
import Arche.Lessons.GroupProofs.ProductsDirect1.CancellationFactors
import Mathlib
namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cancel
open Shared
open Arche.Lessons.GroupProofs.ProductsDirect1.CancellationFactors
universe u v

lemma first : Shared.Cancel.{u,v} := by
  intro G H _ _ _ _ m hm e
  have : NeZero m := ⟨by omega⟩
  exact cancellation_by_factors.1 G H (C m) (C m) ⟨e⟩ ⟨MulEquiv.refl _⟩

lemma second : Shared.Cancel.{u,v} := by
  intro G H _ _ _ _ m hm e
  have : NeZero m := ⟨by omega⟩
  exact Count.cancel e

theorem cancellation : Statement.{u,v} := ⟨first, counts first⟩
theorem homomorphisms : Statement.{u,v} := ⟨second, counts second⟩
end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cancel
