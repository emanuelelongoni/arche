import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCatProductsComparisonKnownByArrows1.Sets

universe u
variable {X Y P Q : Type*}

/-- Test the universal property on a singleton to obtain the element
with prescribed answers, including uniqueness. -/
lemma element (p : P → X) (q : P → Y)
    (h : ∀ (S : Type u) (a : S → X) (b : S → Y),
      ∃! f : S → P, ∀ s, p (f s) = a s ∧ q (f s) = b s) (x : X) (y : Y) :
    ∃! z, p z = x ∧ q z = y := by
  obtain ⟨f,hf,uniq⟩ := h PUnit (fun _ => x) (fun _ => y)
  exact ⟨f PUnit.unit,hf _,fun z hz => congrFun (uniq (fun _ => z) (fun _ => hz)) PUnit.unit⟩

theorem certificate (p : P → X) (q : P → Y) (p' : Q → X) (q' : Q → Y)
    (hp : ∀ (S : Type u) (a : S → X) (b : S → Y),
      ∃! f : S → P, ∀ s, p (f s) = a s ∧ q (f s) = b s)
    (hq : ∀ (S : Type u) (a : S → X) (b : S → Y),
      ∃! f : S → Q, ∀ s, p' (f s) = a s ∧ q' (f s) = b s) :
    ∃ (f : P → Q) (g : Q → P),
      (∀ z, p' (f z) = p z ∧ q' (f z) = q z) ∧
      (∀ w, p (g w) = p' w ∧ q (g w) = q' w) ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f := by
  choose f hf using fun z => (element p' q' hq (p z) (q z)).exists
  choose g hg using fun w => (element p q hp (p' w) (q' w)).exists
  refine ⟨f,g,hf,hg,fun z => ?_,fun w => ?_⟩
  · exact (element p q hp (p z) (q z)).unique
      ⟨(hg (f z)).1.trans (hf z).1, (hg (f z)).2.trans (hf z).2⟩ ⟨rfl,rfl⟩
  · exact (element p' q' hq (p' w) (q' w)).unique
      ⟨(hf (g w)).1.trans (hg w).1, (hf (g w)).2.trans (hg w).2⟩ ⟨rfl,rfl⟩

end Arche.Lessons.Astra.ClaimsDevCatProductsComparisonKnownByArrows1.Sets
