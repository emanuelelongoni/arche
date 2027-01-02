import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Reduction
import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Glue
import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Valence
import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Gates
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Classification
open Shared
open scoped unitInterval

open Display Reduction

/-- Degree-two vertices have been suppressed, except for the basepoint
used to present a whole circle component. -/
def Reduced (G : Graph) : Prop :=
  ∀ d : Dart G, degree G (tag G d) = 2 → (G.get d.1).1 = (G.get d.1).2

def Agree (G H : Graph) : Prop :=
  ∃ L : Graph, Reduced L ∧ Nonempty (Reduces G L) ∧ Nonempty (Reduces H L)

lemma normal (k : Kind) : Reduced (model k) := by
  unfold Reduced
  cases k <;> decide

set_option maxHeartbeats 3000000 in
lemma distinguish (k j : Kind) (empty : (model k).length = 0 ↔ (model j).length = 0)
    (one : count (model k) 1 = count (model j) 1)
    (three : count (model k) 3 = count (model j) 3) :
    k = j ∨ (k = .rod ∧ j = .apart) ∨ (k = .apart ∧ j = .rod) := by
  revert empty one three
  cases k <;> cases j <;> decide

lemma noEdge {X : Type} [TopologicalSpace X] {G : Graph} (a : Atlas X G) :
    G.length = 0 ↔ IsEmpty X := by
  constructor
  · intro e
    refine ⟨fun x => ?_⟩
    obtain ⟨i,_⟩ := a.onto x
    have h : i.val < G.length := i.isLt
    omega
  · intro h
    by_contra hne
    exact isEmptyElim (a.arc ⟨0,Nat.pos_of_ne_zero hne⟩ 0)

lemma unique {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {k j : Kind} (a : Atlas X (model k)) (b : Atlas Y (model j)) (e : X ≃ₜ Y) :
    k = j := by
  have emp : IsEmpty X ↔ IsEmpty Y :=
    ⟨fun h => ⟨fun y => h.false (e.symm y)⟩, fun h => ⟨fun x => h.false (e x)⟩⟩
  rcases distinguish k j ((noEdge a).trans (emp.trans (noEdge b).symm))
      (Valence.invariant a b e 1 (by decide)) (Valence.invariant a b e 3 (by decide)) with
      eq | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact eq
  · have := Gates.line_preconnected a
    exact (Gates.extra_not_preconnected b (e.surjective.denseRange.preconnectedSpace e.continuous)).elim
  · have := Gates.line_preconnected b
    exact (Gates.extra_not_preconnected a
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)).elim

theorem classify (m n : Mask) :
    (Nonempty (Figure m ≃ₜ Figure n) ↔ Agree (edges m) (edges n)) ∧
    (Nonempty (Figure m ≃ₜ Figure n) ↔ kind m = kind n) := by
  have toKind : Nonempty (Figure m ≃ₜ Figure n) → kind m = kind n :=
    fun ⟨e⟩ => unique (reduced m) (reduced n) e
  have toGraph (eq : kind m = kind n) : Agree (edges m) (edges n) :=
    ⟨_, normal (kind m), plan m, eq.symm ▸ plan n⟩
  have toSpace : Agree (edges m) (edges n) → Nonempty (Figure m ≃ₜ Figure n) := by
    rintro ⟨L,_,⟨a⟩,⟨b⟩⟩
    exact Glue.same (realize (display m) a) (realize (display n) b)
  exact ⟨⟨toGraph ∘ toKind, toSpace⟩,⟨toKind,toSpace ∘ toGraph⟩⟩

end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Classification
end

