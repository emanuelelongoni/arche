import Arche.Lessons.First.W4Topology.Touching

set_option autoImplicit false

open Set

namespace Arche.Developments.FromOutside

open Arche.Lessons.First.W4Topology.Touching (IsNeighbourhood)

/-!
Certificate for the claim `m2` of `dev.top.nearness.touching.from-outside`, stated in "Touching".
`IsNeighbourhood N x` says that `N` contains an open set around `x`.
-/

variable {X : Type*} [TopologicalSpace X]

/-- The point `x` touches `A`: every neighbourhood of `x` contains a point of `A`. -/
def Touches (x : X) (A : Set X) : Prop := ∀ N, IsNeighbourhood N x → ∃ y ∈ N, y ∈ A

/-- The closure of the text: all points that touch `A`. -/
def touched (A : Set X) : Set X := {x | Touches x A}

/-- The interior of the text: all points of which `A` is a neighbourhood. -/
def inner (A : Set X) : Set X := {x | IsNeighbourhood A x}

theorem touched_eq (A : Set X) : touched A = closure A :=
  ext fun x => (Arche.Lessons.First.W4Topology.Touching.mem_closure_iff A x).symm

theorem inner_eq (A : Set X) : inner A = interior A :=
  ext fun x => (Arche.Lessons.First.W4Topology.Touching.mem_interior_iff A x).symm

/-- The little sentence, proved as in the text. -/
theorem not_touches_iff (A : Set X) (x : X) : ¬ Touches x A ↔ x ∈ inner Aᶜ := by
  constructor
  · intro h
    simp only [Touches, not_forall, not_exists, not_and] at h
    obtain ⟨N, ⟨U, hU, hx, hUN⟩, hN⟩ := h
    exact ⟨U, hU, hx, fun y hy => hN y (hUN hy)⟩
  · intro h k
    obtain ⟨y, hy, hA⟩ := k _ h
    exact hy hA

theorem Claim2.certificate {X : Type*} [TopologicalSpace X] (A : Set X) :
    -- these are the closure and the interior of Mathlib
    (touched A = closure A ∧ inner A = interior A) ∧
    (∀ x, ¬ Touches x A ↔ x ∈ inner Aᶜ) ∧
    -- the closure is the smallest closed set that contains `A`
    (IsClosed (touched A) ∧ A ⊆ touched A ∧ ∀ F, IsClosed F → A ⊆ F → touched A ⊆ F) ∧
    -- the interior is the largest open set that `A` contains
    (IsOpen (inner A) ∧ inner A ⊆ A ∧ ∀ U, IsOpen U → U ⊆ A → U ⊆ inner A) ∧
    (IsClosed A ↔ ∀ x, Touches x A → x ∈ A) ∧
    -- the boundary
    ∀ x, x ∈ touched A \ inner A ↔
      ∀ N, IsNeighbourhood N x → (∃ y ∈ N, y ∈ A) ∧ ∃ y ∈ N, y ∉ A := by
  have least (F : Set X) (hF : IsClosed F) (h : A ⊆ F) : touched A ⊆ F := fun x hx => by
    by_contra hxF
    exact (not_touches_iff A x).2 ⟨Fᶜ, hF.isOpen_compl, hxF, compl_subset_compl.2 h⟩ hx
  have closed : IsClosed (touched A) := touched_eq A ▸ isClosed_closure
  have sub : A ⊆ touched A := fun x hx N ⟨_, _, hU, hUN⟩ => ⟨x, hUN hU, hx⟩
  refine ⟨⟨touched_eq A, inner_eq A⟩, not_touches_iff A, ⟨closed, sub, least⟩,
    ⟨inner_eq A ▸ isOpen_interior, fun x ⟨_, _, hU, hUA⟩ => hUA hU,
      fun U hU h x hx => ⟨U, hU, hx, h⟩⟩,
    ⟨fun h => least A h Subset.rfl, fun h => Subset.antisymm sub h ▸ closed⟩, fun x => ?_⟩
  have second : x ∉ inner A ↔ Touches x Aᶜ := by
    rw [← not_iff_not, not_not, not_touches_iff, compl_compl]
  rw [mem_sdiff, second]
  exact ⟨fun h N hN => ⟨h.1 N hN, h.2 N hN⟩, fun h => ⟨fun N hN => (h N hN).1, fun N hN => (h N hN).2⟩⟩

end Arche.Developments.FromOutside
