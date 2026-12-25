import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Closure, interior and boundary: the tests with neighbourhoods

Certificate for `top.nearness.touching.proof`. Mathlib's `closure`, `interior` and `frontier` are
the definitions of the text (`definitions_unfold`). Everything is proved from these definitions.
Mathlib's lemmas on closures and on neighbourhood filters are not used.
-/

namespace Arche.Lessons.First.W4Topology.Touching

open Set

universe u

/-- A neighbourhood, as in `top.nearness.neighbourhood`. -/
def IsNeighbourhood {X : Type u} [TopologicalSpace X] (N : Set X) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ N

section Space

variable {X : Type u} [TopologicalSpace X]

/-- Mathlib's three operations are those of `top.nearness.closure-interior`. -/
theorem definitions_unfold (A : Set X) :
    closure A = ⋂₀ {F | IsClosed F ∧ A ⊆ F} ∧ interior A = ⋃₀ {U | IsOpen U ∧ U ⊆ A} ∧
      frontier A = closure A \ interior A :=
  ⟨rfl, rfl, rfl⟩

/-- Step 1: the closure is the smallest closed set that contains `A`. -/
theorem closure_isLeast (A : Set X) : IsLeast {F | IsClosed F ∧ A ⊆ F} (closure A) := by
  rw [(definitions_unfold A).1]
  exact ⟨⟨isClosed_sInter fun _ h => h.1, subset_sInter fun _ h => h.2⟩,
    fun _ h => sInter_subset_of_mem h⟩

/-- Step 1: the interior is the largest open set in `A`. -/
theorem interior_isGreatest (A : Set X) : IsGreatest {U | IsOpen U ∧ U ⊆ A} (interior A) := by
  rw [(definitions_unfold A).2.1]
  exact ⟨⟨isOpen_sUnion fun _ h => h.1, sUnion_subset fun _ h => h.2⟩,
    fun _ h => subset_sUnion_of_mem h⟩

/-- Step 1: the closed sets around `A` are the complements of the open sets in `Aᶜ`, so the
complement of the intersection of the first is the union of the second. -/
theorem compl_closure_eq (A : Set X) : (closure A)ᶜ = interior Aᶜ := by
  have family : compl '' {F | IsClosed F ∧ A ⊆ F} = {U | IsOpen U ∧ U ⊆ Aᶜ} := by
    ext U
    constructor
    · rintro ⟨F, ⟨hF, hAF⟩, rfl⟩
      exact ⟨hF.isOpen_compl, compl_subset_compl.2 hAF⟩
    · rintro ⟨hU, hUA⟩
      exact ⟨Uᶜ, ⟨hU.isClosed_compl, subset_compl_comm.1 hUA⟩, compl_compl U⟩
  rw [(definitions_unfold A).1, (definitions_unfold Aᶜ).2.1, compl_sInter, family]

/-- Step 1: closed sets are the sets equal to their closure. -/
theorem closed_iff (A : Set X) : IsClosed A ↔ closure A = A := by
  constructor
  · intro h
    exact (closure_isLeast A).unique ⟨⟨h, Subset.rfl⟩, fun _ hF => hF.2⟩
  · intro h
    rw [← h]
    exact (closure_isLeast A).1.1

/-- Step 1: open sets are the sets equal to their interior. -/
theorem open_iff (A : Set X) : IsOpen A ↔ interior A = A := by
  constructor
  · intro h
    exact (interior_isGreatest A).unique ⟨⟨h, Subset.rfl⟩, fun _ hU => hU.2⟩
  · intro h
    rw [← h]
    exact (interior_isGreatest A).1.1

/-- Step 2, the interior: `A°` is the union of the open sets in `A`. -/
theorem mem_interior_iff (A : Set X) (x : X) : x ∈ interior A ↔ IsNeighbourhood A x := by
  rw [(definitions_unfold A).2.1]
  constructor
  · rintro ⟨U, ⟨hU, hUA⟩, hx⟩
    exact ⟨U, hU, hx, hUA⟩
  · rintro ⟨U, hU, hx, hUA⟩
    exact ⟨U, ⟨hU, hUA⟩, hx⟩

/-- Step 2, the closure: compare the points outside `closure A`. -/
theorem mem_closure_iff (A : Set X) (x : X) :
    x ∈ closure A ↔ ∀ N, IsNeighbourhood N x → (N ∩ A).Nonempty := by
  have outside : x ∉ closure A ↔ IsNeighbourhood Aᶜ x := by
    rw [← mem_interior_iff, ← compl_closure_eq, mem_compl_iff]
  constructor
  · intro hx N hN
    by_contra hempty
    have hNA : N ⊆ Aᶜ := fun y hy hyA => hempty ⟨y, hy, hyA⟩
    obtain ⟨U, hU, hxU, hUN⟩ := hN
    exact outside.2 ⟨U, hU, hxU, hUN.trans hNA⟩ hx
  · intro h
    by_contra hx
    obtain ⟨y, hy, hyA⟩ := h Aᶜ (outside.1 hx)
    exact hy hyA

/-- Step 3: the boundary. -/
theorem mem_frontier_iff (A : Set X) (x : X) :
    x ∈ frontier A ↔ ∀ N, IsNeighbourhood N x → (N ∩ A).Nonempty ∧ (N ∩ Aᶜ).Nonempty := by
  have second : x ∉ interior A ↔ x ∈ closure Aᶜ := by
    have h := compl_closure_eq Aᶜ
    rw [compl_compl] at h
    rw [← h, mem_compl_iff, not_not]
  rw [(definitions_unfold A).2.2, mem_sdiff, second, mem_closure_iff, mem_closure_iff]
  exact ⟨fun h N hN => ⟨h.1 N hN, h.2 N hN⟩, fun h => ⟨fun N hN => (h N hN).1,
    fun N hN => (h N hN).2⟩⟩

end Space

/-- Step 4: in a metric space balls suffice. -/
theorem mem_closure_iff_ball {X : Type u} [MetricSpace X] (A : Set X) (x : X) :
    x ∈ closure A ↔ ∀ r > 0, ∃ a ∈ A, dist x a < r := by
  rw [mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨a, haB, haA⟩ :=
      h (Metric.ball x r) ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hr, Subset.rfl⟩
    exact ⟨a, haA, Metric.mem_ball'.1 haB⟩
  · rintro h N ⟨U, hU, hxU, hUN⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    obtain ⟨a, haA, ha⟩ := h r hr
    exact ⟨a, hUN (hball (Metric.mem_ball'.2 ha)), haA⟩

/-- Certifies `top.nearness.touching.proof`, parts (a) to (d). -/
theorem touching :
    (∀ (X : Type u) [TopologicalSpace X] (A : Set X),
      (IsLeast {F | IsClosed F ∧ A ⊆ F} (closure A) ∧
        IsGreatest {U | IsOpen U ∧ U ⊆ A} (interior A) ∧
        (IsClosed A ↔ closure A = A) ∧ (IsOpen A ↔ interior A = A) ∧
        (closure A)ᶜ = interior Aᶜ) ∧
      ∀ x : X,
        ((x ∈ closure A ↔ ∀ N, IsNeighbourhood N x → (N ∩ A).Nonempty) ∧
          (x ∈ interior A ↔ IsNeighbourhood A x)) ∧
        (x ∈ frontier A ↔
          ∀ N, IsNeighbourhood N x → (N ∩ A).Nonempty ∧ (N ∩ Aᶜ).Nonempty)) ∧
    ∀ (X : Type u) [MetricSpace X] (A : Set X) (x : X),
      x ∈ closure A ↔ ∀ r > 0, ∃ a ∈ A, dist x a < r :=
  ⟨fun _ _ A => ⟨⟨closure_isLeast A, interior_isGreatest A, closed_iff A, open_iff A,
      compl_closure_eq A⟩, fun x => ⟨⟨mem_closure_iff A x, mem_interior_iff A x⟩,
      mem_frontier_iff A x⟩⟩,
    fun _ _ A x => mem_closure_iff_ball A x⟩

end Arche.Lessons.First.W4Topology.Touching
