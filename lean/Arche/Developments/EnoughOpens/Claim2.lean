import Arche.Developments.CountableLists.Claim1
import Arche.Developments.EnoughOpens.Claim1
import Arche.Lessons.Separation

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.EnoughOpens.Claim2

/-!
Certificate for the claim `m2` of `dev.top.separation.compact.enough-opens`, stated in "Three ways to
tell two points apart", its note and its pause. The space with the points 0 and 1 and the open sets
`∅`, `{1}`, `{0, 1}` is `Two`, from the certificates of `dev.top.base.construct.countable-lists`.
-/

open Arche.Developments.CountableLists.Claim1 (Two two_cases two_ne two_iff)

section
variable {X : Type*} [TopologicalSpace X]

theorem isT1_of_isHausdorff (h : IsHausdorff X) : IsT1 X := fun x y ne => by
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := h x y ne
  exact ⟨⟨U, hU, hx, fun k => (hd ▸ ⟨k, hy⟩ : y ∈ (∅ : Set X))⟩,
    ⟨V, hV, hy, fun k => (hd ▸ ⟨hx, k⟩ : x ∈ (∅ : Set X))⟩⟩

theorem isT0_of_isT1 (h : IsT1 X) : IsT0 X := fun x y ne =>
  let ⟨U, hU, hx, hy⟩ := (h x y ne).1
  ⟨U, hU, .inl ⟨hx, hy⟩⟩

/-- `T₁` means that every set with a single point is closed. -/
theorem isT1_iff : IsT1 X ↔ ∀ x : X, IsClosed ({x} : Set X) :=
  ⟨fun h x => Arche.Separation.closedPoint h x, fun h x y ne =>
    ⟨⟨{y}ᶜ, (h y).isOpen_compl, ne, fun k => k rfl⟩,
      ⟨{x}ᶜ, (h x).isOpen_compl, ne.symm, fun k => k rfl⟩⟩⟩

/-- In a finite `T₁` space every set is a union of sets with one point, and these are open. -/
theorem open_of_finite [Finite X] (h : IsT1 X) (U : Set X) : IsOpen U := by
  rw [← biUnion_of_singleton U]
  exact isOpen_biUnion fun x _ => Arche.Separation.keep h x

end

/-- Around two points at the distance `r > 0` the balls of radius `r / 2` have no common point. -/
theorem balls {X : Type*} [MetricSpace X] {x y : X} (h : x ≠ y) :
    0 < dist x y ∧ x ∈ Metric.ball x (dist x y / 2) ∧ y ∈ Metric.ball y (dist x y / 2) ∧
      Metric.ball x (dist x y / 2) ∩ Metric.ball y (dist x y / 2) = ∅ := by
  have hr := dist_pos.2 h
  refine ⟨hr, Metric.mem_ball_self (half_pos hr), Metric.mem_ball_self (half_pos hr),
    eq_empty_of_forall_notMem fun z hz => ?_⟩
  have h1 := Metric.mem_ball'.1 hz.1
  have h2 := Metric.mem_ball.1 hz.2
  linarith [dist_triangle x z y]

theorem metric_isHausdorff (X : Type*) [MetricSpace X] : IsHausdorff X := fun _ _ h =>
  let ⟨_, hx, hy, hd⟩ := balls h
  ⟨_, _, Metric.isOpen_ball, Metric.isOpen_ball, hx, hy, hd⟩

/-- The claim `m2`. -/
theorem certificate :
    -- each condition contains the one before
    (∀ (X : Type*) [TopologicalSpace X], (IsHausdorff X → IsT1 X) ∧ (IsT1 X → IsT0 X)) ∧
    -- the points 0 and 1 with the open sets `∅`, `{1}`, `{0, 1}`
    ((∀ x : Two, x = 0 ∨ x = 1) ∧ (0 : Two) ≠ 1 ∧
      (∀ U : Set Two, IsOpen U ↔ U = ∅ ∨ U = {1} ∨ U = univ) ∧ IsT0 Two ∧ ¬ IsT1 Two ∧
      ¬ ∃ U : Set Two, IsOpen U ∧ 0 ∈ U ∧ 1 ∉ U) ∧
    -- two points in which only the empty set and the whole are open; such a space exists
    ((∀ (X : Type*) [TopologicalSpace X], (∃ x y : X, x ≠ y) →
        (∀ U : Set X, IsOpen U → U = ∅ ∨ U = univ) → ¬ IsT0 X) ∧
      ∃ t : TopologicalSpace (Fin 2), ∀ U, IsOpen[t] U ↔ U = ∅ ∨ U = univ) ∧
    -- metric spaces
    (∀ (X : Type*) [MetricSpace X], IsHausdorff X ∧ ∀ x y : X, x ≠ y →
      0 < dist x y ∧ x ∈ Metric.ball x (dist x y / 2) ∧ y ∈ Metric.ball y (dist x y / 2) ∧
        Metric.ball x (dist x y / 2) ∩ Metric.ball y (dist x y / 2) = ∅) ∧
    -- the middle condition in other words
    (∀ (X : Type*) [TopologicalSpace X], IsT1 X ↔ ∀ x : X, IsClosed ({x} : Set X)) ∧
    -- finite spaces
    (∀ (X : Type*) [TopologicalSpace X] [Finite X], IsT1 X →
      (∀ U : Set X, IsOpen U) ∧ IsHausdorff X) := by
  have no : ¬ ∃ U : Set Two, IsOpen U ∧ 0 ∈ U ∧ 1 ∉ U := fun ⟨U, hU, h0, h1⟩ =>
    h1 ((two_iff U).1 hU h0)
  have one : IsOpen ({1} : Set Two) := .inr (.inl rfl)
  refine ⟨fun X _ => ⟨isT1_of_isHausdorff, isT0_of_isT1⟩,
    ⟨two_cases, two_ne, fun U => Iff.rfl, fun x y h => ⟨{1}, one, ?_⟩,
      fun h => no (h 0 1 two_ne).1, no⟩,
    ⟨fun X _ ⟨x, y, ne⟩ h h0 => ?_, ⊤, TopologicalSpace.isOpen_top_iff⟩,
    fun X _ => ⟨metric_isHausdorff X, fun x y h => balls h⟩, fun X _ => isT1_iff,
    fun X _ _ h => ⟨open_of_finite h, fun x y ne => ⟨{x}, {y}, open_of_finite h _,
      open_of_finite h _, rfl, rfl, singleton_inter_eq_empty.2 ne⟩⟩⟩
  · rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl
    · exact (h rfl).elim
    · exact .inr ⟨rfl, two_ne⟩
    · exact .inl ⟨rfl, two_ne⟩
    · exact (h rfl).elim
  · obtain ⟨U, hU, k⟩ := h0 x y ne
    rcases h U hU with rfl | rfl
    · rcases k with k | k <;> exact k.1
    · rcases k with k | k <;> exact k.2 trivial

end Arche.Developments.EnoughOpens.Claim2
