import Arche.Developments.FewSets.Claim1
import Arche.Lessons.First.W4Topology.BasesOfTheLine

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.FewSets

/-!
Certificate for the claim `m2` of `dev.top.nearness.base-criterion.a-few-sets`, stated in the section
"A few sets stand for all" and in its margin note.

From the certificate of `top.nearness.base-criterion`: `IsBase T 𝓑` says that the members of `𝓑` are
open and that around each point of an open set there is a member inside it; `IsUnion 𝓑 U` that `U` is
a union of members, of none for `U = ∅`; `Covers 𝓑` and `Room 𝓑` are the two conditions; `Three` is the
set `{1, 2, 3}`.
-/

open Arche.Lessons.First.W4Topology.Bases
open Arche.Lessons.First.W4Topology.Progressions (P progs)
open Arche.Lessons.First.W4Topology.BasesOfTheLine (B₁ usual)

/-- The unions of members of `𝓑` are the open sets of a topology. -/
def UnionsOpen {X : Type*} (𝓑 : Set (Set X)) : Prop :=
  ∃ T : TopologicalSpace X, ∀ U, IsOpen[T] U ↔ IsUnion 𝓑 U

theorem isUnion_of_mem {X : Type*} {𝓑 : Set (Set X)} {B : Set X} (h : B ∈ 𝓑) : IsUnion 𝓑 B :=
  ⟨{B}, singleton_subset_iff.2 h, (sUnion_singleton B).symm⟩

/-- The two forms of the definition of a base. -/
theorem isBase_iff {X : Type*} (T : TopologicalSpace X) (𝓑 : Set (Set X)) :
    IsBase T 𝓑 ↔ (∀ B ∈ 𝓑, IsOpen[T] B) ∧ ∀ U, IsOpen[T] U → IsUnion 𝓑 U :=
  ⟨fun h => ⟨h.1, fun U hU => (h.isOpen_iff U).1 hU⟩, fun h => ⟨h.1, fun U hU => (h.2 U hU).exists_mem⟩⟩

/-- The criterion. -/
theorem unionsOpen_iff {X : Type*} (𝓑 : Set (Set X)) : UnionsOpen 𝓑 ↔ Covers 𝓑 ∧ Room 𝓑 := by
  constructor
  · rintro ⟨T, h⟩
    exact IsBase.conditions (T := T)
      ((isBase_iff T 𝓑).2 ⟨fun B hB => (h B).2 (isUnion_of_mem hB), fun U hU => (h U).1 hU⟩)
  · exact fun h => ⟨unionTopology 𝓑 h.1 h.2, fun _ => Iff.rfl⟩

/-- Convergence may be tested on a base. -/
theorem converges_iff {X : Type*} {T : TopologicalSpace X} {𝓑 : Set (Set X)} (h : IsBase T 𝓑)
    (s : ℕ → X) (x : X) :
    Converges T s x ↔ ∀ B ∈ 𝓑, x ∈ B → ∃ N, ∀ n ≥ N, s n ∈ B := by
  refine ⟨fun k B hB hx => k B (h.1 B hB) hx, fun k U hU hx => ?_⟩
  obtain ⟨B, hB, hxB, hBU⟩ := h.2 U hU x hx
  obtain ⟨N, hN⟩ := k B hB hxB
  exact ⟨N, fun n hn => hBU (hN n hn)⟩

/-- The open intervals are a base of the line. -/
theorem line_isBase : IsBase usual B₁ := by
  refine ⟨?_, fun U hU x hx => ?_⟩
  · rintro _ ⟨a, b, -, rfl⟩
    exact isOpen_Ioo
  · obtain ⟨a, b, h, k⟩ := (Arche.Lessons.First.W4Topology.BasesOfTheLine.usual_iff U).1 hU x hx
    exact ⟨_, ⟨a, b, h.1.trans h.2, rfl⟩, h, k⟩

namespace Claim2

open Three

/-- The claim `m2`. -/
theorem certificate :
    -- the two forms of the definition of a base
    (∀ (X : Type*) (T : TopologicalSpace X) (𝓑 : Set (Set X)),
      IsBase T 𝓑 ↔ (∀ B ∈ 𝓑, IsOpen[T] B) ∧ ∀ U, IsOpen[T] U → IsUnion 𝓑 U) ∧
    -- convergence is tested on a base
    (∀ (X : Type*) (T : TopologicalSpace X) (𝓑 : Set (Set X)), IsBase T 𝓑 → ∀ (s : ℕ → X) (x : X),
      (Converges T s x ↔ ∀ B ∈ 𝓑, x ∈ B → ∃ N, ∀ n ≥ N, s n ∈ B)) ∧
    -- the small example: the unions, and they are not the open sets of a topology
    ({U : Set Three | IsUnion {{one, two}, {two, three}} U} =
        {∅, {one, two}, {two, three}, {one, two, three}} ∧
      ¬ ∃ T : TopologicalSpace Three,
        {U | IsOpen[T] U} = {∅, {one, two}, {two, three}, {one, two, three}}) ∧
    -- the criterion
    (∀ (X : Type*) (𝓑 : Set (Set X)),
      (∃ T : TopologicalSpace X, ∀ U, IsOpen[T] U ↔ ∃ 𝓒 ⊆ 𝓑, U = ⋃₀ 𝓒) ↔
        (∀ x, ∃ B ∈ 𝓑, x ∈ B) ∧
          ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, ∀ x ∈ B ∩ B', ∃ C ∈ 𝓑, x ∈ C ∧ C ⊆ B ∩ B') ∧
    -- three bases
    IsBase progTop {B | ∃ a d : ℤ, 1 ≤ d ∧ B = P a d} ∧
    IsBase (inferInstance : TopologicalSpace ℝ) {B | ∃ a b : ℝ, a < b ∧ B = Ioo a b} ∧
    ∀ (X : Type*) [PseudoMetricSpace X],
      IsBase (inferInstance : TopologicalSpace X) {B | ∃ x : X, ∃ r > 0, B = Metric.ball x r} := by
  have hu : ({one, two, three} : Set Three) = univ := by
    ext x; cases x <;> simp
  refine ⟨fun X => isBase_iff, fun X T 𝓑 h => converges_iff h, ⟨?_, ?_⟩, fun X => unionsOpen_iff,
    progTop_isBase, line_isBase, fun X _ => ⟨?_, fun U hU x hx => ?_⟩⟩
  · rw [hu]
    exact ext fun U => unions_pair U
  · rintro ⟨T, h⟩
    refine false_union_base.2.2.2.1 ⟨T, fun U => ?_⟩
    rw [hu] at h
    exact (Set.ext_iff.1 h U).trans (unions_pair U).symm
  · rintro _ ⟨x, r, -, rfl⟩
    exact Metric.isOpen_ball
  · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x hx
    exact ⟨_, ⟨x, r, hr, rfl⟩, Metric.mem_ball_self hr, h⟩

end Claim2

end Arche.Developments.FewSets
