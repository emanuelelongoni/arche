import Arche.Lessons.First.W4Topology.LatticeOfTopologies

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.top.built.initial.every-open-set-has-a-price`, stated in the
section "All topologies on one set".
-/

namespace Arche.Developments.DeservedTopology.Claim5

open Set Topology
open Arche.Lessons.First.W4Topology.Bases (Three)
open Arche.Lessons.First.W4Topology.InitialFinal
open Arche.Lessons.First.W4Topology.LatticeOfTopologies
open Arche.Lessons.First.W4Topology.Bases.Three

universe u v w

/-- Certifies the claim. The family of topologies is arbitrary and may be empty. In the example the
set `{1, 2, 3}` has the points `one`, `two`, `three`; the two topologies with the open sets named
exist, and no topology has as open sets those that are open for at least one of them, since `{1}` and
`{2}` are among these sets and `{1, 2}` is not. -/
theorem certificate :
    (∀ (X : Type u) (I : Type v) (τ : I → TopologicalSpace X),
      (∃ T : TopologicalSpace X, (∀ U, IsOpen[T] U ↔ ∀ i, IsOpen[τ i] U) ∧
        (∀ i, Coarser T (τ i)) ∧
        ∀ T' : TopologicalSpace X, (∀ i, Coarser T' (τ i)) → Coarser T' T) ∧
      ∃ T : TopologicalSpace X, Generates T {S | ∃ i, IsOpen[τ i] S} ∧
        (∀ i, Coarser (τ i) T) ∧
        (∀ T' : TopologicalSpace X, (∀ i, Coarser (τ i) T') → Coarser T T') ∧
        ∀ (W : Type w) [TW : TopologicalSpace W] (h : W → X),
          Continuous[TW, T] h ↔ ∀ i, Continuous[TW, τ i] h) ∧
    ∃ τ τ' : TopologicalSpace Three,
      (∀ U, IsOpen[τ] U ↔ U = ∅ ∨ U = {one} ∨ U = univ) ∧
      (∀ U, IsOpen[τ'] U ↔ U = ∅ ∨ U = {two} ∨ U = univ) ∧
      (IsOpen[τ] {one} ∧ IsOpen[τ'] {two} ∧ ¬ (IsOpen[τ] {one, two} ∨ IsOpen[τ'] {one, two})) ∧
      ¬ ∃ T : TopologicalSpace Three, ∀ U, IsOpen[T] U ↔ IsOpen[τ] U ∨ IsOpen[τ'] U := by
  refine ⟨fun X I τ => ?_, onePoint one, onePoint two, fun _ => Iff.rfl, fun _ => Iff.rfl,
    ⟨.inr (.inl rfl), .inr (.inl rfl), pair_not_mem.2⟩, ?_⟩
  · obtain ⟨_, _, h, T, hT, hc, ht⟩ := lattice.{u, v, w} τ
    exact ⟨h, T, hT, hc.1, hc.2, ht⟩
  · rintro ⟨T, hT⟩
    have h1 : IsOpen[T] {one} := (hT _).2 (.inl (.inr (.inl rfl)))
    have h2 : IsOpen[T] {two} := (hT _).2 (.inr (.inr (.inl rfl)))
    exact pair_not_mem.2 ((hT _).1 (h1.union h2))

end Arche.Developments.DeservedTopology.Claim5
