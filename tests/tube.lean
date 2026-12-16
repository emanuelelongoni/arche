import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Tube Set Filter
open scoped Topology

universe u v
variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]

example {K : Set X} {z : Z} {O : Set (X × Z)}
    (hc : IsCompact K) (ho : IsOpen O) (hz : K ×ˢ {z} ⊆ O) :
    ∃ V : Set X, ∃ W : Set Z, IsOpen V ∧ IsOpen W ∧ K ⊆ V ∧ z ∈ W ∧ V ×ˢ W ⊆ O :=
  widen hc ho hz

example :
    let O : Set (ℝ × ℝ) :=
      (Iio (2/3) ×ˢ Ioo (-2) 1) ∪ (Ioi (1/3) ×ˢ Ioo (-1) 2)
    IsOpen O ∧ IsOpen (Ioo (-1 : ℝ) 1) ∧ (0 : ℝ) ∈ Ioo (-1) 1 ∧
      univ ×ˢ Ioo (-1) 1 ⊆ O ∧ ((1, 3/2) ∈ O) ∧ ((0, 3/2) ∉ O) :=
  rail

#print axioms Arche.Tube.widen
#print axioms Arche.Tube.rail

example (K : Set X) :
    IsCompact K ↔ ∀ {I : Type u} (F : I → Set X), (∀ i, IsClosed (F i)) →
      (∀ s : Finset I, ∃ x ∈ K, ∀ i ∈ s, x ∈ F i) → ∃ x ∈ K, ∀ i, x ∈ F i :=
  intersectionCriterion K

example {I : Type u} {K : Set X} {z : Z} {O : Set (X × Z)}
    (rule : IntersectionTest K) (A : I → Set X) (B : I → Set Z)
    (ha : ∀ i, IsOpen (A i)) (hb : ∀ i, IsOpen (B i))
    (hz : ∀ i, z ∈ B i) (safe : ∀ i, A i ×ˢ B i ⊆ O) (cover : K ⊆ ⋃ i, A i) :
    ∃ V : Set X, ∃ W : Set Z, IsOpen V ∧ IsOpen W ∧ K ⊆ V ∧ z ∈ W ∧ V ×ˢ W ⊆ O :=
  byIntersections rule A B ha hb hz safe cover

#print axioms Arche.Tube.intersectionCriterion
#print axioms Arche.Tube.byIntersections

example (hc : IsCompact (univ : Set Z)) :
    IsClosedMap (Prod.fst : X × Z → X) := projection hc

example :
    let C : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}
    IsClosed C ∧ Prod.fst '' C = ({0} : Set ℝ)ᶜ ∧
    ¬ IsClosed (Prod.fst '' C) ∧ ¬ IsClosedMap (Prod.fst : ℝ × ℝ → ℝ) ∧
    ¬ IsCompact (univ : Set ℝ) := failure

example :
    let O : Set (ℝ × ℝ) := {p | p.2 * p.1 ≠ 1}
    IsOpen O ∧ (univ : Set ℝ) ×ˢ {0} ⊆ O ∧
    ∀ W : Set ℝ, IsOpen W → 0 ∈ W → ∃ t ∈ W, t ≠ 0 ∧ (1/t, t) ∉ O := noTube

example {I : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)]
    (F : Filter (∀ i, A i))
    (h : ∀ i, ∃ x : A i, ∀ U : Set (A i), IsOpen U → x ∈ U → {p | p i ∈ U} ∈ F) :
    ∃ a : ∀ i, A i, (∀ i, ∀ U : Set (A i), IsOpen U → a i ∈ U → {p | p i ∈ U} ∈ F) ∧
      F ≤ 𝓝 a := assemble F h

#print axioms Arche.Tube.projection
#print axioms Arche.Tube.failure
#print axioms Arche.Tube.noTube
#print axioms Arche.Tube.finiteTests
#print axioms Arche.Tube.assemble

example (z : Z) (O : Set (X × Z)) :
    (⋃ i ∈ (∅ : Finset (Row z O)), i.val.1) = ∅ ∧
    (⋂ i ∈ (∅ : Finset (Row z O)), i.val.2) = univ ∧
    z ∈ (univ : Set Z) ∧ ((∅ : Set X) ×ˢ univ) ⊆ O :=
  noPairs z O

example {I : Type*} (F : I → Set X) :
    ¬ Compatible ∅ F ∧ ((∅ : Set X) ⊆ ⋃ i ∈ (∅ : Finset I), (F i)ᶜ) :=
  emptyTest F
