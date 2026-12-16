import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Metric Filter
open scoped Topology

universe u v
variable {X : Type u} [MetricSpace X]

example [CompleteSpace X] {I : Type v} [Countable I]
    (G : I → Set X) (ho : ∀ i, IsOpen (G i)) (hd : ∀ i, Dense (G i)) :
    Dense (⋂ i, G i) := Arche.Baire.nested G ho hd

#print axioms Arche.Baire.nested

open Arche.Baire

example (G : ℕ → Set X) (W : Set X) (hw : IsOpen W) (hne : W.Nonempty)
    (ho : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) :
    ∃ s : ℕ → Move X,
      (∀ n, 0 < (s n).radius ∧ (s n).radius ≤ 1/(n + 1 : ℝ)) ∧
      closure (ball (s 0).centre (s 0).radius) ⊆ W ∩ G 0 ∧
      (∀ n, closure (ball (s (n+1)).centre (s (n+1)).radius) ⊆
        ball (s n).centre (s n).radius ∩ G (n+1)) ∧
      (∀ n i, n ≤ i → (s i).centre ∈ ball (s n).centre (s n).radius) ∧
      CauchySeq (fun n => (s n).centre) ∧
      (∀ p : X, Tendsto (fun n => (s n).centre) atTop (𝓝 p) →
        (∀ n, p ∈ closure (ball (s n).centre (s n).radius)) ∧ p ∈ W ∩ ⋂ n, G n) := by
  obtain ⟨s, h⟩ := build hw hne ho hd
  exact ⟨s, fun n => ⟨(s n).positive, h.small n⟩, h.first, h.next, tail h, cauchy h,
    fun _ hp => keep h hp⟩

example [CompleteSpace X] {I : Type v} [Countable I]
    (G : I → Set X) (ho : ∀ i, IsOpen (G i)) (hd : ∀ i, Dense (G i)) :
    closure (⋂ i, G i) = univ := book G ho hd

#print axioms Arche.Baire.fit
#print axioms Arche.Baire.build
#print axioms Arche.Baire.tail
#print axioms Arche.Baire.cauchy
#print axioms Arche.Baire.keep
#print axioms Arche.Baire.sequence
#print axioms Arche.Baire.book

example :
    ∃ q : ℕ → ℚ, Function.Surjective q ∧
      (∀ n, IsOpen ({q n}ᶜ : Set ℚ) ∧ Dense ({q n}ᶜ : Set ℚ)) ∧
      (⋂ n, ({q n}ᶜ : Set ℚ)) = ∅ ∧ ¬ Dense (⋂ n, ({q n}ᶜ : Set ℚ)) ∧
      (∃ s : ℕ → Move ℚ, Plan univ (fun n => {q n}ᶜ) s ∧
        CauchySeq (fun n => (s n).centre) ∧
        (∀ n i, n ≤ i → (s i).centre ≠ q n) ∧
        ¬ ∃ p : ℚ, Tendsto (fun n => (s n).centre) atTop (𝓝 p)) ∧
      ¬ CompleteSpace ℚ := lost

example (f : ℕ → ℝ) (a b : ℝ) (h : a < b) :
    ∃ p ∈ Ioo a b, ∀ n, p ≠ f n := strip f a b h

#print axioms Arche.Baire.lost
#print axioms Arche.Baire.strip

example {L : Type*} [LinearOrder L] [TopologicalSpace L] [OrderTopology L]
    [DenselyOrdered L] [NoMaxOrder L] [NoMinOrder L] (q : L) :
    IsOpen ({q}ᶜ : Set L) ∧ Dense ({q}ᶜ : Set L) := puncture q

example (q : ℕ → ℚ) (hq : Function.Surjective q) {U : Set ℚ} {s : ℕ → Move ℚ}
    (h : Plan U (fun n => {q n}ᶜ) s) :
    ¬ ∃ p : ℚ, Tendsto (fun n => (s n).centre) atTop (𝓝 p) := noLimit q hq h

#print axioms Arche.Baire.puncture
#print axioms Arche.Baire.erased
#print axioms Arche.Baire.noLimit

#print axioms Arche.Baire.avoid

example {U G : Set X} (hu : IsOpen U) (hne : U.Nonempty) (hg : IsOpen G) (hd : Dense G)
    (n : ℕ) :
    ∃ x ∈ U ∩ G, ∃ δ : ℝ, 0 < δ ∧ ball x δ ⊆ U ∩ G ∧
      let r := min (δ/2) (1/(n + 1 : ℝ))
      0 < r ∧ r ≤ 1/(n + 1 : ℝ) ∧ closure (ball x r) ⊆ closedBall x r ∧
      closedBall x r ⊆ U ∩ G := fit hu hne hg hd n

-- The learner may start with any enumeration, including one with repeats.
example (q : ℕ → ℚ) (hq : Function.Surjective q) :
    (∀ n, IsOpen ({q n}ᶜ : Set ℚ) ∧ Dense ({q n}ᶜ : Set ℚ)) ∧
    (⋂ n, ({q n}ᶜ : Set ℚ)) = ∅ ∧ ¬ Dense (⋂ n, ({q n}ᶜ : Set ℚ)) ∧
    (∃ s : ℕ → Move ℚ, Plan univ (fun n => {q n}ᶜ) s ∧
      CauchySeq (fun n => (s n).centre) ∧
      (∀ n i, n ≤ i → (s i).centre ≠ q n) ∧
      ¬ ∃ p : ℚ, Tendsto (fun n => (s n).centre) atTop (𝓝 p)) ∧
    ¬ CompleteSpace ℚ := anyList q hq

#print axioms Arche.Baire.anyList
