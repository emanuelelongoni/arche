import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Topology Filter Arche.Infinity

universe u v
variable {X : Type u} [TopologicalSpace X]

example : (∃ (Y : Type u) (_ : TopologicalSpace Y) (i : X → Y) (p : Y),
    IsEmbedding i ∧ (range i)ᶜ = {p} ∧ CompactSpace Y ∧ T2Space Y ∧ DenseRange i) ↔
    T2Space X ∧ (∀ x : X, ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x) ∧ ¬ CompactSpace X :=
  criterion
#print axioms Arche.Infinity.criterion

open Arche.Infinity.WithPole

example {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {i : X → Y} {p : Y} (hi : IsEmbedding i) (r : (range i)ᶜ = {p}) :
    ∃! e : WithPole X ≃ₜ Y, ∀ x, e (old x) = i x :=
  uniqueOver hi r

example : T2Space Unit ∧ Local Unit ∧ CompactSpace Unit ∧
    ¬ (∃ (Y : Type v) (_ : TopologicalSpace Y) (i : Unit → Y) (p : Y), AddsOne i p) :=
  singletonFailure

#print axioms Arche.Infinity.uniqueOver
#print axioms Arche.Infinity.singletonFailure

-- Old limits require neither separation nor local compactness.
example (a : ℕ → X) (x : X) :
    Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ Tendsto a atTop (𝓝 x) :=
  oldLimits a x

-- Compact sets test escape in every Hausdorff space.
example [T2Space X] (a : ℕ → X) :
    Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ K : Set X, IsCompact K → ∃ N, ∀ n ≥ N, a n ∉ K :=
  escape a

#print axioms Arche.Infinity.oldLimits
#print axioms Arche.Infinity.escape

example [T2Space X] (h : Local X) (a : ℕ → X) :
    (∀ x : X, Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ Tendsto a atTop (𝓝 x)) ∧
    (Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ K : Set X, IsCompact K → ∃ N, ∀ n ≥ N, a n ∉ K) ∧
    (∀ x : X, Tendsto a atTop (𝓝 x) → ¬Tendsto (old ∘ a) atTop (𝓝 pole)) :=
  travel h a

example [DiscreteTopology X] (a : ℕ → X) :
    CompactSpace (WithPole X) ∧ T2Space (WithPole X) ∧
    (DenseRange (@old X) ↔ Infinite X) ∧
    (∀ U : Set (WithPole X), IsOpen U ↔ (pole ∈ U → (old ⁻¹' U)ᶜ.Finite)) ∧
    (∀ x, Tendsto (old ∘ a) atTop (𝓝 (old x)) ↔ ∃ N, ∀ n ≥ N, a n = x) ∧
    (Tendsto (old ∘ a) atTop (𝓝 pole) ↔
      ∀ F : Set X, F.Finite → ∃ N, ∀ n ≥ N, a n ∉ F) :=
  discrete a

example :
    Tendsto (old : ℕ → WithPole ℕ) atTop (𝓝 pole) ∧
    (∀ x : ℕ, ¬ Tendsto old atTop (𝓝 (old x))) ∧
    (∀ y : WithPole ℕ, ¬ Tendsto (fun n : ℕ => old (if n % 2 = 0 then 0 else n))
      atTop (𝓝 y)) :=
  programmes

example : IsOpenEmbedding label ∧ range label = Arche.Windows.panel :=
  switchboard

#print axioms Arche.Infinity.travel
#print axioms Arche.Infinity.discrete
#print axioms Arche.Infinity.programmes
#print axioms Arche.Infinity.switchboard

example (U : Set (WithPole X)) :
    IsOpen U ↔ IsOpen (old ⁻¹' U) ∧ (pole ∈ U → IsCompact (old ⁻¹' U)ᶜ) := rule U

example : IsOpenEmbedding (@old X) ∧ (range (@old X))ᶜ = {pole} :=
  ⟨copy, remainder⟩

example : CompactSpace (WithPole X) := cover
example [T2Space X] (h : Local X) : T2Space (WithPole X) := separate h
example [T2Space X] (U : Set (WithPole X)) :
    U ∈ 𝓝 pole ↔ ∃ K : Set X, IsCompact K ∧ (old '' K)ᶜ ⊆ U := neighbourhood
example : (IsOpen ({pole} : Set (WithPole X)) ↔ CompactSpace X) ∧
    (DenseRange (@old X) ↔ ¬ CompactSpace X) := ⟨isolated, density⟩

example [DiscreteTopology X] (K : Set X) : IsCompact K ↔ K.Finite := finiteTest K
example [DiscreteTopology X] [Finite X] (U : Set (WithPole X)) : IsOpen U := allOpen U
example (n : ℕ) : label (old n) = Arche.Windows.Lamp.dot n ∧
    label pole = Arche.Windows.Lamp.limit := ⟨rfl, rfl⟩

#print axioms Arche.Infinity.build
#print axioms Arche.Infinity.neighbourhood
#print axioms Arche.Infinity.allOpen

example :
    (¬ ∃ x : ℕ, Tendsto (fun n : ℕ => if n % 2 = 0 then 0 else n) atTop (𝓝 x)) ∧
    ¬ Tendsto (fun n : ℕ => old (if n % 2 = 0 then 0 else n)) atTop (𝓝 pole) :=
  restless
#print axioms Arche.Infinity.restless
#print axioms Arche.Infinity.lamps

example (x : X) (U : Set (WithPole X)) :
    U ∈ 𝓝 (old x) ↔ old ⁻¹' U ∈ 𝓝 x := ordinary

example [DiscreteTopology X] : Local X ∧ T2Space X := singletons

example {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {i : X → Y} {p : Y} (hi : IsEmbedding i) (r : (range i)ᶜ = {p}) (hd : DenseRange i)
    (U : Set Y) (hp : p ∈ U) :
    (IsOpen U ↔ IsCompact (i ⁻¹' U)ᶜ) ∧
    T2Space X ∧ (∀ x : X, ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x) ∧ ¬ CompactSpace X :=
  ⟨forced hi r hp, recover hi r hd⟩

-- Zero has at least two distinct compact neighbourhoods.
example : Local ℕ ∧ ({0} : Set ℕ) ≠ {0, 1} ∧
    IsCompact ({0} : Set ℕ) ∧ ({0} : Set ℕ) ∈ 𝓝 0 ∧
    IsCompact ({0, 1} : Set ℕ) ∧ ({0, 1} : Set ℕ) ∈ 𝓝 0 := by
  refine ⟨singletons.1, ?_, isCompact_singleton, ?_, (finiteTest _).mpr ?_, ?_⟩
  · intro h
    have : 1 ∈ ({0} : Set ℕ) := h.symm ▸ (by simp : 1 ∈ ({0, 1} : Set ℕ))
    simp at this
  · exact (isOpen_discrete _).mem_nhds rfl
  · exact (finite_singleton 1).insert 0
  · exact (isOpen_discrete _).mem_nhds (by simp)

#print axioms Arche.Infinity.ordinary
