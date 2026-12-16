import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Arche.Weights
universe u v w
variable {X : Type u} [TopologicalSpace X] {I : Type v} {J : Type w}
  {f : I → X → ℝ} {U : I → Set X}

example (hf : LocallyFinite (fun i => closure {x | f i x ≠ 0}))
    (hc : ∀ i, Continuous (f i)) :
    (∀ x, {i | x ∈ closure {y | f i y ≠ 0}}.Finite) ∧
    Continuous (fun x => ∑ᶠ i, f i x) := sumRule hf hc

#print axioms Arche.Weights.sumRule

example (hf : LocallyFinite (region f)) (hc : ∀ i, Continuous (f i))
    (nn : ∀ i x, 0 ≤ f i x) (lit : ∀ x, ∃ i, 0 < f i x)
    (sub : ∀ i, region f i ⊆ U i) :
    (∀ x, 0 < total f x) ∧ region (share f) = region f ∧
    (∀ i, Continuous (share f i)) ∧ (∀ i x, 0 ≤ share f i x) ∧
    LocallyFinite (region (share f)) ∧ (∀ i, region (share f) i ⊆ U i) ∧
    ∀ x, (∑ᶠ i, f i x / total f x) = 1 := normalise hf hc nn lit sub

#print axioms Arche.Weights.finiteList
#print axioms Arche.Weights.positive
#print axioms Arche.Weights.sameRegion
#print axioms Arche.Weights.allShares
#print axioms Arche.Weights.normalise

open Arche.Infinity Arche.Infinity.WithPole
example :
    (∀ i, Continuous (lamp i)) ∧ (∀ i, region lamp i = {old i}) ∧
    (∀ x, {i | x ∈ region lamp i}.Finite) ∧
    (∀ n, total lamp (old n) = 1) ∧ total lamp pole = 0 ∧
    ¬Continuous (total lamp) ∧ ¬LocallyFinite (region lamp) := failure

#print axioms Arche.Weights.failure

example :
    (∀ x, x ∈ zone false ∨ x ∈ zone true) ∧ (∀ i, IsOpen (zone i)) ∧
    (∀ i, Continuous (score i)) ∧ (∀ i x, 0 ≤ score i x) ∧
    (∀ i, region score i ⊆ zone i) ∧ (∀ x, 0 < total score x) ∧
    region (share score) = region score ∧ Partition zone (share score) ∧
    (∀ i x, x ∉ zone i → share score i x = 0) ∧
    Continuous blend ∧ (∀ x ≤ -1, blend x = 8) ∧
    (∀ x ≥ 1, blend x = 20) ∧ blend 0 = 14 ∧
    ¬∃ g : ℝ → ℝ, (∀ x < 2, g x = 8) ∧ ∀ x > -2, g x = 20 := track

#print axioms Arche.Weights.track

example (N : ∀ F : Set X, IsClosed F → Arche.Separation.Protect F)
    {V K : J → Set X} (c : J → I) (op : ∀ j, IsOpen (V j)) (lf : LocallyFinite V)
    (refines : ∀ j, V j ⊆ U (c j)) (closed : ∀ j, IsClosed (K j))
    (inside : ∀ j, K j ⊆ V j) (cover : ∀ x, ∃ j, x ∈ K j) :
    ∃ p : J → X → ℝ, Partition V p ∧ (∀ j, region p j ⊆ U (c j)) :=
  fromCores N c op lf refines closed inside cover

#print axioms Arche.Weights.fromCores

example :
    Continuous (score false) ∧ IsOpen (Iio (1:ℝ)) ∧
    {x | score false x ≠ 0} = Iio 1 ∧ score false 1 = 0 ∧
    region score false = Iic 1 ∧ 1 ∈ region score false ∧
    ¬region score false ⊆ Iio 1 := shortEdge

example {V : J → Set X} (h : ∀ j, ∃ i, V j ⊆ U i) :
    ∃ c : J → I, ∀ j, V j ⊆ U (c j) := labels h

#print axioms Arche.Weights.shortEdge
#print axioms Arche.Weights.labels
#print axioms Arche.Weights.oneLamp
#print axioms Arche.Weights.atNumber
#print axioms Arche.Weights.atPole
#print axioms Arche.Weights.jump
#print axioms Arche.Weights.crowd
#print axioms Arche.Weights.margins
#print axioms Arche.Weights.equalHalves
#print axioms Arche.Weights.disagree
#print axioms Arche.Weights.protectEdge

example (i : Bool) (x : ℝ) :
    share score i x = score i x * (score false x + score true x)⁻¹ := commonFactor i x

#print axioms Arche.Weights.commonFactor
