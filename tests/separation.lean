import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Separation Set

variable {X : Type*} [TopologicalSpace X]

-- No T₁ assumption for either shrinking criterion. Test against the open sets themselves.
example (x : X) :
    (∀ F : Set X, IsClosed F → x ∉ F →
      ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ F ⊆ W ∧ Disjoint V W) ↔
    (∀ O : Set X, IsOpen O → x ∈ O →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ closure V ∧ closure V ⊆ O) :=
  pointCriterion x

example (A : Set X) :
    (∀ F : Set X, IsClosed F → Disjoint A F →
      ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧ F ⊆ W ∧ Disjoint V W) ↔
    (∀ O : Set X, IsOpen O → A ⊆ O →
      ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ closure V ∧ closure V ⊆ O) :=
  regionCriterion A

example (ho : BothWays X) [Finite X] : T2Space X := finiteRescue ho

example : (letI : TopologicalSpace Bool := oneWay
           (∀ U : Set Bool, IsOpen U ↔ U = ∅ ∨ U = {true} ∨ U = univ) ∧
             OneWay Bool ∧ ¬ BothWays Bool) := twoReadings

example : (letI : TopologicalSpace ℕ := .cofinite
           BothWays ℕ ∧ ¬ T2Space ℕ) := cofiniteFailure

example [T2Space X] : BothWays X := silence X
example (h : BothWays X) : OneWay X := forget h
example (h : BothWays X) (x : X) : IsClosed ({x} : Set X) := closedPoint h x

example (h : BothWays X) (n : ∀ A : Set X, IsClosed A → Protect A) :
    ∀ x : X, Protect {x} := normalToRegular h n

example (h : BothWays X) (r : ∀ x : X, Protect {x}) : T2Space X :=
  regularToT2 h r

variable {K L : Set X}

example [T2Space X] (x : X) (hc : IsCompact K) (out : x ∉ K) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ Disjoint U V :=
  pointCompact hc out

example [T2Space X] (hc : IsCompact K) : IsClosed K := closedCompact hc

example [T2Space X] (hc : IsCompact K) (hl : IsCompact L) (avoid : Disjoint K L) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ Disjoint U V :=
  twoTeams hc hl avoid

example (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X] (A : Set X)
    (h : IsClosed A) : Protect A ∧ Shrink A := zones A h

example [WeaklyLocallyCompactSpace X] [T2Space X] {O : Set X} (ho : IsOpen O)
    {x : X} (hx : x ∈ O) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ closure V ∧
        IsCompact (closure V) ∧ closure V ⊆ O :=
  sensor ho hx

example [WeaklyLocallyCompactSpace X] [T2Space X] (x : X) : Protect {x} :=
  sensorProtection x
