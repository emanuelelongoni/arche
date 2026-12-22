import Arche.Lessons.Rings.MinusNineteen

namespace Arche.DomainChain
open Arche.Lessons.Rings.Euclid Polynomial

def fd (A : Type) [CommRing A] := ∀ a : A, a ≠ 0 →
  ∃ s : Multiset A, (∀ x ∈ s, Irreducible x) ∧ Associated s.prod a

def ip (A : Type) [CommRing A] := ∀ x : A, Irreducible x → Prime x

abbrev Q := Zsqrtd (-5)
abbrev S := AddMonoidAlgebra ℂ ℚ≥0

theorem principalOfDivision (A : Type) [CommRing A] [IsDomain A]
    (h : IsEuclideanDomain A) : IsPrincipalIdealRing A := by
  constructor
  intro I
  obtain ⟨a, e, _⟩ := (generator A).2 h I
  exact ⟨a,e⟩

theorem polynomialGap : UniqueFactorizationMonoid ℤ[X] ∧ ¬ IsPrincipalIdealRing ℤ[X] := by
  refine ⟨inferInstance, ?_⟩
  intro h
  exact Int.not_isField (Ideal.IsField.of_isPrincipalIdealRing_polynomial (R := ℤ))

theorem noFactors (none : ∀ f : S, ¬ Irreducible f)
    (proper : ∃ f : S, f ≠ 0 ∧ ¬ IsUnit f) : ¬ fd S := by
  obtain ⟨f,hn,hu⟩ := proper
  intro factors
  obtain ⟨s,hs,e⟩ := factors f hn
  have empty : s = 0 := by
    by_contra ne
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero ne
    exact none a (hs a ha)
  rw [empty,Multiset.prod_zero] at e
  exact hu (associated_one_iff_isUnit.mp e.symm)

theorem chain (R : Type) [CommRing R] [IsDomain R]
    (principal : IsPrincipalIdealRing R) (noDivision : ¬ IsEuclideanDomain R)
    (pid : ∀ (A : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A],
      UniqueFactorizationMonoid A)
    (graph : ∀ (A : Type) [CommRing A] [IsDomain A],
      (UniqueFactorizationMonoid A ↔ fd A ∧ IsGCDMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ ip A))
    (domainQ : IsDomain Q)
    (descent : ∀ a : Q, a ≠ 0 → ¬ IsUnit a →
      ∃ s : Multiset Q, (∀ x ∈ s, Irreducible x) ∧ s.prod = a)
    (three : Irreducible (3:Q) ∧ ¬ Prime (3:Q))
    (domainS : IsDomain S) (none : ∀ f : S, ¬ Irreducible f)
    (proper : ∃ f : S, f ≠ 0 ∧ ¬ IsUnit f) :
    (∀ (A : Type) [CommRing A] [IsDomain A],
      (IsEuclideanDomain A → IsPrincipalIdealRing A) ∧
      (IsPrincipalIdealRing A → UniqueFactorizationMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ IsGCDMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ ip A)) ∧
    (IsDomain R ∧ IsPrincipalIdealRing R ∧ ¬ IsEuclideanDomain R) ∧
    (UniqueFactorizationMonoid ℤ[X] ∧ ¬ IsPrincipalIdealRing ℤ[X]) ∧
    (IsDomain Q ∧ fd Q ∧ ¬ UniqueFactorizationMonoid Q ∧ ¬ IsGCDMonoid Q ∧ ¬ ip Q) ∧
    (IsDomain S ∧ ¬ fd S) := by
  have factors : fd Q := by
    intro a ha
    by_cases u : IsUnit a
    · exact ⟨0,by simp, by rw [Multiset.prod_zero]; exact (associated_one_iff_isUnit.mpr u).symm⟩
    obtain ⟨s,hs,e⟩ := descent a ha u
    exact ⟨s,hs,e ▸ Associated.refl _⟩
  have fail : ¬ ip Q := fun h => three.2 (h _ three.1)
  have notUnique : ¬ UniqueFactorizationMonoid Q := fun h => fail (((graph Q).2.mp h).2)
  exact ⟨fun A _ _ => ⟨principalOfDivision A,fun _ => pid A,graph A⟩,
    ⟨inferInstance,principal,noDivision⟩,polynomialGap,
    ⟨domainQ,factors,notUnique,fun g => notUnique ((graph Q).1.mpr ⟨factors,g⟩),fail⟩,
    ⟨domainS,noFactors none proper⟩⟩

open Arche.Minus19

theorem strictChain (criterion : Criterion)
    (pid : ∀ (A : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A],
      UniqueFactorizationMonoid A)
    (graph : ∀ (A : Type) [CommRing A] [IsDomain A],
      (UniqueFactorizationMonoid A ↔ fd A ∧ IsGCDMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ ip A))
    (domainQ : IsDomain Q)
    (descent : ∀ a : Q, a ≠ 0 → ¬ IsUnit a →
      ∃ s : Multiset Q, (∀ x ∈ s, Irreducible x) ∧ s.prod = a)
    (three : Irreducible (3:Q) ∧ ¬ Prime (3:Q))
    (domainS : IsDomain S) (none : ∀ f : S, ¬ Irreducible f)
    (proper : ∃ f : S, f ≠ 0 ∧ ¬ IsUnit f) :
    (∀ (A : Type) [CommRing A] [IsDomain A],
      (IsEuclideanDomain A → IsPrincipalIdealRing A) ∧
      (IsPrincipalIdealRing A → UniqueFactorizationMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ IsGCDMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ ip A)) ∧
    (IsDomain R ∧ IsPrincipalIdealRing R ∧ ¬ IsEuclideanDomain R) ∧
    (UniqueFactorizationMonoid ℤ[X] ∧ ¬ IsPrincipalIdealRing ℤ[X]) ∧
    (IsDomain Q ∧ fd Q ∧ ¬ UniqueFactorizationMonoid Q ∧ ¬ IsGCDMonoid Q ∧ ¬ ip Q) ∧
    (IsDomain S ∧ ¬ fd S) := by
  exact chain R principal (noEuclidean criterion) pid graph domainQ descent three domainS none proper

end Arche.DomainChain
