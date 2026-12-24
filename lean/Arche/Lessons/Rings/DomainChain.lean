import Arche.Lessons.Rings.PrincipalTests
import Arche.Lessons.Rings.FactorPowers
import Arche.Lessons.Rings.RationalExponents
import Arche.Lessons.Rings.FactorChains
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
  let I : Ideal ℤ[X] := Ideal.span {C 2,X}
  obtain ⟨⟨g,e⟩⟩ := h.principal I
  change I = Ideal.span {g} at e
  have d : g ∣ C (2:ℤ) := Ideal.mem_span_singleton.mp (e ▸ (show C 2 ∈ I from
    Ideal.subset_span (by simp)))
  have dx : g ∣ X := Ideal.mem_span_singleton.mp (e ▸ (show X ∈ I from
    Ideal.subset_span (by simp)))
  obtain ⟨v,hv⟩ := dx
  rcases (irreducible_X (R := ℤ)).isUnit_or_isUnit hv with u|u
  · have one : 1 ∈ I := by rw [e]; exact Ideal.mem_span_singleton.mpr (isUnit_iff_dvd_one.mp u)
    obtain ⟨a,b,t⟩ := Ideal.mem_span_pair.mp one
    have := congrArg (eval (0:ℤ)) t
    simp at this
    omega
  · obtain ⟨a,ha⟩ := d
    obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp u
    have t : C (2:ℤ) = X * (b*a) := by rw [ha,hv,mul_assoc,← mul_assoc v,← hb,one_mul]
    have := congrArg (eval (0:ℤ)) t
    norm_num at this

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
  exact ⟨fun A _ _ => ⟨principalOfDivision A,fun _ => Arche.FactorChains.pid A,graph A⟩,
    ⟨inferInstance,principal,noDivision⟩,polynomialGap,
    ⟨domainQ,factors,notUnique,fun g => notUnique ((graph Q).1.mpr ⟨factors,g⟩),fail⟩,
    ⟨domainS,noFactors none proper⟩⟩

open Arche.Minus19

open Arche.RationalExponents

theorem strictChain :
    (∀ (A : Type) [CommRing A] [IsDomain A],
      (IsEuclideanDomain A → IsPrincipalIdealRing A) ∧
      (IsPrincipalIdealRing A → UniqueFactorizationMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ IsGCDMonoid A) ∧
      (UniqueFactorizationMonoid A ↔ fd A ∧ ip A)) ∧
    (IsDomain R ∧ IsPrincipalIdealRing R ∧ ¬ IsEuclideanDomain R) ∧
    (UniqueFactorizationMonoid ℤ[X] ∧ ¬ IsPrincipalIdealRing ℤ[X]) ∧
    (IsDomain Q ∧ fd Q ∧ ¬ UniqueFactorizationMonoid Q ∧ ¬ IsGCDMonoid Q ∧ ¬ ip Q) ∧
    (IsDomain S ∧ ¬ fd S) := by
  obtain ⟨dom,_,irr,_,_,_,_,_,np⟩ := Arche.PrincipalTests.witness
  refine chain R principal noEuclidean Arche.FactorChains.graph
    dom Arche.FactorPowers.descent ⟨irr,np⟩ clearing.2.2.1 noIrreducible ?_
  refine ⟨v 1 - const 0, ?_, linear one_ne_zero 0⟩
  rw [← subX 1,← subC 1,← map_sub]
  intro h
  have bad := (inj (q := 1) one_ne_zero) (h.trans (map_zero (sub 1)).symm)
  simp at bad

end Arche.DomainChain
