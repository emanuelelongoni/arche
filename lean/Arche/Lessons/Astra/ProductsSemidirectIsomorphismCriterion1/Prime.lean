import Arche.Lessons.Products.SemidirectIsomorphismCriterion

namespace Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Prime

open Arche.Lessons.Products.SemidirectIsomorphismCriterion

noncomputable section

variable {N H : Type*} [Group N] [Group H] {p : ℕ}

abbrev Actions (H N : Type*) [Group H] [Group N] := {φ : H →* MulAut N // φ ≠ 1}
abbrev Images (N : Type*) [Group N] (p : ℕ) := {P : Subgroup (MulAut N) // Nat.card P = p}

def actions (H N : Type*) [Group H] [Group N] : Setoid (Actions H N) :=
  Setoid.comap Subtype.val criterionActionOrbitSetoid

def images (N : Type*) [Group N] (p : ℕ) (hp : p.Prime) : Setoid (Images N p) :=
  let : Fact p.Prime := ⟨hp⟩
  Setoid.comap (fun S : Images N p =>
    (⟨S.val,isCyclic_of_prime_card S.property,S.property.dvd⟩ : criterionSmallCyclicImages N p))
    (criterionConjugateCyclicImagesSetoid p)

def Conjugate (N : Type*) [Group N] (p : ℕ) : Prop :=
  ∀ P Q : Subgroup (MulAut N), Nat.card P = p → Nat.card Q = p →
    ∃ a : MulAut N, P.map (MulAut.conj a).toMonoidHom = Q

lemma cyclic (hp : p.Prime) [IsCyclic (MulAut N)] : Conjugate N p := by
  intro P Q hP hQ
  have eq := criterionCyclicPrimeSubgroupsUnique hp P Q hP hQ
  exact ⟨1,by rw [eq,map_one]; exact Subgroup.map_id _⟩

lemma sylow (hp : p.Prime) [Finite (MulAut N)]
    (h : ∀ S : Sylow p (MulAut N), IsCyclic S) : Conjugate N p := by
  let : Fact p.Prime := ⟨hp⟩
  exact criterionPrimeSubgroupsConjugateWithCyclicSylow p h

lemma once (hp : p.Prime) [Finite (MulAut N)] (hd : p ∣ Nat.card (MulAut N))
    (h2 : ¬ p ^ 2 ∣ Nat.card (MulAut N)) : Conjugate N p := by
  let : Fact p.Prime := ⟨hp⟩
  exact sylow hp (criterionSylowIsCyclicWhenOnePrimeFactor p hd h2)

section

variable (hp : p.Prime) (card : Nat.card H = p) [Finite H]

include hp card in
theorem injective (φ : Actions H N) : Function.Injective φ.val ∧ Nat.card φ.val.range = p := by
  have : Fact p.Prime := ⟨hp⟩
  let : IsCyclic H := isCyclic_of_prime_card card
  let : CommGroup H := IsCyclic.commGroup
  exact ⟨criterionPrimeOrderNontrivialActionIsInjective p hp card φ.val φ.property,
    criterionPrimeOrderActionImageHasOrder p hp card φ.val φ.property⟩

include hp card in
theorem iff_images (φ ψ : H →* MulAut N) :
    equivalentActions φ ψ ↔ ∃ α : MulAut N, φ.range.map (MulAut.conj α).toMonoidHom = ψ.range := by
  have : Fact p.Prime := ⟨hp⟩
  let : IsCyclic H := isCyclic_of_prime_card card
  let : CommGroup H := IsCyclic.commGroup
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  exact criterionFiniteCyclicOrbitIffConjugateImage x hx φ ψ

include hp card in
theorem realize (S : Images N p) : ∃ φ : Actions H N, φ.val.range = S.val := by
  have : Fact p.Prime := ⟨hp⟩
  let : IsCyclic H := isCyclic_of_prime_card card
  let : CommGroup H := IsCyclic.commGroup
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  obtain ⟨φ,hφ,h⟩ := criterionPrimeOrderSubgroupRealized x hx p hp card S.val S.property
  exact ⟨⟨φ,hφ⟩,h⟩

def image (hp : p.Prime) (card : Nat.card H = p) (φ : Actions H N) : Images N p :=
  ⟨φ.val.range,(injective hp card φ).2⟩

def classes (hp : p.Prime) (card : Nat.card H = p) : Quotient (actions H N) → Quotient (images N p hp) :=
  Quotient.map' (image hp card) (fun φ ψ h => (iff_images hp card φ.val ψ.val).mp h)

theorem bijection : Function.Bijective (classes (N := N) hp card) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ φ =>
      induction b using Quotient.inductionOn with
      | _ ψ =>
        intro h
        exact Quotient.sound ((iff_images hp card φ.val ψ.val).mpr (Quotient.exact h))
  · intro b
    induction b using Quotient.inductionOn with
    | _ S =>
      obtain ⟨φ,hφ⟩ := realize hp card S
      refine ⟨Quotient.mk'' φ,?_⟩
      exact congrArg Quotient.mk'' (show image hp card φ = S from Subtype.ext hφ)

include hp card in
lemma unique (h : Conjugate N p) (φ ψ : Actions H N) :
    Nonempty ((N ⋊[φ.val] H) ≃* (N ⋊[ψ.val] H)) := by
  obtain ⟨α,β,hb⟩ := (iff_images hp card φ.val ψ.val).mpr
    (h _ _ (injective hp card φ).2 (injective hp card ψ).2)
  exact ⟨criterionIsoByFormula _ _ α β hb⟩

end

theorem certificate [Finite H] (N : Type*) [Group N] (hp : p.Prime) (card : Nat.card H = p) :
    (∀ φ : Actions H N, Function.Injective φ.val ∧ Nat.card φ.val.range = p) ∧
    (∀ φ ψ : H →* MulAut N, equivalentActions φ ψ ↔
      ∃ α : MulAut N, φ.range.map (MulAut.conj α).toMonoidHom = ψ.range) ∧
    Function.Bijective (classes (N := N) hp card) ∧
    (Conjugate N p → ∀ φ ψ : Actions H N, Nonempty ((N ⋊[φ.val] H) ≃* (N ⋊[ψ.val] H))) ∧
    (IsCyclic (MulAut N) → Conjugate N p) ∧
    (Finite (MulAut N) → (∀ S : Sylow p (MulAut N), IsCyclic S) → Conjugate N p) ∧
    (Finite (MulAut N) → p ∣ Nat.card (MulAut N) → ¬ p ^ 2 ∣ Nat.card (MulAut N) →
      Conjugate N p) := by
  exact ⟨injective hp card,iff_images hp card,bijection hp card,unique hp card,
    fun _ => cyclic hp,fun _ => sylow hp,fun _ => once hp⟩

end

end Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Prime
