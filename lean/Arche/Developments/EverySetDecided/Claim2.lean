import Arche.Developments.CloseEnough.Claim3
import Arche.Developments.EverySetDecided.Claim1
import Mathlib.RingTheory.Ideal.Quotient.Basic

set_option autoImplicit false

namespace Arche.Developments.EverySetDecided.Claim2

/-!
Certificate for the claim `m2` of `dev.top.filters.compact-tests.every-set-decided`, stated in
"Deciding one set after the other", with the three tests and the note on ideals.

The notions for filters are explained in `Claim1`. `Maximal 𝓤` says that no proper filter contains
`𝓤` and is different from it, and `Splits 𝓤` that with `A ∪ B` also `A` or `B` belongs to `𝓤`. The
ring of all subsets of `X` is Mathlib's `AsBoolRing (Set X)`; `toBoolRing S` is the set `S` as an
element of this ring.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra Maximal Splits exists_ultra
  exists_ultra_of_proper splits_of_maximal isUltra_of_splits isUltra_of_proper)
open Arche.Developments.CloseEnough.Claim3 (smallSets)

/-- Adding a set that meets every set of a proper filter. -/
theorem add_set {X : Type*} {𝓕 : Set (Set X)} (h : Proper 𝓕) {A : Set X}
    (hA : ∀ F ∈ 𝓕, (A ∩ F).Nonempty) : Proper {B | ∃ F ∈ 𝓕, A ∩ F ⊆ B} := by
  obtain ⟨F, hF⟩ := h.1.someSet
  refine ⟨⟨⟨univ, F, hF, subset_univ _⟩, ?_, ?_⟩, ?_⟩
  · rintro B C ⟨F, hF, hB⟩ hBC
    exact ⟨F, hF, hB.trans hBC⟩
  · rintro B C ⟨F, hF, hB⟩ ⟨G, hG, hC⟩
    exact ⟨F ∩ G, h.1.meet hF hG, fun x hx => ⟨hB ⟨hx.1, hx.2.1⟩, hC ⟨hx.1, hx.2.2⟩⟩⟩
  · rintro ⟨F, hF, h0⟩
    exact (hA F hF).not_subset_empty h0

/-- The union of a non-empty chain of proper filters. -/
theorem chain_union {X : Type*} {C : Set (Set (Set X))} (hne : C.Nonempty)
    (hp : ∀ 𝓕 ∈ C, Proper 𝓕) (hc : ∀ 𝓕 ∈ C, ∀ 𝓖 ∈ C, 𝓕 ⊆ 𝓖 ∨ 𝓖 ⊆ 𝓕) : Proper (⋃₀ C) := by
  obtain ⟨𝓕, h𝓕⟩ := hne
  obtain ⟨F, hF⟩ := (hp 𝓕 h𝓕).1.someSet
  refine ⟨⟨⟨F, 𝓕, h𝓕, hF⟩, ?_, ?_⟩, ?_⟩
  · rintro A B ⟨𝓖, h𝓖, hA⟩ hAB
    exact ⟨𝓖, h𝓖, (hp 𝓖 h𝓖).1.enlarge hA hAB⟩
  · rintro A B ⟨𝓖, h𝓖, hA⟩ ⟨𝓗, h𝓗, hB⟩
    rcases hc 𝓖 h𝓖 𝓗 h𝓗 with h | h
    · exact ⟨𝓗, h𝓗, (hp 𝓗 h𝓗).1.meet (h hA) hB⟩
    · exact ⟨𝓖, h𝓖, (hp 𝓖 h𝓖).1.meet hA (h hB)⟩
  · rintro ⟨𝓖, h𝓖, h0⟩
    exact (hp 𝓖 h𝓖).2 h0

/-- If a union belongs to an ultrafilter, one of the two sets does. -/
theorem splits {X : Type*} {𝓤 : Set (Set X)} (h : IsUltra 𝓤) {A B : Set X} (hAB : A ∪ B ∈ 𝓤) :
    A ∈ 𝓤 ∨ B ∈ 𝓤 := splits_of_maximal h.proper h.maximal A B hAB

/-- The three ways to recognise an ultrafilter. -/
theorem three_tests {X : Type*} {𝓤 : Set (Set X)} (h : Proper 𝓤) :
    [IsUltra 𝓤, Maximal 𝓤, Splits 𝓤].TFAE := by
  tfae_have 1 → 2 := IsUltra.maximal
  tfae_have 2 → 3 := splits_of_maximal h
  tfae_have 3 → 1 := isUltra_of_splits h
  tfae_finish

/-- The sets with a finite complement form a proper filter. -/
theorem cofinite_proper : Proper {A : Set ℕ+ | Aᶜ.Finite} := by
  refine ⟨⟨⟨univ, by simp⟩, fun hA hAB => Finite.subset hA (compl_subset_compl.2 hAB), ?_⟩, ?_⟩
  · intro A B hA hB
    change (A ∩ B)ᶜ.Finite
    rw [compl_inter]
    exact Finite.union hA hB
  · intro h
    change (∅ : Set ℕ+)ᶜ.Finite at h
    rw [compl_empty] at h
    exact infinite_univ h

/-- Some ultrafilter contains all sets with a finite complement. -/
theorem exists_free : ∃ 𝓤 : Set (Set ℕ+), IsUltra 𝓤 ∧ ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤 := by
  obtain ⟨𝓤, hU, hs⟩ := exists_ultra_of_proper cofinite_proper
  exact ⟨𝓤, hU, fun A hA => hs hA⟩

/-- Infinitely many of the numbers `1, 2, 3, …` are even. -/
theorem even_infinite : {n : ℕ+ | Even (n : ℕ)}.Infinite :=
  infinite_of_injective_forall_mem (f := fun n : ℕ+ => 2 * n) (fun _ _ h => by simpa using h)
    fun n => by simp

/-- Infinitely many of them are odd. -/
theorem odd_infinite : {n : ℕ+ | Odd (n : ℕ)}.Infinite :=
  infinite_of_injective_forall_mem (f := fun n : ℕ+ => 2 * n + 1)
    (fun _ _ h => by simpa using h) fun n => ⟨n, by simp⟩

theorem compl_even : {n : ℕ+ | Even (n : ℕ)}ᶜ = {n : ℕ+ | Odd (n : ℕ)} := by
  ext n
  exact Nat.not_even_iff_odd

theorem cofinite_undecided :
    {n : ℕ+ | Even (n : ℕ)} ∉ {A : Set ℕ+ | Aᶜ.Finite} ∧
      {n : ℕ+ | Odd (n : ℕ)} ∉ {A : Set ℕ+ | Aᶜ.Finite} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change ({n : ℕ+ | Even (n : ℕ)}ᶜ).Finite at h
    rw [compl_even] at h
    exact odd_infinite h
  · change ({n : ℕ+ | Odd (n : ℕ)}ᶜ).Finite at h
    rw [← compl_even, compl_compl] at h
    exact even_infinite h

section Ideals
variable {X : Type*} {𝓕 : Set (Set X)}

theorem mem_small (h : Laws 𝓕) (S : Set X) : toBoolRing S ∈ smallSets h ↔ Sᶜ ∈ 𝓕 := Iff.rfl

/-- The ideal of the small sets is prime iff the filter decides about every union. -/
theorem prime_iff (h : Proper 𝓕) : (smallSets h.1).IsPrime ↔ IsUltra 𝓕 := by
  constructor
  · intro hP
    refine isUltra_of_proper h fun A => ?_
    have h0 : toBoolRing (Aᶜ) * toBoolRing A ∈ smallSets h.1 := by
      change (Aᶜ ∩ A)ᶜ ∈ 𝓕
      obtain ⟨F, hF⟩ := h.1.someSet
      rw [compl_inter_self, compl_empty]
      exact h.1.enlarge hF (subset_univ F)
    rcases hP.mem_or_mem h0 with h1 | h1
    · have h2 : Aᶜᶜ ∈ 𝓕 := h1
      rw [compl_compl] at h2
      exact .inl h2
    · exact .inr h1
  · intro hU
    refine Ideal.isPrime_iff.2 ⟨fun e => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : AsBoolRing (Set X)) ∈ smallSets h.1 := e ▸ Submodule.mem_top
      have h2 : (univ : Set X)ᶜ ∈ 𝓕 := h1
      rw [compl_univ] at h2
      exact h.2 h2
    · have h1 : (ofBoolRing a ∩ ofBoolRing b)ᶜ ∈ 𝓕 := hab
      rw [compl_inter] at h1
      exact splits hU h1

/-- It is maximal iff the filter is an ultrafilter: a proper ideal that contains it contains no set
of the ultrafilter. -/
theorem maximal_iff (h : Proper 𝓕) : (smallSets h.1).IsMaximal ↔ IsUltra 𝓕 := by
  refine ⟨fun hM => (prime_iff h).1 hM.isPrime, fun hU => ?_⟩
  have hP := (prime_iff h).2 hU
  refine Ideal.isMaximal_iff.2 ⟨fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1), ?_⟩
  intro J x hIJ hx hxJ
  -- the complement of `x` is small, and `1 = x + (1 + x)`
  have hc : 1 + x ∈ smallSets h.1 := by
    refine (hP.mem_or_mem (x := x) (y := 1 + x) ?_).resolve_left hx
    have : x * (1 + x) = 0 := by
      rw [mul_add, mul_one, BooleanRing.mul_self, BooleanRing.add_self]
    rw [this]
    exact Submodule.zero_mem _
  have e : (1 : AsBoolRing (Set X)) = (1 + x) + x := by
    rw [add_assoc, BooleanRing.add_self, add_zero]
  rw [e]
  exact J.add_mem (hIJ hc) hxJ

end Ideals

/-- The claim `m2`. -/
theorem certificate :
    -- at least one of the two answers is possible
    (∀ (X : Type*) (𝓕 : Set (Set X)) (A : Set X), Proper 𝓕 →
      ((∀ F ∈ 𝓕, (A ∩ F).Nonempty) ∧ Proper {B | ∃ F ∈ 𝓕, A ∩ F ⊆ B} ∧
        𝓕 ⊆ {B | ∃ F ∈ 𝓕, A ∩ F ⊆ B} ∧ A ∈ {B | ∃ F ∈ 𝓕, A ∩ F ⊆ B}) ∨ Aᶜ ∈ 𝓕) ∧
    -- the union of a non-empty chain of proper filters is a proper filter
    (∀ (X : Type*) (C : Set (Set (Set X))), C.Nonempty → (∀ 𝓕 ∈ C, Proper 𝓕) →
      (∀ 𝓕 ∈ C, ∀ 𝓖 ∈ C, 𝓕 ⊆ 𝓖 ∨ 𝓖 ⊆ 𝓕) → Proper (⋃₀ C)) ∧
    -- every wish can be decided to the end
    (∀ (X : Type*) [Nonempty X] (𝓢 : Set (Set X)),
      (∀ E ⊆ 𝓢, E.Finite → E.Nonempty → ∃ x, ∀ S ∈ E, x ∈ S) → ∃ 𝓤, IsUltra 𝓤 ∧ 𝓢 ⊆ 𝓤) ∧
    -- the sets with a finite complement: a proper filter that does not decide about the even
    -- numbers, and some ultrafilter contains it
    (Proper {A : Set ℕ+ | Aᶜ.Finite} ∧
      ({n : ℕ+ | Even (n : ℕ)} ∉ {A : Set ℕ+ | Aᶜ.Finite} ∧
        {n : ℕ+ | Odd (n : ℕ)} ∉ {A : Set ℕ+ | Aᶜ.Finite}) ∧
      ∃ 𝓤 : Set (Set ℕ+), IsUltra 𝓤 ∧ ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤) ∧
    -- the subsets of `{1, 2, 3, …}` cannot be put on a list
    ((¬ ∃ l : ℕ+ → Set ℕ+, ∀ A, ∃ n, l n = A) ∧ ¬ Countable (Set ℕ+)) ∧
    -- three tests
    (∀ (X : Type*) (𝓤 : Set (Set X)), Proper 𝓤 →
      [IsUltra 𝓤, ¬ ∃ 𝓖, Proper 𝓖 ∧ 𝓤 ⊆ 𝓖 ∧ 𝓖 ≠ 𝓤,
        ∀ A B, A ∪ B ∈ 𝓤 → A ∈ 𝓤 ∨ B ∈ 𝓤].TFAE) ∧
    -- the image of an ultrafilter
    (∀ (X Y : Type*) (f : X → Y) (𝓤 : Set (Set X)), IsUltra 𝓤 → IsUltra (image f 𝓤)) ∧
    -- the ring of all subsets, and the ideal of the small sets
    ∀ (X : Type*),
      (∀ S T : Set X, toBoolRing S + toBoolRing T = toBoolRing ((S \ T) ∪ (T \ S))) ∧
      (∀ S T : Set X, toBoolRing S * toBoolRing T = toBoolRing (S ∩ T)) ∧
      ∀ 𝓕 : Set (Set X), Proper 𝓕 → ∃ I : Ideal (AsBoolRing (Set X)),
        (∀ S : Set X, toBoolRing S ∈ I ↔ ∃ T ∈ 𝓕, S = Tᶜ) ∧
        (IsUltra 𝓕 ↔ I.IsPrime) ∧ (IsUltra 𝓕 ↔ I.IsMaximal) := by
  have cantor : ¬ ∃ l : ℕ+ → Set ℕ+, ∀ A, ∃ n, l n = A := fun ⟨l, h⟩ =>
    Function.cantor_surjective l h
  refine ⟨fun X 𝓕 A h => ?_, fun X C => chain_union, fun X _ 𝓢 h =>
      exists_ultra ((finitelyMeeting_iff 𝓢).2 h),
    ⟨cofinite_proper, cofinite_undecided, exists_free⟩, ⟨cantor, fun h => ?_⟩,
    fun X 𝓤 => three_tests, fun X Y f 𝓤 h => h.image f,
    fun X => ⟨fun _ _ => rfl, fun _ _ => rfl, fun 𝓕 h => ⟨smallSets h.1, fun S => ?_,
      (prime_iff h).symm, (maximal_iff h).symm⟩⟩⟩
  · by_cases hA : ∀ F ∈ 𝓕, (A ∩ F).Nonempty
    · obtain ⟨F, hF⟩ := h.1.someSet
      exact .inl ⟨hA, add_set h hA, fun F hF => ⟨F, hF, inter_subset_right⟩,
        F, hF, inter_subset_left⟩
    · push Not at hA
      obtain ⟨F, hF, h0⟩ := hA
      exact .inr (h.1.enlarge hF fun x hx hxA => (h0 ▸ ⟨hxA, hx⟩ : x ∈ (∅ : Set X)))
  · obtain ⟨l, hl⟩ := exists_surjective_nat (Set ℕ+)
    exact cantor ⟨fun n => l n.natPred, fun A => by
      obtain ⟨n, hn⟩ := hl A
      exact ⟨n.succPNat, (congrArg l (Nat.natPred_succPNat n)).trans hn⟩⟩
  · exact ⟨fun hS => ⟨Sᶜ, hS, (compl_compl S).symm⟩, by
      rintro ⟨T, hT, rfl⟩
      rw [mem_small, compl_compl]
      exact hT⟩

end Arche.Developments.EverySetDecided.Claim2
