import Arche.Lessons.Next.N1Shape.Map
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.Tactic

/-!
# The integers cut at twelve

Certificate for `ring.spec.false-bijection.witness`.
-/

open PrimeSpectrum Topology

namespace Arche.Lessons.Next.N1Shape.FalseBijection

/-- The ring `S = ℤ/12 × ℤ[1/12]`. -/
abbrev S : Type := ZMod 12 × Localization.Away (12 : ℤ)

/-- The map `n ↦ (n, n)`. -/
abbrev φ : ℤ →+* S := (Int.castRingHom (ZMod 12)).prod (algebraMap ℤ (Localization.Away (12 : ℤ)))

section Products

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Step 1: a prime ideal of `A × B` contains `(1,0)` or `(0,1)`, and not both. -/
theorem one_of_two (Q : PrimeSpectrum (A × B)) :
    (((1, 0) : A × B) ∈ Q.asIdeal ∨ ((0, 1) : A × B) ∈ Q.asIdeal) ∧
      ¬(((1, 0) : A × B) ∈ Q.asIdeal ∧ ((0, 1) : A × B) ∈ Q.asIdeal) := by
  constructor
  · refine Q.isPrime.mem_or_mem ?_
    rw [show ((1, 0) : A × B) * (0, 1) = 0 by ext <;> simp]
    exact Q.asIdeal.zero_mem
  · rintro ⟨h, k⟩
    refine Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [show (1 : A × B) = (1, 0) + (0, 1) by ext <;> simp]
    exact Q.asIdeal.add_mem h k

/-- Step 1: the prime ideals of `A × B` are `Q × B` and `A × Q'` with prime ideals `Q` and `Q'`. -/
theorem primes_prod (I : Ideal (A × B)) :
    I.IsPrime ↔ (∃ q : PrimeSpectrum A, I = Ideal.prod q.asIdeal ⊤) ∨
      ∃ q : PrimeSpectrum B, I = Ideal.prod ⊤ q.asIdeal := by
  constructor
  · intro hI
    -- every ideal is a product of two ideals
    obtain ⟨J, K, rfl⟩ : ∃ (J : Ideal A) (K : Ideal B), I = Ideal.prod J K :=
      ⟨_, _, Ideal.ideal_prod_eq I⟩
    have h1 : ¬((1 : A) ∈ J ∧ (1 : B) ∈ K) := fun h => hI.ne_top ((Ideal.eq_top_iff_one _).2 h)
    rcases (one_of_two ⟨_, hI⟩).1 with h | h
    · have hJ : (1 : A) ∈ J := h.1
      obtain rfl : J = ⊤ := (Ideal.eq_top_iff_one _).2 hJ
      refine Or.inr ⟨⟨K, ⟨fun hK => h1 ⟨hJ, hK ▸ Submodule.mem_top⟩, fun {x y} hxy => ?_⟩⟩, rfl⟩
      have : ((0, x) : A × B) * (0, y) ∈ Ideal.prod ⊤ K := ⟨Submodule.mem_top, hxy⟩
      exact (hI.mem_or_mem this).imp And.right And.right
    · have hK : (1 : B) ∈ K := h.2
      obtain rfl : K = ⊤ := (Ideal.eq_top_iff_one _).2 hK
      refine Or.inl ⟨⟨J, ⟨fun hJ => h1 ⟨hJ ▸ Submodule.mem_top, hK⟩, fun {x y} hxy => ?_⟩⟩, rfl⟩
      have : ((x, 0) : A × B) * (y, 0) ∈ Ideal.prod J ⊤ := ⟨hxy, Submodule.mem_top⟩
      exact (hI.mem_or_mem this).imp And.left And.left
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · have : Ideal.prod q.asIdeal (⊤ : Ideal B) = q.asIdeal.comap (RingHom.fst A B) := by
        ext x; simp [Ideal.mem_prod]
      exact this ▸ Map.pull_prime _ q.isPrime
    · have : Ideal.prod (⊤ : Ideal A) q.asIdeal = q.asIdeal.comap (RingHom.snd A B) := by
        ext x; simp [Ideal.mem_prod]
      exact this ▸ Map.pull_prime _ q.isPrime

/-- Step 3: the spectrum of a product of two nonzero rings is in two pieces. -/
theorem two_pieces [Nontrivial A] [Nontrivial B] : ∃ X Y : Set (PrimeSpectrum (A × B)),
    IsClosed X ∧ IsClosed Y ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = Set.univ := by
  obtain ⟨a⟩ : Nonempty (PrimeSpectrum A) := inferInstance
  obtain ⟨b⟩ : Nonempty (PrimeSpectrum B) := inferInstance
  refine ⟨zeroLocus {(1, 0)}, zeroLocus {(0, 1)}, isClosed_zeroLocus _, isClosed_zeroLocus _,
    ⟨⟨_, (primes_prod _).2 (Or.inr ⟨b, rfl⟩)⟩, ?_⟩, ⟨⟨_, (primes_prod _).2 (Or.inl ⟨a, rfl⟩)⟩, ?_⟩,
    ?_, ?_⟩
  · rw [mem_zeroLocus, Set.singleton_subset_iff]
    exact ⟨Submodule.mem_top, b.asIdeal.zero_mem⟩
  · rw [mem_zeroLocus, Set.singleton_subset_iff]
    exact ⟨a.asIdeal.zero_mem, Submodule.mem_top⟩
  · refine Set.disjoint_left.2 fun Q h k => (one_of_two Q).2 ⟨?_, ?_⟩
    · exact Set.singleton_subset_iff.1 h
    · exact Set.singleton_subset_iff.1 k
  · refine Set.eq_univ_of_forall fun Q => ?_
    exact (one_of_two Q).1.imp Set.singleton_subset_iff.2 Set.singleton_subset_iff.2

end Products

/-- Step 3: the spectrum of a domain is in one piece, since a closed set with the point `(0)` is
everything. -/
theorem one_piece {D : Type*} [CommRing D] [IsDomain D] : ¬∃ X Y : Set (PrimeSpectrum D),
    IsClosed X ∧ IsClosed Y ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = Set.univ := by
  have key : ∀ X : Set (PrimeSpectrum D), IsClosed X → (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ X →
      X = Set.univ := by
    intro X hX h
    obtain ⟨s, rfl⟩ := (isClosed_iff_zeroLocus X).1 hX
    exact Set.eq_univ_of_forall fun P a ha => (bot_le : (⊥ : Ideal D) ≤ P.asIdeal) (h ha)
  rintro ⟨X, Y, hX, hY, ⟨x, hx⟩, ⟨y, hy⟩, hd, hu⟩
  rcases (hu ▸ Set.mem_univ _ : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ X ∪ Y) with h | h
  · exact Set.disjoint_left.1 hd (key X hX h ▸ Set.mem_univ y) hy
  · exact Set.disjoint_left.1 hd hx (key Y hY h ▸ Set.mem_univ x)

/-- Step 2: the inverse image of `Q × ℤ[1/12]` is that of `Q`. -/
theorem pull_left (Q : PrimeSpectrum S) (q : PrimeSpectrum (ZMod 12))
    (h : Q.asIdeal = Ideal.prod q.asIdeal ⊤) : comap φ Q = comap (Int.castRingHom (ZMod 12)) q := by
  ext n
  show φ n ∈ Q.asIdeal ↔ _
  rw [h]
  exact ⟨fun h => h.1, fun h => ⟨h, Submodule.mem_top⟩⟩

/-- Step 2: the inverse image of `ℤ/12 × Q'` is that of `Q'`. -/
theorem pull_right (Q : PrimeSpectrum S) (q : PrimeSpectrum (Localization.Away (12 : ℤ)))
    (h : Q.asIdeal = Ideal.prod ⊤ q.asIdeal) : comap φ Q = comap (algebraMap ℤ _) q := by
  ext n
  show φ n ∈ Q.asIdeal ↔ _
  rw [h]
  exact ⟨fun h => h.2, fun h => ⟨Submodule.mem_top, h⟩⟩

/-- Step 2: `φ*` is a bijection. -/
theorem bijective : Function.Bijective (comap φ) := by
  obtain ⟨e₁, h₁⟩ := Map.quotient_part (Int.castRingHom (ZMod 12)) (ZMod.ringHom_surjective _)
  obtain ⟨e₂, h₂⟩ := Map.fraction_part (S := Localization.Away (12 : ℤ)) (Submonoid.powers (12 : ℤ))
  have i₁ : Function.Injective (comap (Int.castRingHom (ZMod 12))) := fun x y h =>
    e₁.injective (Subtype.ext (by rw [h₁, h₁, h]))
  have i₂ : Function.Injective (comap (algebraMap ℤ (Localization.Away (12 : ℤ)))) := fun x y h =>
    e₂.injective (Subtype.ext (by rw [h₂, h₂, h]))
  -- the first contain `12`, the second do not
  have r₁ : ∀ q, (12 : ℤ) ∈ (comap (Int.castRingHom (ZMod 12)) q).asIdeal := fun q =>
    (Map.range_mod_twelve.le ⟨q, rfl⟩ :)
  have r₂ : ∀ q, (12 : ℤ) ∉ (comap (algebraMap ℤ (Localization.Away (12 : ℤ))) q).asIdeal := fun q =>
    (Map.range_away_twelve.le ⟨q, rfl⟩ :)
  constructor
  · intro Q Q' h
    rcases (primes_prod _).1 Q.isPrime with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      rcases (primes_prod _).1 Q'.isPrime with ⟨q', hq'⟩ | ⟨q', hq'⟩
    · rw [pull_left Q q hq, pull_left Q' q' hq'] at h
      exact PrimeSpectrum.ext (by rw [hq, hq', i₁ h])
    · rw [pull_left Q q hq, pull_right Q' q' hq'] at h
      exact absurd (h ▸ r₁ q) (r₂ q')
    · rw [pull_right Q q hq, pull_left Q' q' hq'] at h
      exact absurd (h.symm ▸ r₁ q') (r₂ q)
    · rw [pull_right Q q hq, pull_right Q' q' hq'] at h
      exact PrimeSpectrum.ext (by rw [hq, hq', i₂ h])
  · intro P
    by_cases h : (12 : ℤ) ∈ P.asIdeal
    · obtain ⟨q, rfl⟩ := Map.range_mod_twelve.ge h
      exact ⟨⟨_, (primes_prod _).2 (Or.inl ⟨q, rfl⟩)⟩, pull_left _ q rfl⟩
    · obtain ⟨q, rfl⟩ := Map.range_away_twelve.ge h
      exact ⟨⟨_, (primes_prod _).2 (Or.inr ⟨q, rfl⟩)⟩, pull_right _ q rfl⟩

/-- Step 3: the two spaces are not homeomorphic by any map. -/
theorem not_homeomorphic : IsEmpty (PrimeSpectrum S ≃ₜ PrimeSpectrum ℤ) := by
  refine ⟨fun e => ?_⟩
  have : Nontrivial (ZMod 12) := ⟨0, 1, by decide⟩
  have : Nontrivial (Localization.Away (12 : ℤ)) :=
    (IsLocalization.injective (Localization.Away (12 : ℤ)) (M := Submonoid.powers (12 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))).nontrivial
  obtain ⟨X, Y, hX, hY, hx, hy, hd, hu⟩ :=
    two_pieces (A := ZMod 12) (B := Localization.Away (12 : ℤ))
  refine one_piece (D := ℤ) ⟨e '' X, e '' Y, e.isClosedMap _ hX, e.isClosedMap _ hY, hx.image _,
    hy.image _, (Set.disjoint_image_iff e.injective).2 hd, ?_⟩
  rw [← Set.image_union, hu, Set.image_univ, e.surjective.range_eq]

/-- `ring.spec.false-bijection.witness`.  The map `n ↦ (n, n)` from `ℤ` to `ℤ/12 × ℤ[1/12]` gives a
bijection of the prime ideals, the two spaces are not homeomorphic, and so the claim is false. -/
theorem false_bijection :
    (∀ n : ℤ, φ n = ((n : ZMod 12), algebraMap ℤ (Localization.Away (12 : ℤ)) n)) ∧
    (∀ I : Ideal S, I.IsPrime ↔ (∃ q : PrimeSpectrum (ZMod 12), I = Ideal.prod q.asIdeal ⊤) ∨
      ∃ q : PrimeSpectrum (Localization.Away (12 : ℤ)), I = Ideal.prod ⊤ q.asIdeal) ∧
    Function.Bijective (comap φ) ∧
    IsEmpty (PrimeSpectrum S ≃ₜ PrimeSpectrum ℤ) ∧
    ¬∀ (A B : Type) [CommRing A] [CommRing B] (ψ : A →+* B),
      Function.Bijective (comap ψ) → IsHomeomorph (comap ψ) :=
  ⟨fun _ => rfl, primes_prod, bijective, not_homeomorphic, fun h =>
    not_homeomorphic.false (IsHomeomorph.homeomorph _ (h ℤ S φ bijective))⟩

end Arche.Lessons.Next.N1Shape.FalseBijection
