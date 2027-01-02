import Arche.Lessons.Next.N1Factoring.Patterns

set_option autoImplicit false

namespace Arche.Developments.TwoWitnesses.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.factoring.degree-patterns.two-witnesses`, stated in the
theorem "What several primes say together".

The irreducible factors of `f` modulo `p` are written as a finite list `q 0, …, q (r - 1)`, in which
a factor stands as often as it occurs, and `f` modulo `p` is their product up to a constant. A sum of
some of their degrees is a sum over a set `I` of places in the list.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring.Patterns

/-- `q` lists the irreducible factors of `f` modulo `p`, each as often as it occurs. -/
def Lists (p : ℕ) (f : ℤ[X]) {r : ℕ} (q : Fin r → (ZMod p)[X]) : Prop :=
  (∀ i, Irreducible (q i)) ∧ Associated (∏ i, q i) (f.map (Int.castRingHom (ZMod p)))

/-- The set of all sums of some of the degrees of the polynomials in the list `q`. -/
def degreeSums {p r : ℕ} (q : Fin r → (ZMod p)[X]) : Set ℕ :=
  {d | ∃ I : Finset (Fin r), d = ∑ i ∈ I, (q i).natDegree}

/-- The claim `m2`. -/
theorem certificate (f : ℤ[X]) (hn : 1 ≤ f.natDegree) :
    -- modulo such a prime there is a list of irreducible factors, and for every such list the
    -- degree of a rational factor is a sum of some of the degrees
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff →
      (∃ (r : ℕ) (q : Fin r → (ZMod p)[X]), Lists p f q) ∧
      ∀ (r : ℕ) (q : Fin r → (ZMod p)[X]), Lists p f q →
        ∀ g : ℚ[X], g ∣ f.map (algebraMap ℤ ℚ) → g.natDegree ∈ degreeSums q) ∧
    -- if for a set `T` of such primes the sets of sums have only `0` and `n` in common, then `f` is
    -- irreducible over the rational numbers
    (∀ T : Set ℕ, (∀ p ∈ T, p.Prime ∧ ¬ (p : ℤ) ∣ f.leadingCoeff) →
      ∀ (r : ℕ → ℕ) (q : ∀ p, Fin (r p) → (ZMod p)[X]), (∀ p ∈ T, Lists p f (q p)) →
        (∀ d, (∀ p ∈ T, d ∈ degreeSums (q p)) → d = 0 ∨ d = f.natDegree) →
          Irreducible (f.map (algebraMap ℤ ℚ))) := by
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at hn
  refine ⟨fun p hp hl => ?_, fun T hT r q hq h => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    refine ⟨exists_factors hl, fun r q hq g hg => ?_⟩
    have := degree_mem f0 hg hl
    rwa [S_eq q hq.1 hq.2] at this
  · refine irreducible_of_common hn T (fun p hp => (hT p hp).2) fun d hd => h d fun p hp => ?_
    have : Fact p.Prime := ⟨(hT p hp).1⟩
    have h' := hd p hp
    rwa [S_eq (q p) (hq p hp).1 (hq p hp).2] at h'

end Arche.Developments.TwoWitnesses.Claim2
