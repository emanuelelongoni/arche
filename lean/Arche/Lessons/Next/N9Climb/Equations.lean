import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Finitely many of the equations say everything

Certificate for `ring.climb.equations.proof`.
-/

set_option autoImplicit false

open MvPolynomial

namespace Arche.Lessons.Next.N9Climb.Equations

/-- The common zeros in `Lⁿ` of a set of polynomials over `R`, for a homomorphism `φ : R → L`. -/
def zeros {R L : Type*} [CommRing R] [CommRing L] (φ : R →+* L) {n : ℕ}
    (S : Set (MvPolynomial (Fin n) R)) : Set (Fin n → L) :=
  {c | ∀ s ∈ S, eval₂ φ c s = 0}

/-- Step 1.  In a commutative ring in which `(S)` has a finite list of generators, some finite part of
`S` generates `(S)`. -/
theorem finite_part {P : Type*} [CommRing P] {S : Set P} (h : (Ideal.span S).FG) :
    ∃ T : Finset P, (T : Set P) ⊆ S ∧ Ideal.span (T : Set P) = Ideal.span S := by
  classical
  obtain ⟨g, hg⟩ := h
  -- each generator uses finitely many members of `S`
  have uses : ∀ x : g, ∃ T : Finset P, (T : Set P) ⊆ S ∧ (x : P) ∈ Ideal.span (T : Set P) :=
    fun x => Submodule.mem_span_finite_of_mem_span
      (show (x : P) ∈ Ideal.span S from hg ▸ Ideal.subset_span x.2)
  choose T hT hx using uses
  have sub : ((Finset.univ.biUnion T : Finset P) : Set P) ⊆ S := by
    intro t ht
    obtain ⟨x, -, hxt⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ht)
    exact hT x hxt
  refine ⟨Finset.univ.biUnion T, sub, le_antisymm (Ideal.span_mono sub) ?_⟩
  -- `(S) = (g₁, …, g_k) ⊆ (T)`
  rw [← hg]
  refine Ideal.span_le.mpr fun x hxg => Ideal.span_mono ?_ (hx ⟨x, hxg⟩)
  exact fun t ht => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, ht⟩)

/-- Step 2.  A finite part that generates the same ideal has the same zeros. -/
theorem same_zeros {R L : Type*} [CommRing R] [CommRing L] (φ : R →+* L) {n : ℕ}
    {S : Set (MvPolynomial (Fin n) R)} {T : Finset (MvPolynomial (Fin n) R)}
    (hT : (T : Set (MvPolynomial (Fin n) R)) ⊆ S)
    (h : Ideal.span (T : Set (MvPolynomial (Fin n) R)) = Ideal.span S) :
    zeros φ (T : Set (MvPolynomial (Fin n) R)) = zeros φ S := by
  refine Set.Subset.antisymm (fun c hc s hs => ?_) fun c hc t ht => hc t (hT ht)
  have hs' : s ∈ Ideal.span (T : Set (MvPolynomial (Fin n) R)) := h ▸ Ideal.subset_span hs
  -- `s = ∑ q_t t`
  obtain ⟨q, -, rfl⟩ := Submodule.mem_span_finset.mp hs'
  rw [eval₂_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [smul_eq_mul, eval₂_mul, hc t ht, mul_zero]

/-- `ring.climb.equations.proof`.  A set `S` of polynomials in `n` variables over a commutative
Noetherian ring has a finite subset `T` with the same ideal, and `T` has the same common zeros as `S` in
`Lⁿ`, for every commutative ring `L` with a homomorphism from `R`. -/
theorem equations (R : Type*) [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (S : Set (MvPolynomial (Fin n) R)) :
    ∃ T : Finset (MvPolynomial (Fin n) R), (T : Set (MvPolynomial (Fin n) R)) ⊆ S ∧
      Ideal.span (T : Set (MvPolynomial (Fin n) R)) = Ideal.span S ∧
      ∀ (L : Type*) [CommRing L] (φ : R →+* L),
        zeros φ (T : Set (MvPolynomial (Fin n) R)) = zeros φ S := by
  obtain ⟨T, hT, h⟩ := finite_part (IsNoetherian.noetherian (Ideal.span S))
  exact ⟨T, hT, h, fun L _ φ => same_zeros φ hT h⟩

end Arche.Lessons.Next.N9Climb.Equations
