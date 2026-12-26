import Arche.Lessons.Next.N9Grid.Similar
import Arche.Lessons.Next.N9Grid.Equivalent
import Arche.Lessons.ModulesPid.SmithUnique
import Arche.Lessons.Rings.MonicGCD

/-!
# Similar or not, by minors (mod.grid.similar-minors)

`delta M k` is the ideal of the `k × k` minors. Rows and columns are chosen by all functions
`Fin k → Fin n`; repetitions and other orders only add zeros and signs.
-/

open Polynomial Matrix
open Arche.Lessons.ModulesPid.SmithUnique (delta transposed)

namespace Arche.Lessons.Next.N9Grid.SimilarMinors

variable {K : Type*} [Field K] {n : ℕ}

/-- `P A P⁻¹ = B` for an invertible matrix `P` over `K`. -/
def IsSimilar (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.val * A * P⁻¹.val = B

/-- Step 1. Similar means that `t I - A` and `t I - B` are equivalent, and minors decide that. -/
theorem step1 (A B : Matrix (Fin n) (Fin n) K) :
    IsSimilar A B ↔
      ∀ k, 1 ≤ k → k ≤ n → delta (charmatrix A) k = delta (charmatrix B) k := by
  rw [IsSimilar, Similar.similar, ← Similar.charmatrix_eq, ← Similar.charmatrix_eq]
  have h := Equivalent.equivalent_iff (charmatrix A) (charmatrix B)
  rw [min_self] at h
  exact h

/-- Step 2. Transposing changes no determinant, hence no ideal of minors. -/
theorem step2 (A : Matrix (Fin n) (Fin n) K) : IsSimilar A Aᵀ := by
  rw [step1]
  intro k _ _
  rw [charmatrix_transpose, transposed]

section Gcd
open Arche.MonicGCD

/-- The greatest common divisor of a list, one member after the other; it is monic or `0`. -/
noncomputable def gcdList (l : List K[X]) : K[X] := l.foldr d 0

lemma gcdList_span (l : List K[X]) : Ideal.span {gcdList l} = Ideal.span {x | x ∈ l} := by
  induction l with
  | nil => simp [gcdList]
  | cons a l ih =>
    change Ideal.span {d a (gcdList l)} = _
    rw [Arche.MonicGCD.span, Ideal.span_insert, ih, ← Ideal.span_union]
    congr 1
    ext x
    simp

lemma gcdList_map {L : Type*} [Field L] (i : K →+* L) (l : List K[X]) :
    (gcdList l).map i = gcdList (l.map (Polynomial.map i)) := by
  induction l with
  | nil => simp [gcdList]
  | cons a l ih =>
    change (d a (gcdList l)).map i = d (a.map i) (gcdList (l.map (Polynomial.map i)))
    rw [extend, ih]

lemma gcdList_monic (l : List K[X]) : gcdList l = 0 ∨ (gcdList l).Monic := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l =>
    change d a (gcdList l) = 0 ∨ (d a (gcdList l)).Monic
    by_cases h : a ≠ 0 ∨ gcdList l ≠ 0
    · exact Or.inr (monic h)
    · push Not at h
      rw [h.1, h.2]
      exact Or.inl (bothZero K).1

lemma gcdList_unique {l l' : List K[X]}
    (h : Ideal.span {gcdList l} = Ideal.span {gcdList l'}) : gcdList l = gcdList l' := by
  have a := Ideal.span_singleton_eq_span_singleton.mp h
  rcases gcdList_monic l with z | m
  · rw [z] at a ⊢
    exact (a.symm.eq_zero_iff.mpr rfl).symm
  · rcases gcdList_monic l' with z | m'
    · rw [z] at a ⊢
      exact a.eq_zero_iff.mpr rfl
    · exact eq_of_monic_of_associated m m' a

/-- The list of the `k × k` minors of `t I - A`. -/
noncomputable def minors (A : Matrix (Fin n) (Fin n) K) (k : ℕ) : List K[X] :=
  (Finset.univ : Finset ((Fin k → Fin n) × (Fin k → Fin n))).toList.map
    fun s => ((charmatrix A).submatrix s.1 s.2).det

/-- `d_k(A)` generates `Δ_k(A)`. -/
lemma minors_span (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    Ideal.span {gcdList (minors A k)} = delta (charmatrix A) k := by
  rw [gcdList_span, delta]
  congr 1
  ext x
  simp [minors]

lemma minors_map {L : Type*} [Field L] (i : K →+* L) (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (minors A k).map (Polynomial.map i) = minors (A.map i) k := by
  rw [minors, minors, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  have h : charmatrix (A.map i) = (charmatrix A).map (Polynomial.mapRingHom i) :=
    (charmatrix_map A i).symm ▸ rfl
  change Polynomial.mapRingHom i _ = _
  rw [RingHom.map_det, h]
  rfl

/-- Step 3. A larger field gives the same greatest common divisors. -/
theorem step3 {L : Type*} [Field L] (i : K →+* L) (A B : Matrix (Fin n) (Fin n) K)
    (h : IsSimilar (A.map i) (B.map i)) : IsSimilar A B := by
  rw [step1] at h ⊢
  intro k h1 hk
  have e := h k h1 hk
  rw [← minors_span, ← minors_span] at e
  have e := gcdList_unique e
  rw [← minors_map, ← minors_map, ← gcdList_map, ← gcdList_map] at e
  rw [← minors_span, ← minors_span, Polynomial.map_injective i i.injective e]

end Gcd

/-- mod.grid.similar-minors.proof. (a) The ideals of the minors of `t I - A` decide similarity over
a field. (b) A matrix is similar to its transpose. (c) Similarity over a larger field implies
similarity. -/
theorem similar_minors (A B : Matrix (Fin n) (Fin n) K) :
    ((∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.val * A * P⁻¹.val = B) ↔
      ∀ k, 1 ≤ k → k ≤ n →
        Ideal.span {x | ∃ r c : Fin k → Fin n, ((charmatrix A).submatrix r c).det = x} =
        Ideal.span {x | ∃ r c : Fin k → Fin n, ((charmatrix B).submatrix r c).det = x}) ∧
    (∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.val * A * P⁻¹.val = Aᵀ) ∧
    ∀ (L : Type*) [Field L] [Algebra K L],
      (∃ P : (Matrix (Fin n) (Fin n) L)ˣ,
        P.val * A.map (algebraMap K L) * P⁻¹.val = B.map (algebraMap K L)) →
      ∃ P : (Matrix (Fin n) (Fin n) K)ˣ, P.val * A * P⁻¹.val = B :=
  ⟨step1 A B, step2 A, fun _ _ _ h => step3 _ A B h⟩

end Arche.Lessons.Next.N9Grid.SimilarMinors
