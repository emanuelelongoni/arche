import Arche.Lessons.Next.LinCanonical.SameRanks
import Arche.Lessons.Rank.Extension

/-! The rational normal form by splitting off cyclic pieces and counting them by ranks. The
definitions (companion blocks, lists of polynomials, the block diagonal matrix) and its minimal and
characteristic polynomial come from `ModulesPid.RationalForm`; the theorem about modules is not
used. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.LinCanonical.RationalForm
open Module Polynomial Matrix
open Arche.Lessons.Next.LinCanonical.Split Arche.Lessons.Next.LinCanonical.RankCount
open Arche.Lessons.Next.LinCanonical.SameRanks
open Arche.Lessons.ModulesPid.RationalForm (Factors Idx normal Similar inBasis operatorPolys)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `s` is a list of polynomials for `T` as in part (a): monic polynomials of positive degree, each
dividing the later ones, such that `T` has in some basis the block diagonal matrix with their
companion matrices. -/
def IsList (T : End K V) (s : Factors K) : Prop :=
  ∃ d : Basis (Idx s) K V, LinearMap.toMatrix d d T = normal s

/-- Step 1. There is a list. -/
lemma list_exists [FiniteDimensional K V] [Nontrivial V] (T : End K V) : ∃ s, IsList T s := by
  obtain ⟨k, u, f, h⟩ := pieces T
  exact basis_of_pieces h

/-- Step 2. No other list belongs to `T`, because ranks count the members. -/
lemma only_one [FiniteDimensional K V] {T : End K V} {s t : Factors K} (hs : IsList T s)
    (ht : IsList T t) : s = t := by
  obtain ⟨d, hd⟩ := hs
  obtain ⟨d', hd'⟩ := ht
  obtain ⟨ms, Vs⟩ := pieces_of_basis s d hd
  obtain ⟨mt, Vt⟩ := pieces_of_basis t d' hd'
  refine list_unique fun p hp e he => Nat.eq_of_mul_eq_mul_right hp.natDegree_pos ?_
  have h1 := count Vs ms hp he
  have h2 := count Vt mt hp he
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma isList_iff (A : Matrix ι ι K) (s : Factors K) :
    IsList A.mulVecLin s ↔ Similar A (normal s) := by
  have := inBasis A.mulVecLin (Pi.basisFun K ι) s
  rwa [show LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) A.mulVecLin = A from
    Matrix.toMatrix'_mulVecLin A] at this

/-- Step 3. Two matrices are similar exactly when they have the same list. -/
lemma similar_iff_list {A B : Matrix ι ι K} {s t : Factors K} (a : IsList A.mulVecLin s)
    (b : IsList B.mulVecLin t) : Similar A B ↔ s = t := by
  constructor
  · intro h
    exact only_one a ((isList_iff A t).mpr (h.trans ((isList_iff B t).mp b)))
  · rintro rfl
    exact ((isList_iff A s).mp a).trans ((isList_iff B s).mp b).symm

lemma similar_of_all_ranks {A B : Matrix ι ι K}
    (h : ∀ p : K[X], (aeval A p).rank = (aeval B p).rank) : Similar A B := by
  rcases isEmpty_or_nonempty ι with h0 | h0
  · exact ⟨1, 1, one_mul 1, one_mul 1, Subsingleton.elim _ _⟩
  · exact similar_of_ranks fun p _ _ e _ _ => by rw [← map_pow, ← map_pow]; exact h (p ^ e)

lemma aeval_map {L : Type*} [Field L] (φ : K →+* L) (A : Matrix ι ι K) (h : K[X]) :
    aeval (A.map φ) (h.map φ) = (aeval A h).map φ := by
  change _ = φ.mapMatrix (aeval A h)
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [map_monomial, aeval_monomial, aeval_monomial, map_mul, map_pow]
    congr 1
    ext i j
    simp [Matrix.algebraMap_matrix_apply, apply_ite φ]

/-- Step 4. A larger field changes nothing. -/
lemma descend {n : ℕ} {L : Type*} [Field L] (φ : K →+* L) {A B : Matrix (Fin n) (Fin n) K}
    (h : Similar (A.map φ) (B.map φ)) : Similar A B := by
  obtain ⟨P, hP⟩ := (similar_iff _ _).mp h
  refine similar_of_all_ranks fun p => ?_
  rw [(Rank.Extension.extension φ (aeval A p)).1, (Rank.Extension.extension φ (aeval B p)).1,
    ← aeval_map, ← aeval_map, hP, rank_similar]

/-- Step 5. The transpose. -/
lemma transpose (A : Matrix ι ι K) : Similar A Aᵀ := by
  refine similar_of_all_ranks fun p => ?_
  have : aeval Aᵀ p = (aeval A p)ᵀ := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, transpose_add]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, transpose_smul,
        transpose_pow]
  rw [this, rank_transpose]

/-- mod.pid.rational-form.proof-by-ranks. (a) An operator on a space of finite dimension `n ≥ 1` has
exactly one list; its last member is the minimal polynomial and its product the characteristic
polynomial. (b) Two `n × n` matrices are similar exactly when they have the same list. (c) Matrices
that are similar over a larger field are similar. (d) A matrix is similar to its transpose. -/
theorem rationalForm (K : Type*) [Field K] :
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : End K V),
      1 ≤ finrank K V → (∃! s, IsList T s) ∧
        ∀ s, IsList T s → (∃ j : Fin s.k, (∀ i, i ≤ j) ∧ minpoly K T = s.f j) ∧
          T.charpoly = ∏ i, s.f i) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ A B : Matrix (Fin n) (Fin n) K,
      (∃ P : GL (Fin n) K, B = (P⁻¹ : GL (Fin n) K).val * A * P.val) ↔
        ∃ s, IsList A.mulVecLin s ∧ IsList B.mulVecLin s) ∧
    (∀ (L : Type*) [Field L] (φ : K →+* L) (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      (∃ P : GL (Fin n) L, B.map φ = (P⁻¹ : GL (Fin n) L).val * A.map φ * P.val) →
        ∃ P : GL (Fin n) K, B = (P⁻¹ : GL (Fin n) K).val * A * P.val) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      ∃ P : GL (Fin n) K, Aᵀ = (P⁻¹ : GL (Fin n) K).val * A * P.val) := by
  refine ⟨fun V _ _ _ T hV => ?_, fun n hn A B => ?_, fun L _ φ n A B h => ?_, fun n A => ?_⟩
  · have : Nontrivial V := nontrivial_of_finrank_pos hV
    obtain ⟨s, hs⟩ := list_exists T
    exact ⟨⟨s, hs, fun t ht => only_one ht hs⟩, fun t ⟨d, hd⟩ => operatorPolys T t d hd⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [← similar_iff]
    obtain ⟨s, a⟩ := list_exists A.mulVecLin
    obtain ⟨t, b⟩ := list_exists B.mulVecLin
    constructor
    · intro h
      exact ⟨s, a, (similar_iff_list a b).mp h ▸ b⟩
    · rintro ⟨r, ha, hb⟩
      exact (similar_iff_list ha hb).mpr rfl
  · exact (similar_iff _ _).mp (descend φ ((similar_iff _ _).mpr h))
  · exact (similar_iff _ _).mp (transpose A)

end Arche.Lessons.Next.LinCanonical.RationalForm
