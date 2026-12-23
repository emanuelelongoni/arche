import Mathlib

open Polynomial Module IntermediateField Complex
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.GaloisAlgebra

attribute [-instance] Complex.isAlgClosed Module.complexToReal Algebra.complexToReal

-- Step 1. Odd-degree extensions and complex square roots.
lemma oddDegree (K : Type*) [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K]
    (h : Odd (finrank ℝ K)) : finrank ℝ K = 1 := by
  apply (finrank_eq_one_iff_of_ne_zero' (1 : K) one_ne_zero).mpr
  intro x
  have hx := IsIntegral.of_finite ℝ x
  have dvd := Module.finrank_dvd_finrank_right ℝ ℝ⟮x⟯ K
  rw [IntermediateField.adjoin.finrank hx] at dvd
  have ho : Odd (minpoly ℝ x).natDegree := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans dvd))
  obtain ⟨y,hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  exact ⟨y, by rw [Algebra.smul_def, mul_one, minpoly.root hx hy]⟩

lemma polarSquare (z : ℂ) : ∃ w : ℂ, w^2 = z := by
  refine ⟨(Real.sqrt ‖z‖ : ℂ) * Complex.exp (arg z * I / 2), ?_⟩
  rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (norm_nonneg _), sq, ← Complex.exp_add,
    add_halves, norm_mul_exp_arg_mul_I]

lemma noQuadratic (K : Type*) [Field K] [Algebra ℂ K] [FiniteDimensional ℂ K]
    (h : finrank ℂ K = 2) : False := by
  let inst : Algebra.IsQuadraticExtension ℂ K := ⟨h⟩
  have prim : (primitiveRoots (finrank ℂ K) ℂ).Nonempty := by
    rw [h]
    exact ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  obtain ⟨x, ⟨z,hz⟩, gen⟩ := exists_root_adjoin_eq_top_of_isCyclic ℂ K prim
  obtain ⟨w,hw⟩ := polarSquare z
  rw [h, ← hw, map_pow] at hz
  have base : x ∈ (⊥ : IntermediateField ℂ K) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with e|e
    · exact ⟨w,e⟩
    · exact ⟨-w, by change algebraMap ℂ K (-w) = x; rw [map_neg, e, neg_neg]⟩
  have one := finrank_adjoin_simple_eq_one_iff.mpr base
  rw [gen, IntermediateField.finrank_top', h] at one
  contradiction

lemma fixedIndex {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (S : Subgroup Gal(E/F)) :
    finrank F (fixedField S) = S.index := by
  rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]

-- Step 2. A Sylow subgroup has odd index, hence index one.
lemma twoPower (E : Type*) [Field E] [Algebra ℝ E] [FiniteDimensional ℝ E]
    [IsGalois ℝ E] : ∃ n : ℕ, Nat.card Gal(E/ℝ) = 2^n := by
  let S : Sylow 2 Gal(E/ℝ) := default
  let T : Subgroup Gal(E/ℝ) := S
  have odd : Odd (finrank ℝ (fixedField T)) := by
    rw [fixedIndex, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact S.not_dvd_index
  have idx := oddDegree _ odd
  rw [fixedIndex] at idx
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.isPGroup
  refine ⟨n, ?_⟩
  rw [← T.card_mul_index, idx, mul_one]
  exact hn

-- Step 3. A nontrivial group above ℂ would have an index-two subgroup.
lemma trivialTop (E : Type*) [Field E] [Algebra ℝ E] [Algebra ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] [IsGalois ℝ E] : finrank ℂ E = 1 := by
  let fd : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  let gal : IsGalois ℂ E := IsGalois.tower_top_of_isGalois ℝ ℂ E
  obtain ⟨n, hn⟩ := twoPower E
  have dvd : Nat.card Gal(E/ℂ) ∣ 2^n := by
    rw [← hn, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank]
    exact Module.finrank_dvd_finrank_left ℝ ℂ E
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  cases k with
  | zero => rw [← IsGalois.card_aut_eq_finrank, hk, pow_zero]
  | succ k =>
    rw [pow_succ] at hk
    obtain ⟨T, ht⟩ := Sylow.exists_subgroup_card_pow_prime 2
      (show 2^k ∣ Nat.card Gal(E/ℂ) by rw [hk]; exact dvd_mul_right _ _)
    have idx := T.card_mul_index
    rw [ht, hk] at idx
    exact (noQuadratic (fixedField T) ((fixedIndex T).trans
      (Nat.eq_of_mul_eq_mul_left (by positivity) idx))).elim

lemma realProduct (p : ℂ[X]) : ∃ q : ℝ[X], q.map (algebraMap ℝ ℂ) =
    p * p.map (starRingEnd ℂ) := by
  let σ := starRingEnd ℂ
  have inv : σ.comp σ = RingHom.id ℂ := by ext z; simp [σ]
  have sym : (p * p.map σ).map σ = p * p.map σ := by
    rw [Polynomial.map_mul, Polynomial.map_map, inv, Polynomial.map_id, mul_comm]
  apply (Polynomial.mem_map_range (algebraMap ℝ ℂ)).mpr
  intro n
  refine ⟨((p * p.map σ).coeff n).re, Complex.conj_eq_iff_re.mp ?_⟩
  simpa only [coeff_map] using congrArg (fun r : ℂ[X] => r.coeff n) sym

lemma getRoot {K : Type*} [Field K] {p : K[X]} (hs : p.Splits) (hp : p.natDegree ≠ 0) :
    ∃ x, p.eval x = 0 := by
  have d : p.degree ≠ 0 := degree_ne_of_natDegree_ne hp
  exact ⟨_, eval_rootOfSplits hs d⟩

/-- ana.complex.fundamental-algebra.proof-by-galois-theory. Split the real product,
embed ℂ using a root of X²+1, and descend a root through the degree-one extension. -/
theorem fundamental (p : ℂ[X]) (hp : 0 < p.natDegree) : ∃ z : ℂ, p.eval z = 0 := by
  obtain ⟨q,hq⟩ := realProduct p
  have nz : p ≠ 0 := by rintro rfl; simp at hp
  have nq : q ≠ 0 := by
    intro e
    rw [e, Polynomial.map_zero] at hq
    exact mul_ne_zero nz (Polynomial.map_ne_zero nz) hq.symm
  let r : ℝ[X] := (X^2 + C 1)*q
  let E := r.SplittingField
  let normal : Normal ℝ E := Normal.of_isSplittingField r
  let gal : IsGalois ℝ E := {}
  have split : (r.map (algebraMap ℝ E)).Splits := SplittingField.splits r
  have nr : r.map (algebraMap ℝ E) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero (X_pow_add_C_ne_zero (by decide : 0 < 2) 1) nq)
  unfold r at split nr
  rw [Polynomial.map_mul] at split nr
  have first := split.of_dvd nr (dvd_mul_right _ _)
  have second := split.of_dvd nr (dvd_mul_left _ _)
  obtain ⟨i,hi⟩ := getRoot first (by rw [natDegree_map, natDegree_X_pow_add_C]; decide)
  have hi' : i*i = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [sq] using hi
  let φ : ℂ →ₐ[ℝ] E := Complex.lift ⟨i, hi'⟩
  let alg : Algebra ℂ E := φ.toRingHom.toAlgebra
  let tower : IsScalarTower ℝ ℂ E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  rw [IsScalarTower.algebraMap_eq ℝ ℂ E, ← Polynomial.map_map, hq, Polynomial.map_mul] at second
  have sp := second.of_dvd (mul_ne_zero (Polynomial.map_ne_zero nz)
    (Polynomial.map_ne_zero (Polynomial.map_ne_zero nz))) (dvd_mul_right _ _)
  have one := trivialTop E
  obtain ⟨x,hx⟩ := getRoot sp (by rw [natDegree_map]; exact hp.ne')
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_ne_zero' (1:E) one_ne_zero).mp one x
  rw [Algebra.smul_def, mul_one] at hz
  rw [← hz, eval_map_apply] at hx
  exact ⟨z, (algebraMap ℂ E).injective (hx.trans (map_zero _).symm)⟩

