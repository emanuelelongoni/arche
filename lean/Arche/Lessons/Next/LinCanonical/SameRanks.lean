import Arche.Lessons.Next.LinCanonical.RankCount
import Arche.Lessons.ModulesPid.RationalForm

/-! The ranks of polynomials in two matrices decide whether the matrices are similar. From
`ModulesPid.RationalForm` only definitions (companion blocks, lists of polynomials, similarity) and
elementary facts about block matrices are used, and not the theorem about modules. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.LinCanonical.SameRanks
open Module Polynomial Matrix
open Arche.Lessons.First.L2Annihilate.Equation Arche.Lessons.First.L2Annihilate.Vector
open Arche.Lessons.Next.LinCanonical.Split Arche.Lessons.Next.LinCanonical.RankCount
open Arche.Lessons.ModulesPid.RationalForm
  (Factors Idx normal block Similar characteristic inBasis)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A column of the block diagonal matrix with the companion matrices of a list. -/
lemma column (s : Factors K) (w : Idx s → V) (i : Fin s.k) (j : Fin (s.d i)) :
    ∑ p, normal s p ⟨i, j⟩ • w p = if h : j.val + 1 < s.d i then w ⟨i, ⟨j.val + 1, h⟩⟩
      else -∑ l : Fin (s.d i), (s.f i).coeff l • w ⟨i, l⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [normal, blockDiagonal'_apply_eq, block, of_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨j.val + 1, h⟩]
      · simp
      · intro l _ hl
        rw [ite_eq_right (fun e => hl (Fin.ext e)), zero_smul]
      · simp
    · simp [neg_smul, Finset.sum_neg_distrib]
  · intro l _ hl
    exact Finset.sum_eq_zero fun x _ => by
      rw [normal, blockDiagonal'_apply_ne _ _ _ hl, zero_smul]
  · simp

/-- The matrix of a cyclic piece is a companion matrix: pieces as in lin.canonical.split-cyclic
give a basis with a block diagonal matrix. -/
lemma basis_of_pieces {T : End K V} {k : ℕ} {u : Fin (k + 1) → V} {f : Fin (k + 1) → K[X]}
    (h : Pieces T k u f) :
    ∃ (s : Factors K) (d : Basis (Idx s) K V), LinearMap.toMatrix d d T = normal s := by
  let s : Factors K := ⟨k + 1, fun i => (f i).natDegree, f, fun _ => rfl, fun i => by
    by_contra h0
    have e : f i = 1 := (h.minimal i).1.natDegree_eq_zero.mp (by omega)
    exact h.first ((h.minimal 0).1.eq_one_of_isUnit
      (isUnit_of_dvd_one (e ▸ h.chain 0 i (Fin.zero_le i)))), fun i => (h.minimal i).1, h.chain⟩
  let b (i : Fin (k + 1)) : Basis (Fin (f i).natDegree) K (cyc T (u i)) :=
    (Basis.span (independent (h.minimal i))).map
      (LinearEquiv.ofEq _ _ (span_eq (h.minimal i)).symm)
  have hb (i) (j) : (b i j : V) = (T ^ (j : ℕ)) (u i) := by
    simp only [b, Basis.map_apply]
    exact congrArg Subtype.val (Basis.span_apply (independent (h.minimal i)) j)
  let d : Basis (Idx s) K V := h.internal.collectedBasis b
  have hd (i) (j : Fin (f i).natDegree) : d ⟨i, j⟩ = (T ^ (j : ℕ)) (u i) := by
    rw [← hb]; exact congrFun (h.internal.collectedBasis_coe b) ⟨i, j⟩
  refine ⟨s, d, ?_⟩
  rw [← LinearMap.toMatrix_toLin d d (normal s)]
  congr 1
  refine d.ext ?_
  rintro ⟨i, j⟩
  rw [Matrix.toLin_self, column]
  have next : T (d ⟨i, j⟩) = (T ^ (j.val + 1)) (u i) := by
    rw [hd, pow_succ', mul_apply_eq_comp]
  rw [next]
  split_ifs with hj
  · exact (hd i ⟨j.val + 1, hj⟩).symm
  · have e : j.val + 1 = (f i).natDegree := le_antisymm j.isLt (not_lt.mp hj)
    have kill := (h.minimal i).2.1
    rw [aeval_eq_sum_range, Finset.sum_range_succ, (h.minimal i).1.coeff_natDegree, one_smul,
      LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_range] at kill
    rw [e, eq_neg_of_add_eq_zero_right kill]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [LinearMap.smul_apply]; exact congrArg _ (hd i l).symm

/-- Conversely a basis with such a matrix gives cyclic pieces with the polynomials of the list. -/
lemma pieces_of_basis [FiniteDimensional K V] {T : End K V} (s : Factors K)
    (d : Basis (Idx s) K V) (h : LinearMap.toMatrix d d T = normal s) :
    (∀ i, VectorMinimal T (d ⟨i, ⟨0, s.pos i⟩⟩) (s.f i)) ∧
      DirectSum.IsInternal fun i => cyc T (d ⟨i, ⟨0, s.pos i⟩⟩) := by
  have act (i) (j : Fin (s.d i)) := (Matrix.toLin_self d d (normal s) ⟨i, j⟩).trans (column s d i j)
  rw [← h, Matrix.toLin_toMatrix] at act
  have pow (i) (j : ℕ) (hj : j < s.d i) : (T ^ j) (d ⟨i, ⟨0, s.pos i⟩⟩) = d ⟨i, ⟨j, hj⟩⟩ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih (by omega), act i ⟨j, by omega⟩, dite_eq_left hj]
  have expand (i) (p : K[X]) (hp : p.natDegree < s.d i) :
      aeval T p (d ⟨i, ⟨0, s.pos i⟩⟩) = ∑ l : Fin (s.d i), p.coeff l • d ⟨i, l⟩ := by
    rw [aeval_eq_sum_range' hp, LinearMap.sum_apply, Finset.sum_range]
    exact Finset.sum_congr rfl fun l _ => by rw [LinearMap.smul_apply, pow i l l.isLt]
  have minimal (i) : VectorMinimal T (d ⟨i, ⟨0, s.pos i⟩⟩) (s.f i) := by
    refine ⟨s.monic i, ?_, fun p hp hmon => ?_⟩
    · have hs := s.pos i
      have top : (T ^ s.d i) (d ⟨i, ⟨0, s.pos i⟩⟩) =
          -∑ l : Fin (s.d i), (s.f i).coeff l • d ⟨i, l⟩ := by
        obtain ⟨n, hn⟩ : ∃ n, s.d i = n + 1 := ⟨s.d i - 1, by omega⟩
        have step := act i ⟨n, by omega⟩
        rw [dite_eq_right (by simp [hn]), ← pow i n (by omega), ← mul_apply_eq_comp, ← pow_succ',
          ← hn] at step
        exact step
      have lead : (s.f i).coeff (s.d i) = 1 := by rw [← s.deg i]; exact (s.monic i).coeff_natDegree
      rw [aeval_eq_sum_range, s.deg i, Finset.sum_range_succ, lead, one_smul, LinearMap.add_apply,
        top, LinearMap.sum_apply, Finset.sum_range, add_neg_eq_zero]
      exact Finset.sum_congr rfl fun l _ => by rw [LinearMap.smul_apply, pow i l l.isLt]
    · by_contra lt
      rw [s.deg i, not_le] at lt
      rw [expand i p lt] at hp
      have li : LinearIndependent K fun l : Fin (s.d i) => d ⟨i, l⟩ :=
        d.linearIndependent.comp (fun l => ⟨i, l⟩) fun a b hab => by simpa using hab
      have := Fintype.linearIndependent_iff.mp li (fun l => p.coeff l) hp ⟨p.natDegree, lt⟩
      rw [show p.coeff p.natDegree = 1 from hmon.coeff_natDegree] at this
      exact one_ne_zero this
  refine ⟨minimal, ?_⟩
  have top : ⨆ i, cyc T (d ⟨i, ⟨0, s.pos i⟩⟩) = ⊤ := by
    rw [eq_top_iff, ← d.span_eq, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem i (mem_cyc.mpr ⟨X ^ j.val, ?_⟩)
    rw [map_pow, aeval_X, pow i j j.isLt]
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_of_dfinsupp_lsum_injective _ ?_, top⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr ?_
  · refine (finrank_directSum K fun i => cyc T (d ⟨i, ⟨0, s.pos i⟩⟩)).trans ?_
    rw [finrank_eq_card_basis d, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show finrank K (cyc T _) = _ from dimension (minimal i), s.deg, Fintype.card_fin]
  · rw [← LinearMap.range_eq_top, ← Submodule.iSup_eq_range_dfinsupp_lsum]; exact top

/-- If a property of the members passes to later members, then it belongs to the last ones, and
their number says which they are. -/
lemma last_members {k : ℕ} {P : Fin k → Prop} (up : ∀ i j, i ≤ j → P i → P j) (i : Fin k) :
    P i ↔ k - i ≤ Nat.card {i // P i} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · intro hi
    rw [← Fin.card_Ici]
    exact Finset.card_le_card fun j hj => by simpa using up i j (Finset.mem_Ici.mp hj) hi
  · intro hle
    by_contra hi
    have := Finset.card_le_card (s := Finset.univ.filter fun j => P j) (t := Finset.Ioi i) fun j hj => by
      rw [Finset.mem_Ioi]
      by_contra hji
      exact hi (up j i (not_lt.mp hji) (Finset.mem_filter.mp hj).2)
    rw [Fin.card_Ioi] at this
    omega

lemma powers_iff (s : Factors K) (p : K[X]) (e : ℕ) (i : Fin s.k) :
    p ^ e ∣ s.f i ↔ s.k - i ≤ Nat.card {i // p ^ e ∣ s.f i} :=
  last_members (P := fun i => p ^ e ∣ s.f i) (fun i j hij hd => hd.trans (s.chain i j hij)) i

/-- Step 2, last part. The numbers of members that are divisible by the powers of irreducible
polynomials determine the list. -/
lemma list_unique {s t : Factors K} (h : ∀ p : K[X], Irreducible p → ∀ e, 1 ≤ e →
    Nat.card {i // p ^ e ∣ s.f i} = Nat.card {i // p ^ e ∣ t.f i}) : s = t := by
  -- no member is `1`, so neither list ends before the other
  have length {s t : Factors K} (h : ∀ p : K[X], Irreducible p → ∀ e, 1 ≤ e →
      Nat.card {i // p ^ e ∣ s.f i} = Nat.card {i // p ^ e ∣ t.f i}) : s.k ≤ t.k := by
    rcases Nat.eq_zero_or_pos s.k with h0 | h0
    · omega
    obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor
      (not_isUnit_of_natDegree_pos (s.f ⟨0, h0⟩) (by rw [s.deg]; exact s.pos _))
      (s.monic _).ne_zero
    have h1 := (powers_iff s p 1 ⟨0, h0⟩).mp (by rwa [pow_one])
    rw [h p hp 1 le_rfl] at h1
    have h2 := Finite.card_subtype_le fun i => p ^ 1 ∣ t.f i
    rw [Nat.card_eq_fintype_card (α := Fin t.k), Fintype.card_fin] at h2
    simpa using h1.trans h2
  have hk := le_antisymm (length h) (length fun p hp e he => (h p hp e he).symm)
  have same (p : K[X]) (hp : Irreducible p) (e : ℕ) (i : Fin s.k) :
      p ^ e ∣ s.f i ↔ p ^ e ∣ t.f (Fin.cast hk i) := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    rw [powers_iff, powers_iff, h p hp e he, Fin.val_cast]
    omega
  have members (i : Fin s.k) : s.f i = t.f (Fin.cast hk i) := by
    refine monic_eq (s.monic _) (t.monic _) ?_ ?_
    · exact (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (s.monic _).ne_zero).mpr fun p hp =>
        emultiplicity_le_emultiplicity_iff.mpr fun e => (same p hp.irreducible e i).mp
    · exact (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (t.monic _).ne_zero).mpr fun p hp =>
        emultiplicity_le_emultiplicity_iff.mpr fun e => (same p hp.irreducible e i).mpr
  obtain ⟨k, a, f, ha, _, _, _⟩ := s
  obtain ⟨l, b, g, hb, _, _, _⟩ := t
  change k = l at hk
  subst hk
  have hf : f = g := funext members
  subst hf
  have hab : a = b := funext fun i => (ha i).symm.trans (hb i)
  subst hab
  rfl

/-- The exponent of `p` in the product of a list is the sum over `e` of the number of members that
`p^e` divides. -/
lemma exponent_product {k N : ℕ} {f : Fin k → K[X]} (f0 : ∀ i, f i ≠ 0)
    (deg : ∀ i, (f i).natDegree ≤ N) {p : K[X]} (hp : Irreducible p) :
    emultiplicity p (∏ i, f i) = ((∑ e ∈ Finset.Icc 1 N, Nat.card {i // p ^ e ∣ f i} : ℕ) : ℕ∞) := by
  classical
  have fin (i) : FiniteMultiplicity p (f i) := FiniteMultiplicity.of_prime_left hp.prime (f0 i)
  have small (i) : multiplicity p (f i) ≤ N := by
    have := natDegree_le_of_dvd (pow_multiplicity_dvd p (f i)) (f0 i)
    rw [natDegree_pow] at this
    exact (Nat.le_mul_of_pos_right _ hp.natDegree_pos).trans (this.trans (deg i))
  have one (i) : multiplicity p (f i) = ∑ e ∈ Finset.Icc 1 N, if p ^ e ∣ f i then 1 else 0 := by
    rw [← Finset.card_filter]
    have : (Finset.Icc 1 N).filter (fun e => p ^ e ∣ f i) =
        Finset.Icc 1 (multiplicity p (f i)) := by
      ext e
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, (fin i).pow_dvd_iff_le_multiplicity]
      have := small i
      omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Finset.emultiplicity_prod hp.prime]
  simp_rw [fun i => (fin i).emultiplicity_eq_multiplicity]
  rw [← Nat.cast_sum, Finset.sum_congr rfl fun i _ => one i, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma aeval_mulVecLin (A : Matrix ι ι K) (h : K[X]) :
    aeval A.mulVecLin h = (aeval A h).mulVecLin :=
  aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := ι)).toAlgHom A h

/-- Splitting into cyclic pieces, for matrices. -/
lemma exists_list [Nonempty ι] (A : Matrix ι ι K) : ∃ s : Factors K, Similar A (normal s) := by
  obtain ⟨k, u, f, h⟩ := pieces A.mulVecLin
  obtain ⟨s, d, hd⟩ := basis_of_pieces h
  refine ⟨s, ?_⟩
  have := (inBasis A.mulVecLin (Pi.basisFun K ι) s).mp ⟨d, hd⟩
  rwa [show LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) A.mulVecLin = A from
    Matrix.toMatrix'_mulVecLin A] at this

/-- The list of a matrix has the characteristic polynomial as its product, and the ranks count its
members. -/
lemma list_facts {A : Matrix ι ι K} {s : Factors K} (h : Similar A (normal s)) :
    A.charpoly = ∏ i, s.f i ∧ (∀ i, (s.f i).natDegree ≤ Fintype.card ι) ∧
    ∀ p : K[X], Irreducible p → ∀ e, 1 ≤ e → (aeval A p ^ (e - 1)).rank =
      (aeval A p ^ e).rank + Nat.card {i // p ^ e ∣ s.f i} * p.natDegree := by
  obtain ⟨d, hd⟩ := (inBasis A.mulVecLin (Pi.basisFun K ι) s).mpr
    (by rwa [show LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) A.mulVecLin = A from
      Matrix.toMatrix'_mulVecLin A])
  have prod : A.charpoly = ∏ i, s.f i := by
    rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix _ d, hd, characteristic]
  refine ⟨prod, fun i => ?_, fun p hp e he => ?_⟩
  · rw [← A.charpoly_natDegree_eq_dim, prod]
    exact natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      (Finset.prod_ne_zero_iff.mpr fun j _ => (s.monic j).ne_zero)
  · obtain ⟨hm, hV⟩ := pieces_of_basis s d hd
    have := count hV hm hp he
    rw [← map_pow, ← map_pow, aeval_mulVecLin, aeval_mulVecLin, map_pow, map_pow,
      finrank_range_mulVecLin, finrank_range_mulVecLin] at this
    exact this

/-- Step 2. Condition (c) gives equal lists. -/
lemma lists_agree {A B : Matrix ι ι K} {s t : Factors K} (a : Similar A (normal s))
    (b : Similar B (normal t))
    (h : ∀ p : K[X], Irreducible p → p ∣ A.charpoly → ∀ e, 1 ≤ e → e ≤ Fintype.card ι →
      (aeval A p ^ e).rank = (aeval B p ^ e).rank) : s = t := by
  obtain ⟨prodA, degA, countA⟩ := list_facts a
  obtain ⟨prodB, degB, countB⟩ := list_facts b
  -- the irreducible factors of the characteristic polynomial of `A`
  have factor (p : K[X]) (hp : Irreducible p) (hd : p ∣ A.charpoly) (e : ℕ) (he : 1 ≤ e)
      (hn : e ≤ Fintype.card ι) :
      Nat.card {i // p ^ e ∣ s.f i} = Nat.card {i // p ^ e ∣ t.f i} := by
    have h1 := countA p hp e he
    have h2 := countB p hp e he
    have before : (aeval A p ^ (e - 1)).rank = (aeval B p ^ (e - 1)).rank := by
      rcases Nat.eq_zero_or_pos (e - 1) with h0 | h0
      · rw [h0, pow_zero, pow_zero]
      · exact h p hp hd _ h0 (by omega)
    rw [before, h p hp hd e he hn] at h1
    exact Nat.eq_of_mul_eq_mul_right hp.natDegree_pos (by omega)
  -- the characteristic polynomials agree
  have nonzero (s : Factors K) (i) : s.f i ≠ 0 := (s.monic i).ne_zero
  have dvd : A.charpoly ∣ B.charpoly := by
    refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le A.charpoly_monic.ne_zero).mpr
      fun p hp => ?_
    by_cases hd : p ∣ A.charpoly
    · rw [prodA, prodB, exponent_product (nonzero s) degA hp.irreducible,
        exponent_product (nonzero t) degB hp.irreducible]
      refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun e he => ?_))
      rw [Finset.mem_Icc] at he
      exact factor p hp.irreducible hd e he.1 he.2
    · rw [emultiplicity_eq_zero.mpr hd]; exact zero_le
  have char : A.charpoly = B.charpoly :=
    (eq_of_monic_of_dvd_of_natDegree_le A.charpoly_monic B.charpoly_monic dvd
      (by rw [A.charpoly_natDegree_eq_dim, B.charpoly_natDegree_eq_dim])).symm
  refine list_unique fun p hp e he => ?_
  have none (s : Factors K) (hs : ∀ i, ¬ p ^ e ∣ s.f i) : Nat.card {i // p ^ e ∣ s.f i} = 0 := by
    have : IsEmpty {i // p ^ e ∣ s.f i} := ⟨fun i => hs i.1 i.2⟩
    exact Nat.card_of_isEmpty
  by_cases hd : p ∣ A.charpoly
  · by_cases hn : e ≤ Fintype.card ι
    · exact factor p hp hd e he hn
    · -- the degrees are too small
      have big (s : Factors K) (deg : ∀ i, (s.f i).natDegree ≤ Fintype.card ι) (i) :
          ¬ p ^ e ∣ s.f i := fun hdvd => by
        have h1 := natDegree_le_of_dvd hdvd (nonzero s i)
        rw [natDegree_pow] at h1
        exact hn ((Nat.le_mul_of_pos_right _ hp.natDegree_pos).trans (h1.trans (deg i)))
      rw [none s (big s degA), none t (big t degB)]
  · have out (s : Factors K) (hs : A.charpoly = ∏ i, s.f i) (i) : ¬ p ^ e ∣ s.f i := fun hdvd =>
      hd (hs ▸ ((dvd_pow_self p (by omega)).trans hdvd).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    rw [none s (out s prodA), none t (out t (char.trans prodB))]

/-- Similarity in terms of one invertible matrix. -/
lemma similar_iff (A B : Matrix ι ι K) :
    Similar A B ↔ ∃ P : GL ι K, B = (P⁻¹ : GL ι K).val * A * P.val := by
  constructor
  · rintro ⟨P, Q, l, r, e⟩
    refine ⟨⟨P, Q, l, r⟩, ?_⟩
    change B = Q * A * P
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, r, Matrix.one_mul]
  · rintro ⟨P, rfl⟩
    exact ⟨P.val, (P⁻¹ : GL ι K).val, P.mul_inv, P.inv_mul, by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul]⟩

/-- Step 1. Similar matrices have equal ranks. -/
lemma rank_similar {A : Matrix ι ι K} (P : GL ι K) (h : K[X]) :
    (aeval ((P⁻¹ : GL ι K).val * A * P.val) h).rank = (aeval A h).rank := by
  have conj : aeval ((P⁻¹ : GL ι K).val * A * P.val) h =
      (P⁻¹ : GL ι K).val * aeval A h * P.val := by
    induction h using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
    | monomial n a =>
      rw [aeval_monomial, aeval_monomial, Units.conj_pow', ← Algebra.smul_def, ← Algebra.smul_def,
        mul_smul_comm, smul_mul_assoc]
  rw [conj, rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit),
    rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp P⁻¹.isUnit)]

/-- Step 3. Condition (c) implies that the matrices are similar. -/
theorem similar_of_ranks [Nonempty ι] {A B : Matrix ι ι K}
    (h : ∀ p : K[X], Irreducible p → p ∣ A.charpoly → ∀ e, 1 ≤ e → e ≤ Fintype.card ι →
      (aeval A p ^ e).rank = (aeval B p ^ e).rank) : Similar A B := by
  obtain ⟨s, a⟩ := exists_list A
  obtain ⟨t, b⟩ := exists_list B
  obtain rfl := lists_agree a b h
  exact a.trans b.symm

/-- lin.canonical.same-ranks.proof. For `n × n` matrices over a field with `n ≥ 1` these are
equivalent: (a) `B = P⁻¹AP` for an invertible `P`; (b) `h(A)` and `h(B)` have the same rank for
every polynomial `h`; (c) `p(A)^e` and `p(B)^e` have the same rank for every irreducible factor `p`
of the characteristic polynomial of `A` and `1 ≤ e ≤ n`. -/
theorem sameRanks {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) K) :
    List.TFAE [
      ∃ P : GL (Fin n) K, B = (P⁻¹ : GL (Fin n) K).val * A * P.val,
      ∀ h : K[X], (aeval A h).rank = (aeval B h).rank,
      ∀ p : K[X], Irreducible p → p ∣ A.charpoly → ∀ e, 1 ≤ e → e ≤ n →
        (aeval A p ^ e).rank = (aeval B p ^ e).rank] := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  tfae_have 1 → 2 := by
    rintro ⟨P, rfl⟩ h
    exact (rank_similar P h).symm
  tfae_have 2 → 3 := fun h p _ _ e _ _ => by rw [← map_pow, ← map_pow]; exact h (p ^ e)
  tfae_have 3 → 1 := fun h => (similar_iff A B).mp
    (similar_of_ranks fun p hp hd e he hle => h p hp hd e he (by simpa using hle))
  tfae_finish

end Arche.Lessons.Next.LinCanonical.SameRanks
