import Arche.Lessons.Dimension.GoingDown
import Arche.Lessons.CommutativeRings.Dimension
import Arche.Lessons.CommutativeRings.Normalisation

/-!
The dimension of a finitely generated domain over a field, by comparison with a polynomial ring.
-/

namespace Arche.Lessons.Dimension.Transcendence
open Ideal MvPolynomial Shared

universe u v
variable {K : Type v} [Field K]

/-! ### Step 1: the dimension -/

/-- Noether's normalisation: `A` is integral over a polynomial ring `S` in `y 1, ..., y m`, and the
`y i` are a transcendence basis. -/
lemma normal_form (K : Type v) [Field K] (A : Type u) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] : ∃ (m : ℕ) (y : Fin m → A), IsTranscendenceBasis K y ∧
      Function.Injective (aeval (R := K) y) ∧ (aeval (R := K) y).toRingHom.IsIntegral := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  have gen : Algebra.adjoin K (Set.range fun i => f (X i)) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, show aeval (fun i => f (X i)) = f by ext i; simp]
    exact AlgHom.range_eq_top f |>.mpr hf
  obtain ⟨m, y, -, -, indep, int⟩ := CommutativeRings.Normalisation.normalise _ gen
  refine ⟨m, y, indep.isTranscendenceBasis_iff_isAlgebraic.mpr inferInstance, indep, ?_⟩
  have e : (aeval (R := K) y).toRingHom = (algebraMap (Algebra.adjoin K (Set.range y)) A).comp
      indep.aevalEquiv.toRingEquiv.toRingHom := by
    ext i <;> simp
  rw [e]
  exact (RingHom.isIntegral_of_surjective _ indep.aevalEquiv.surjective).trans _ _
    (algebraMap_isIntegral_iff.mpr int)

section
variable {A : Type u} [CommRing A] [IsDomain A] [Algebra K A]

/-- Two maximal independent systems have the same number of elements, and no independent system is
larger. -/
lemma le_of_basis {m n : ℕ} {y : Fin m → A} (hy : IsTranscendenceBasis K y) {x : Fin n → A}
    (hx : AlgebraicIndependent K x) : n ≤ m := by
  have h := hx.lift_cardinalMk_le_trdeg
  rw [← hy.lift_cardinalMk_eq_trdeg] at h
  simpa using h

/-- ring.dimension.transcendence.proof, Step 1: the dimension is the number of elements of any
transcendence basis. -/
theorem dim_of_basis [Algebra.FiniteType K A] {n : ℕ} {x : Fin n → A}
    (hx : IsTranscendenceBasis K x) : ringKrullDim A = n := by
  obtain ⟨m, y, hy, inj, int⟩ := normal_form K A
  rw [CommutativeRings.Dimension.normalizedDim K (aeval (R := K) y).toRingHom inj int,
    le_antisymm (le_of_basis hx hy.1) (le_of_basis hy hx.1)]

end

/-! ### Step 2: height one -/

lemma degreeOf_eq_zero_iff_vars {σ : Type*} {f : MvPolynomial σ K} {i : σ} :
    f.degreeOf i = 0 ↔ i ∉ f.vars := by
  classical
  rw [degreeOf_def, vars_def, Multiset.count_eq_zero, Multiset.mem_toFinset]

/-- A polynomial in the variables other than `X i` is not divisible by `f` if `X i` occurs in `f`. -/
lemma eq_zero_of_dvd {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (i : Fin (n + 1))
    (hi : f.degreeOf i ≠ 0) (g : MvPolynomial (Fin n) K) (h : f ∣ rename i.succAbove g) : g = 0 := by
  obtain ⟨q, hq⟩ := h
  by_contra ne
  have ne' : rename i.succAbove g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (rename_injective _ Fin.succAbove_right_injective)]
  have deg : (rename i.succAbove g).degreeOf i = 0 := by
    classical
    rw [degreeOf_eq_zero_iff_vars]
    intro mem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ mem)
    exact Fin.succAbove_ne i j hj
  rw [hq] at ne' deg
  rw [degreeOf_mul_eq (left_ne_zero_of_mul ne') (right_ne_zero_of_mul ne')] at deg
  omega

/-- `dim S/(f) = n` for an irreducible `f` in `n + 1` variables. The variables other than `X i` are
independent modulo `f`, and `X i` is algebraic over them. -/
lemma dim_hypersurface {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (hf : Prime f) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ span {f}) = n := by
  have : (span {f}).IsPrime := (span_singleton_prime hf.ne_zero).mpr hf
  -- Some variable occurs in `f`.
  obtain ⟨i, hi⟩ : ∃ i, f.degreeOf i ≠ 0 := by
    classical
    by_contra! all
    have : f.vars = ∅ := Finset.eq_empty_of_forall_notMem fun i =>
      degreeOf_eq_zero_iff_vars.mp (all i)
    rw [vars_eq_empty_iff_eq_C] at this
    have c0 : f.coeff 0 ≠ 0 := fun h => hf.ne_zero (by rw [this, h, map_zero])
    exact hf.not_isUnit (by rw [this]; exact (isUnit_iff_ne_zero.mpr c0).map C)
  let π := Ideal.Quotient.mkₐ K (span {f})
  let x := fun j => π (X j)
  have ex : aeval x = π := by ext j; simp [x]
  have indep : AlgebraicIndependent K (x ∘ i.succAbove) := by
    rw [algebraicIndependent_iff]
    intro g hg
    refine eq_zero_of_dvd f i hi g (mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_))
    change π _ = 0
    rw [← ex, aeval_rename, hg]
  let R₀ := Algebra.adjoin K (Set.range (x ∘ i.succAbove))
  have algebraic : IsAlgebraic R₀ (x i) := by
    by_contra trans
    have all := ((indep.option_iff_transcendental (x i)).mpr trans).comp (finSuccEquiv' i)
      (finSuccEquiv' i).injective
    have eq : (fun o : Option (Fin n) => o.elim (x i) (x ∘ i.succAbove)) ∘ finSuccEquiv' i = x := by
      funext j
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i j <;> simp
    rw [eq, algebraicIndependent_iff] at all
    refine hf.ne_zero (all f ?_)
    rw [ex]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self f)
  refine dim_of_basis (K := K) (x := x ∘ i.succAbove)
    (indep.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun d => ?_⟩)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective d
  change π p ∈ Subalgebra.algebraicClosure R₀ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show π (C a) = algebraMap R₀ _ (algebraMap K R₀ a) from π.commutes a]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · exact algebraic
    · exact Subalgebra.algebraMap_mem _ (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : R₀)

variable (K) in
include K in
/-- ring.dimension.transcendence.proof, Step 2: `dim A/P = d - 1` if `ht P = 1`. -/
theorem dim_quotient_of_height_one {A : Type u} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (P : Ideal A) (hP : P.IsPrime) (h : P.height = 1) :
    ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  obtain ⟨m, y, -, inj, int⟩ := normal_form K A
  rw [CommutativeRings.Dimension.normalizedDim K (aeval (R := K) y).toRingHom inj int]
  let S := MvPolynomial (Fin m) K
  let := (aeval (R := K) y).toRingHom.toAlgebra
  have : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).mpr inj
  have : Algebra.IsIntegral S A := ⟨int⟩
  -- The height of `P ∩ S` is one, by going down.
  have one : (P.under S).height = 1 := by
    rw [← GoingDown.going_down.2 P hP, h]
  have ne : P.under S ≠ ⊥ := fun e => by simp [e] at one
  -- It is generated by an irreducible polynomial.
  obtain ⟨f, mem, prime⟩ := (inferInstance : (P.under S).IsPrime).exists_mem_prime_of_ne_bot ne
  have eq : span {f} = P.under S := by
    have : (span {f}).IsPrime := (span_singleton_prime prime.ne_zero).mpr prime
    by_contra neq
    have lt := lt_of_le_of_ne ((span_singleton_le_iff_mem _).mpr mem) neq
    have := (add_le_add_left (one_le_height
      (mt span_singleton_eq_bot.mp prime.ne_zero)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime lt)
    rw [one] at this
    exact absurd this (by norm_num)
  rw [CommutativeRings.Dimension.integralDim (A := S ⧸ P.under S) (B := A ⧸ P)
    algebraMap_quotient_injective, ← eq]
  cases m with
  | zero =>
    have := Ideal.height_le_ringKrullDim_of_isPrime (I := P.under S)
    rw [one, CommutativeRings.Dimension.polynomialDim K 0] at this
    exact absurd this (by norm_num)
  | succ n => rw [dim_hypersurface f prime, Nat.cast_succ]

/-! ### Step 3: all heights -/

variable (K) in
include K in
/-- ring.dimension.transcendence.proof, Step 3. Divide by the first nonzero prime of a longest
chain. -/
theorem height_add_dim (h : ℕ) : ∀ {A : Type u} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (P : Ideal A), P.IsPrime → P.height = h →
    (h : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = ringKrullDim A := by
  induction h with
  | zero =>
    intro A _ _ _ _ P hP h
    obtain rfl := Ideal.height_eq_zero_iff_eq_bot.mp h
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A), Nat.cast_zero, zero_add]
  | succ h ih =>
    intro A _ _ _ _ P hP eq
    obtain ⟨p, hp, ne, le, len⟩ := exists_first h P hP eq.ge
    have sum := height_add_height_quotient_le hP le
    have pos := one_le_height ne
    rw [eq] at sum
    -- A longer chain in `A/p`, or one below `p`, would give a longer one in `A`.
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (h + 1)) (le_self_add.trans sum))
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (h + 1)) (le_add_self.trans sum))
    rw [← ha, ← hb] at sum
    rw [← ha] at pos
    rw [← hb] at len
    norm_cast at sum pos len
    have pone : p.height = 1 := by rw [← ha]; norm_cast; omega
    have rest : (P.map (Ideal.Quotient.mk p)).height = h := by rw [← hb]; norm_cast; omega
    have step := ih _ (map_mk_prime hP le) rest
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE le)] at step
    rw [← dim_quotient_of_height_one K p hp pone, ← step, Nat.cast_succ]
    exact add_right_comm _ _ _

/-- ring.dimension.transcendence.proof -/
theorem dimension_transcendence (K : Type v) [Field K] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, IsGreatest {n : ℕ | ∃ x : Fin n → A, AlgebraicIndependent K x} d ∧
      ringKrullDim A = d ∧
      ∀ P : Ideal A, P.IsPrime → (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = ringKrullDim A := by
  obtain ⟨d, y, hy, -, -⟩ := normal_form K A
  have dim := dim_of_basis hy
  refine ⟨d, ⟨⟨y, hy.1⟩, fun n ⟨x, hx⟩ => le_of_basis hy hx⟩, dim, fun P hP => ?_⟩
  have le := Ideal.height_le_ringKrullDim_of_isPrime (I := P)
  rw [dim] at le
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top d) (by exact_mod_cast le) : P.height ≠ ⊤)
  rw [← height_add_dim K h P hP hh.symm, ← hh]
  rfl

end Arche.Lessons.Dimension.Transcendence
