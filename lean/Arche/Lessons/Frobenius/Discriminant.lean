import Arche.Lessons.Frobenius.Shared
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # The primes that divide the discriminant -/

namespace Arche.Lessons.Frobenius.Discriminant

open NumberField Module
open Arche.Lessons.Frobenius.Shared

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

/-- Step 1. A basis of the ring of integers gives a basis of `A = 𝓞 K / p` over `𝔽_p`. -/
theorem basis {ι : Type*} [Fintype ι] (b : Basis ι ℤ (𝓞 K)) :
    ∃ b' : Basis ι (ZMod p) (Red K p), ∀ i, b' i = Ideal.Quotient.mk _ (b i) := by
  classical
  let mk : 𝓞 K →+* Red K p := Ideal.Quotient.mk _
  have comb (c : ι → ℤ) : ∑ i, (c i : ZMod p) • mk (b i) = mk (∑ i, c i • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_intCast, zsmul_eq_mul, map_mul, map_intCast]
  have li : LinearIndependent (ZMod p) fun i => mk (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose c' hc' using fun i => ZMod.intCast_surjective (c i)
    simp only [← hc', comb] at hc
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
    have := congrArg (fun x => b.repr x i) hz
    simp only [b.repr_sum_self] at this
    rw [← nsmul_eq_mul, map_nsmul, smul_apply, nsmul_eq_mul] at this
    rw [← hc', this]; simp
  refine ⟨Basis.mk li ?_, fun i => Basis.mk_apply li _ i⟩
  rintro x -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← b.sum_repr x]
  change mk _ ∈ _
  rw [← comb]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Step 1. The trace is reduced modulo `p`. -/
theorem trace_red (x : 𝓞 K) : Algebra.trace (ZMod p) (Red K p) (Ideal.Quotient.mk _ x) =
    (Algebra.trace ℤ (𝓞 K) x : ZMod p) := by
  classical
  let b := RingOfIntegers.basis K
  obtain ⟨b', hb'⟩ := basis (p := p) b
  let mk : 𝓞 K →+* Red K p := Ideal.Quotient.mk _
  rw [Algebra.trace_eq_matrix_trace b', Algebra.trace_eq_matrix_trace b, Matrix.trace,
    Matrix.trace, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  have : mk (x * b i) = ∑ j, (b.repr (x * b i) j : ZMod p) • b' j := by
    conv_lhs => rw [← b.sum_repr (x * b i), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb', zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
  rw [hb']
  change b'.repr (mk x * mk (b i)) i = _
  rw [← map_mul, this, b'.repr_sum_self]

/-- Step 1. The discriminant modulo `p` is `0` exactly if the trace form of `A` is degenerate. -/
theorem step1 : (p : ℤ) ∣ discr K ↔
    ∃ x : Red K p, x ≠ 0 ∧ ∀ y, Algebra.trace (ZMod p) (Red K p) (x * y) = 0 := by
  classical
  let b := RingOfIntegers.basis K
  obtain ⟨b', hb'⟩ := basis (p := p) b
  have det : (discr K : ZMod p) = (Algebra.traceMatrix (ZMod p) b').det := by
    change ((Algebra.traceMatrix ℤ b).det : ZMod p) = _
    rw [← Int.coe_castRingHom, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.traceForm_apply, hb', hb',
      ← map_mul (Ideal.Quotient.mk _), trace_red]
    rfl
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, det, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨b'.equivFun.symm v, (map_ne_zero_iff _ b'.equivFun.symm.injective).mpr hv, fun y => ?_⟩
    have h' (i) : Algebra.trace (ZMod p) (Red K p) (b'.equivFun.symm v * b' i) = 0 := by
      have := Algebra.traceMatrix_of_basis_mulVec b' (b'.equivFun.symm v)
      rw [LinearEquiv.apply_symm_apply, h] at this
      exact (congrFun this i).symm
    rw [← b'.sum_repr y, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm, map_smul, h', smul_zero]
  · rintro ⟨x, hx, h⟩
    refine ⟨b'.equivFun x, (map_ne_zero_iff _ b'.equivFun.injective).mpr hx, ?_⟩
    rw [Algebra.traceMatrix_of_basis_mulVec]
    exact funext fun i => h _

/-- Step 2. If the square of a prime ideal divides `p`, the form is degenerate. -/
theorem step2 (Q : Ideal (𝓞 K)) (hQ : Q.IsPrime) (h : Q ^ 2 ∣ Ideal.span {(p : 𝓞 K)}) :
    ∃ x : Red K p, x ≠ 0 ∧ ∀ y, Algebra.trace (ZMod p) (Red K p) (x * y) = 0 := by
  obtain ⟨J, hJ⟩ := h
  -- an element of all prime ideals above `p` that is not in `(p)`
  have lt : ¬ Q * J ≤ Ideal.span {(p : 𝓞 K)} := by
    intro le
    have d := Ideal.dvd_iff_le.mpr le
    rw [hJ, pow_two, mul_assoc] at d
    have n0 : Q * J ≠ 0 := by
      intro e
      refine span_ne_bot K p ?_
      rw [hJ, pow_two, mul_assoc, e, mul_zero]; rfl
    have : Q * (Q * J) ∣ 1 * (Q * J) := by rwa [one_mul]
    exact hQ.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one ((mul_dvd_mul_iff_right n0).mp this)))
  obtain ⟨x, hx, hxp⟩ := not_le_iff_exists_mem_notMem.mp lt
  have nil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) x) := by
    refine ⟨2, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have : (Q * J) ^ 2 ≤ Ideal.span {(p : 𝓞 K)} := by
      rw [← Ideal.dvd_iff_le, hJ]
      exact ⟨J, by ring⟩
    exact this (Ideal.pow_mem_pow hx 2)
  exact ⟨_, fun e => hxp (Ideal.Quotient.eq_zero_iff_mem.mp e), fun y =>
    (Algebra.isNilpotent_trace_of_isNilpotent
      ((Commute.all _ y).isNilpotent_mul_right nil)).eq_zero⟩

/-- Step 3. The trace form of a finite field is not degenerate, since the trace is a polynomial of
smaller degree than the number of elements. -/
theorem field (ℓ : Type*) [Field ℓ] [Finite ℓ] [Algebra (ZMod p) ℓ] {x : ℓ} (hx : x ≠ 0) :
    ∃ y, Algebra.trace (ZMod p) ℓ (x * y) ≠ 0 := by
  classical
  have := Fintype.ofFinite ℓ
  open Polynomial in
  have key : ∃ z : ℓ, Algebra.trace (ZMod p) ℓ z ≠ 0 := by
    by_contra! all
    set k := finrank (ZMod p) ℓ with hk
    have k0 : 0 < k := finrank_pos
    have card : Fintype.card ℓ = p ^ k := by
      rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    let P : ℓ[X] := ∑ i ∈ Finset.range k, X ^ p ^ i
    have P0 : P ≠ 0 := by
      intro e
      have := congrArg (fun q : ℓ[X] => q.coeff (p ^ 0)) e
      simp only [P, finsetSum_coeff, coeff_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr k0) fun i _ hi =>
        ite_eq_right fun e => hi (Nat.pow_right_injective hp.out.two_le e).symm] at this
      simp at this
    have deg : P.natDegree ≤ p ^ (k - 1) := natDegree_sum_le_of_forall_le _ _ fun i hi => by
      rw [natDegree_X_pow]
      exact Nat.pow_le_pow_right hp.out.pos (by have := Finset.mem_range.mp hi; omega)
    have roots : Finset.univ.val ≤ P.roots := by
      rw [Multiset.le_iff_subset Finset.univ.nodup]
      intro z _
      rw [mem_roots P0, IsRoot.def, eval_finsetSum]
      have := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) ℓ z
      rw [all, map_zero, Nat.card_zmod] at this
      simpa using this.symm
    have c := (Multiset.card_le_card roots).trans (card_roots' P)
    have : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    change Fintype.card ℓ ≤ _ at c
    omega
  obtain ⟨z, hz⟩ := key
  exact ⟨x⁻¹ * z, by rwa [mul_inv_cancel_left₀ hx]⟩

/-- Step 3. The trace of a product of algebras is the sum of the traces. -/
theorem trace_product {F ι : Type*} [Field F] [Fintype ι] (B : ι → Type*)
    [∀ i, CommRing (B i)] [∀ i, Algebra F (B i)] [∀ i, Module.Finite F (B i)] (z : ∀ i, B i) :
    Algebra.trace F (∀ i, B i) z = ∑ i, Algebra.trace F (B i) (z i) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Algebra.lmul F (∀ i, B i) (Pi.single i (z i)) =
      LinearMap.single F B i ∘ₗ (Algebra.lmul F (B i) (z i) ∘ₗ LinearMap.proj i) := by
    refine LinearMap.ext fun y => funext fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have e' : (Algebra.lmul F (B i) (z i) ∘ₗ LinearMap.proj i) ∘ₗ LinearMap.single F B i =
      Algebra.lmul F (B i) (z i) := by
    ext y; simp
  rw [Algebra.trace_apply, Algebra.trace_apply]
  change LinearMap.trace F _ (Algebra.lmul F _ _) = LinearMap.trace F _ (Algebra.lmul F _ _)
  rw [e, LinearMap.trace_comp_comm', e']

/-- Step 3. If no square of a prime ideal divides `p`, the form is not degenerate. -/
theorem step3 (h : ∀ Q : Ideal (𝓞 K), Q.IsPrime → ¬ Q ^ 2 ∣ Ideal.span {(p : 𝓞 K)})
    {x : Red K p} (hx : x ≠ 0) : ∃ y, Algebra.trace (ZMod p) (Red K p) (x * y) ≠ 0 := by
  classical
  let P := Ideal.span {(p : 𝓞 K)}
  have P0 : P ≠ 0 := span_ne_bot K p
  let S := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  have pr (Q : S) : Prime Q.1 :=
    UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp Q.2)
  have dv (Q : S) : Q.1 ∣ P :=
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp Q.2)
  have max (Q : S) : Q.1.IsMaximal := (Ideal.isPrime_of_prime (pr Q)).isMaximal (pr Q).ne_zero
  have cop : Pairwise (Function.onFun IsCoprime fun Q : S => Q.1) := fun Q Q' ne =>
    Ideal.isCoprime_iff_sup_eq.mpr ((max Q).coprime_of_ne (max Q') fun e => ne (Subtype.ext e))
  have sqf : Squarefree P := by
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero P0]
    intro Q hQ d
    exact h Q (Ideal.isPrime_of_prime hQ.prime) (by rwa [pow_two])
  -- `(p)` is the product and so the intersection of different prime ideals
  have eq : P = ⨅ Q : S, Q.1 := by
    have nd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors P0).mp sqf
    have prod : ∏ Q : S, Q.1 = P := by
      rw [Finset.prod_coe_sort S fun Q => Q, Finset.prod_eq_multiset_prod, Multiset.map_id',
        Multiset.toFinset_val, nd.dedup]
      exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors P0)
    rw [← prod, Ideal.prod_eq_iInf_of_pairwise_isCoprime fun Q _ Q' _ ne => cop ne]
    simp
  let : ∀ Q : S, Field (𝓞 K ⧸ Q.1) := fun Q => Ideal.Quotient.field Q.1
  have : ∀ Q : S, CharP (𝓞 K ⧸ Q.1) p := fun Q => charP_quotient K p _ (max Q).ne_top
    (Ideal.dvd_iff_le.mp (dv Q) (Ideal.mem_span_singleton_self _))
  let : ∀ Q : S, Algebra (ZMod p) (𝓞 K ⧸ Q.1) := fun Q => ZMod.algebra _ p
  have : ∀ Q : S, Finite (𝓞 K ⧸ Q.1) := fun Q =>
    Ring.HasFiniteQuotients.finiteQuotient (pr Q).ne_zero
  -- the Chinese remainder theorem
  let e : Red K p ≃+* ∀ Q : S, 𝓞 K ⧸ Q.1 :=
    (Ideal.quotEquivOfEq eq).trans (Ideal.quotientInfRingEquivPiQuotient _ cop)
  let e' : Red K p ≃ₐ[ZMod p] ∀ Q : S, 𝓞 K ⧸ Q.1 := AlgEquiv.ofCommutes e fun r =>
    DFunLike.congr_fun (RingHom.ext_zmod (e.toRingHom.comp (algebraMap _ _)) (algebraMap _ _)) r
  obtain ⟨Q, hQ⟩ : ∃ Q, e' x Q ≠ 0 := by
    by_contra! all
    exact hx ((map_eq_zero_iff e' e'.injective).mp (funext all))
  obtain ⟨y, hy⟩ := field (p := p) _ hQ
  refine ⟨e'.symm (Pi.single Q y), ?_⟩
  rw [← Algebra.trace_eq_of_algEquiv e', map_mul, AlgEquiv.apply_symm_apply, trace_product,
    Finset.sum_eq_single_of_mem Q (Finset.mem_univ _)]
  · rwa [Pi.mul_apply, Pi.single_eq_same]
  · intro Q' _ ne
    rw [Pi.mul_apply, Pi.single_eq_of_ne ne, mul_zero, map_zero]

variable (K) in
/-- nt.frobenius.discriminant.proof. -/
theorem discriminant :
    (∀ p : ℕ, p.Prime → ((p : ℤ) ∣ discr K ↔
      ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ^ 2 ∣ Ideal.span {(p : 𝓞 K)})) ∧
    (finrank ℚ K ≠ 1 → ∃ p : ℕ, p.Prime ∧
      ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ^ 2 ∣ Ideal.span {(p : 𝓞 K)}) := by
  have a : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ discr K ↔
      ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ^ 2 ∣ Ideal.span {(p : 𝓞 K)}) := by
    intro p hp
    have := Fact.mk hp
    rw [step1]
    constructor
    · rintro ⟨x, hx, h⟩
      by_contra! none
      obtain ⟨y, hy⟩ := step3 none hx
      exact hy (h y)
    · rintro ⟨Q, hQ, h⟩
      exact step2 Q hQ h
  refine ⟨a, fun ne => ?_⟩
  -- Step 4. The theorem of Minkowski
  have : 2 < |discr K| := abs_discr_gt_two (by have := finrank_pos (R := ℚ) (M := K); omega)
  obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd (n := (discr K).natAbs)
    (by rw [Int.abs_eq_natAbs] at this; omega)
  exact ⟨p, hp, (a p hp).mp (Int.natCast_dvd.mpr d)⟩

end Arche.Lessons.Frobenius.Discriminant
