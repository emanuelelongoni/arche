import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.NumberFieldUnits.CyclotomicIntegers
open Finset NumberField IntermediateField

/-! ### Step 1. Special units, in any field with a primitive root -/
section units
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] {z : L}

/-- Put `X = 1` in `1 + X + ⋯ + X^(p-1) = ∏ (X - ζ^a)`. -/
lemma prodFactors (hz : IsPrimitiveRoot z p) : ∏ a ∈ Ico 1 p, (1 - z^a) = (p : L) := by
  have h2 := hp.out.pos
  open Polynomial in
  have fac : (∑ i ∈ range p, X^i : L[X]) = ∏ a ∈ Ico 1 p, (X - C (z^a)) := by
    have ne : (X - 1 : L[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : L)
    apply mul_right_cancel₀ ne
    rw [geom_sum_mul]
    have all : (X^p - 1 : L[X]) = ∏ a ∈ range p, (X - C (z^a)) := by
      rw [X_pow_sub_one_eq_prod h2 hz]
      symm
      apply prod_bij (fun a _ => z^a)
      · intro a _
        exact (Polynomial.mem_nthRootsFinset h2 _).mpr (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow])
      · intro a ha b hb e
        exact hz.pow_inj (mem_range.mp ha) (mem_range.mp hb) e
      · intro x hx
        obtain ⟨i, hi, e⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset h2 _).mp hx)
        exact ⟨i, mem_range.mpr hi, e⟩
      · intros; rfl
    rw [all, range_eq_Ico, prod_eq_prod_Ico_succ_bot h2]
    simp [mul_comm]
  have e := congrArg (Polynomial.eval 1) fac
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_prod] using e.symm

omit hp in
lemma one_sub_ne (hz : IsPrimitiveRoot z p) {a : ℕ} (h1 : 1 ≤ a) (h2 : a < p) : 1 - z^a ≠ 0 :=
  fun e => hz.pow_ne_one_of_pos_of_lt (by omega) h2 (sub_eq_zero.mp e).symm

lemma root_mem (z : L) : z ∈ Algebra.adjoin ℤ {z} := Algebra.subset_adjoin rfl

/-- The quotient `(1-ζ^a)/(1-ζ) = 1 + ζ + ⋯ + ζ^(a-1)` is a unit; its inverse is
`(1-ζ^(ab))/(1-ζ^a)` with `ab ≡ 1`. -/
lemma specialUnit (hz : IsPrimitiveRoot z p) {a : ℕ} (h1 : 1 ≤ a) (h2 : a < p) :
    ∃ e : (Algebra.adjoin ℤ {z})ˣ, ((e : Algebra.adjoin ℤ {z}) : L) = (1 - z^a)/(1 - z) := by
  have quot (w : L) (n : ℕ) (hw : w ∈ Algebra.adjoin ℤ {z}) (ne : 1 - w ≠ 0) :
      (1 - w^n)/(1 - w) ∈ Algebra.adjoin ℤ {z} := by
    have : (1 - w^n)/(1 - w) = ∑ i ∈ range n, w^i := by
      rw [div_eq_iff ne, geom_sum_mul_neg]
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ hw i
  have n1 : 1 - z ≠ 0 := by simpa using one_sub_ne hz le_rfl hp.out.one_lt
  have na := one_sub_ne hz h1 h2
  obtain ⟨b, hb⟩ : ∃ b, a*b ≡ 1 [MOD p] :=
    Nat.exists_mul_mod_eq_one_of_coprime (Nat.coprime_of_lt_prime (by omega) h2 hp.out).symm
      hp.out.one_lt |>.imp fun b hb => by
        rw [Nat.ModEq, hb.2, Nat.mod_eq_of_lt hp.out.one_lt]
  have zb : (z^a)^b = z := by
    rw [← pow_mul]
    have : z^(a*b) = z^1 := by
      rw [← pow_mod_orderOf, ← hz.eq_orderOf, hb, hz.eq_orderOf, pow_mod_orderOf]
    simpa using this
  refine ⟨⟨⟨_, quot z a (root_mem z) n1⟩, ⟨_, quot (z^a) b (Subalgebra.pow_mem _ (root_mem z) a) na⟩,
    ?_, ?_⟩, rfl⟩ <;> apply Subtype.ext <;> simp only [zb, MulMemClass.mk_mul_mk, OneMemClass.coe_one]
  all_goals field_simp

/-- `p = u π^(p-1)`. -/
lemma primePower (hz : IsPrimitiveRoot z p) :
    ∃ u : (Algebra.adjoin ℤ {z})ˣ, (p : L) = ((u : Algebra.adjoin ℤ {z}) : L) * (1 - z)^(p-1) := by
  have n1 : 1 - z ≠ 0 := by simpa using one_sub_ne hz le_rfl hp.out.one_lt
  have ex : ∀ a, ∃ e : (Algebra.adjoin ℤ {z})ˣ, a ∈ Ico 1 p →
      ((e : Algebra.adjoin ℤ {z}) : L) = (1 - z^a)/(1 - z) := by
    intro a
    by_cases h : a ∈ Ico 1 p
    · obtain ⟨e, he⟩ := specialUnit hz (mem_Ico.mp h).1 (mem_Ico.mp h).2
      exact ⟨e, fun _ => he⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose e he using ex
  refine ⟨∏ a ∈ Ico 1 p, e a, ?_⟩
  rw [← prodFactors hz, Units.coe_prod, SubmonoidClass.coe_finsetProd, prod_congr rfl he,
    prod_div_distrib, prod_const, Nat.card_Ico, div_mul_cancel₀ _ (pow_ne_zero _ n1)]
end units

/-! ### Step 2. The trace -/
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K}

include hp in
/-- The conjugates of `ζ` are the powers `ζ^a` with `1 ≤ a ≤ p-1`. -/
lemma conjugates {M : Type*} [CommMonoid M] (hz : IsPrimitiveRoot z p) (f : K → M) :
    ∏ σ : Gal(K/ℚ), f (σ z) = ∏ a ∈ Ico 1 p, f (z^a) := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod p K
  apply prod_bij (fun σ _ => (e σ).val.val)
  · intro σ _
    have := (ZMod.val_ne_zero _).mpr (e σ).ne_zero
    exact mem_Ico.mpr ⟨by omega, ZMod.val_lt _⟩
  · intro σ _ τ _ h
    exact e.injective (Units.ext (ZMod.val_injective p h))
  · intro a ha
    obtain ⟨h1, h2⟩ := mem_Ico.mp ha
    have co := Nat.coprime_of_lt_prime (by omega) h2 hp.out
    refine ⟨e.symm (ZMod.unitOfCoprime a co.symm), mem_univ _, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt h2]
  · intro σ _
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K σ hz.pow_eq_one]

lemma conjugatesSum {M : Type*} [AddCommMonoid M] (hz : IsPrimitiveRoot z p) (f : K → M) :
    ∑ σ : Gal(K/ℚ), f (σ z) = ∑ a ∈ Ico 1 p, f (z^a) :=
  conjugates (M := Multiplicative M) hz f

variable (p K) in
include hp in
lemma degree : Module.finrank ℚ K = p - 1 := by
  rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
    Nat.totient_prime hp.out]

/-- `N(π) = p`. -/
lemma normPi (hz : IsPrimitiveRoot z p) : Algebra.norm ℚ (1 - z) = p := by
  have := IsCyclotomicExtension.isGalois {p} ℚ K
  apply (algebraMap ℚ K).injective
  rw [Algebra.norm_eq_prod_automorphisms]
  simp only [map_sub, map_one, map_natCast]
  rw [conjugates hz (fun x => 1 - x), prodFactors hz]

lemma tracePower (hz : IsPrimitiveRoot z p) (j : ℕ) (hj : ¬ p ∣ j) :
    Algebra.trace ℚ K (z^j) = -1 := by
  have := IsCyclotomicExtension.isGalois {p} ℚ K
  apply (algebraMap ℚ K).injective
  rw [trace_eq_sum_automorphisms]
  simp only [map_pow, map_neg, map_one]
  rw [conjugatesSum hz (fun x => x^j)]
  have w := hz.pow_of_coprime j ((hp.out.coprime_iff_not_dvd.mpr hj).symm)
  have s := w.geom_sum_eq_zero hp.out.one_lt
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos] at s
  simp only [← pow_mul, mul_comm j, pow_zero] at s ⊢
  linear_combination s

lemma traceOne : Algebra.trace ℚ K 1 = (p : ℚ) - 1 := by
  have := Algebra.trace_algebraMap (R := ℚ) (S := K) 1
  rw [map_one, degree p K] at this
  rw [this, nsmul_one, Nat.cast_sub hp.out.one_le, Nat.cast_one]

/-- `tr(ζ^j - ζ^(j+1))` is `p` for `j = 0` and `0` for `1 ≤ j ≤ p-2`. -/
lemma tracePi (hz : IsPrimitiveRoot z p) (j : ℕ) (hj : j + 1 < p) :
    Algebra.trace ℚ K ((1 - z)*z^j) = if j = 0 then (p : ℚ) else 0 := by
  rw [show (1 - z)*z^j = z^j - z^(j+1) by ring, map_sub,
    tracePower hz (j+1) (Nat.not_dvd_of_pos_of_lt (by omega) hj)]
  split_ifs with h
  · rw [h, pow_zero, traceOne (p := p)]; ring
  · rw [tracePower hz j (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]; ring

/-- For an integer `β` of `K`, `p` divides `tr(π β)`. -/
lemma traceDivisible (hz : IsPrimitiveRoot z p) {b : K} (hb : IsIntegral ℤ b) :
    ∃ k : ℤ, Algebra.trace ℚ K ((1 - z)*b) = p*k := by
  have gal := IsCyclotomicExtension.isGalois {p} ℚ K
  have iz : IsIntegral ℤ z := hz.isIntegral hp.out.pos
  have ip : IsIntegral ℤ (1 - z) := isIntegral_one.sub iz
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (ip.mul hb))
  -- every conjugate of `π β` is a multiple of `π`
  have mult (σ : Gal(K/ℚ)) : ∃ c : K, IsIntegral ℤ c ∧ σ ((1 - z)*b) = (1 - z)*c := by
    have s := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K σ hz.pow_eq_one
    refine ⟨(∑ i ∈ range (IsCyclotomicExtension.Rat.galEquivZMod p K σ).val.val, z^i) * σ b,
      (IsIntegral.sum _ fun i _ => iz.pow i).mul (hb.map σ), ?_⟩
    rw [map_mul, map_sub, map_one, s, ← mul_assoc, mul_neg_geom_sum]
  choose c ic hc using mult
  -- so the integer `m` is `π γ`
  have e : (m : K) = (1 - z) * ∑ σ, c σ := by
    have := trace_eq_sum_automorphisms (K := ℚ) ((1 - z)*b)
    rw [← hm] at this
    rw [mul_sum, ← sum_congr rfl fun σ _ => hc σ, ← this]
    simp
  -- take norms
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm ℚ (IsIntegral.sum c (s := univ) fun σ _ => ic σ))
  have N := congrArg (Algebra.norm ℚ) e
  rw [map_mul, normPi hz, ← hn, show (m : K) = algebraMap ℚ K m by simp,
    Algebra.norm_algebraMap, degree p K] at N
  have N' : m^(p-1) = p*n := by
    rw [eq_intCast] at N
    exact_mod_cast N
  obtain ⟨k, hk⟩ := (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow ⟨n, N'⟩
  exact ⟨k, by rw [← hm, hk]; simp⟩

/-! ### Step 3. The coefficients -/

/-- The coefficients of an integer `a_0 + ⋯ + a_(n-1) ζ^(n-1)`, `n ≤ p-1`, are integers,
one after the other. -/
lemma coefficients (hz : IsPrimitiveRoot z p) (n : ℕ) (hn : n + 1 ≤ p) (a : ℕ → ℚ)
    (h : IsIntegral ℤ (∑ i ∈ range n, (a i : K)*z^i)) : ∀ i < n, ∃ k : ℤ, a i = k := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have pne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have tr : Algebra.trace ℚ K ((1 - z) * ∑ i ∈ range (n+1), (a i : K)*z^i) = p*a 0 := by
      rw [mul_sum, map_sum, sum_eq_single 0]
      · have : (1 - z)*((a 0 : K)*z^0) = a 0 • ((1 - z)*z^0) := by rw [Rat.smul_def]; ring
        rw [this, map_smul, tracePi hz 0 (by omega)]
        simp [mul_comm]
      · intro i hi ne
        have : (1 - z)*((a i : K)*z^i) = a i • ((1 - z)*z^i) := by rw [Rat.smul_def]; ring
        rw [this, map_smul, tracePi hz i (by have := mem_range.mp hi; omega), ite_eq_right ne, smul_zero]
      · simp
    obtain ⟨k, hk⟩ := traceDivisible hz h
    have a0 : a 0 = k := mul_left_cancel₀ pne (tr.symm.trans hk)
    -- divide `α - a_0` by `ζ`
    have zne : z ≠ 0 := hz.ne_zero hp.out.ne_zero
    have rest : IsIntegral ℤ (∑ i ∈ range n, (a (i+1) : K)*z^i) := by
      have inv : IsIntegral ℤ z⁻¹ := hz.inv.isIntegral hp.out.pos
      have : ∑ i ∈ range n, (a (i+1) : K)*z^i
          = z⁻¹*(∑ i ∈ range (n+1), (a i : K)*z^i - (k : K)) := by
        rw [sum_range_succ', a0, eq_inv_mul_iff_mul_eq₀ zne, mul_sum]
        simp only [pow_zero, mul_one, Rat.cast_intCast, add_sub_cancel_right]
        exact sum_congr rfl fun i _ => by ring
      rw [this]
      exact inv.mul (h.sub (isIntegral_algebraMap (R := ℤ) (x := k)))
    intro i hi
    rcases i with _ | i
    · exact ⟨k, a0⟩
    · exact ih (by omega) (fun i => a (i+1)) rest i (by omega)

/-- Every element of `K` is a rational combination of `1, ζ, …, ζ^(p-2)`. -/
lemma rationalCoordinates (hz : IsPrimitiveRoot z p) (x : K) :
    ∃ a : ℕ → ℚ, x = ∑ i ∈ range (p-1), (a i : K)*z^i := by
  let B := hz.powerBasis ℚ
  have dim : B.dim = p - 1 := by rw [← B.finrank, degree p K]
  refine ⟨fun i => if h : i < B.dim then B.basis.repr x ⟨i, h⟩ else 0, ?_⟩
  rw [← dim, ← Fin.sum_univ_eq_sum_range (fun i => (((if h : i < B.dim then
    B.basis.repr x ⟨i, h⟩ else 0 : ℚ)) : K)*z^i)]
  conv_lhs => rw [← B.basis.sum_repr x]
  apply sum_congr rfl
  intro i _
  rw [dite_eq_left i.isLt, B.basis_eq_pow, show B.gen = z from hz.powerBasis_gen ℚ, Rat.smul_def]

/-- Every integer of `K` is an integer combination of `1, ζ, …, ζ^(p-2)`. -/
lemma integerCoordinates (hz : IsPrimitiveRoot z p) {x : K} (hx : IsIntegral ℤ x) :
    ∃ a : ℕ → ℤ, x = ∑ i ∈ range (p-1), (a i : K)*z^i := by
  obtain ⟨a, rfl⟩ := rationalCoordinates hz x
  have co := coefficients hz (p-1) (by have := hp.out.pos; omega) a hx
  choose! k hk using co
  exact ⟨k, sum_congr rfl fun i hi => by rw [hk i (mem_range.mp hi)]; simp⟩

lemma ringOfIntegers (hz : IsPrimitiveRoot z p) (x : K) :
    IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ {z} := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := integerCoordinates hz h
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (root_mem z) i)
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ℤ {z}) (a i)
  · intro h
    exact Algebra.adjoin_le (S := integralClosure ℤ K)
      (by rintro _ rfl; exact hz.isIntegral hp.out.pos) h

/-! ### Step 4. Residues -/

/-- The root of unity as an element of the ring of integers. -/
abbrev rt (hz : IsPrimitiveRoot z p) : 𝓞 K := ⟨z, hz.isIntegral hp.out.pos⟩

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
lemma rt_pow (hz : IsPrimitiveRoot z p) : rt hz ^ p = 1 :=
  RingOfIntegers.coe_injective (by rw [map_pow, map_one]; exact hz.pow_eq_one)

lemma expand (hz : IsPrimitiveRoot z p) (x : 𝓞 K) :
    ∃ a : ℕ → ℤ, x = ∑ i ∈ range (p-1), (a i : 𝓞 K)*(rt hz)^i := by
  obtain ⟨a, ha⟩ := integerCoordinates hz x.isIntegral_coe
  refine ⟨a, RingOfIntegers.coe_injective (ha.trans ?_)⟩
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul, map_pow, map_intCast]; rfl

/-- `|𝓞/(π)| = N(π) = p`. -/
lemma residueCount (hz : IsPrimitiveRoot z p) :
    Nat.card (𝓞 K ⧸ Ideal.span {1 - rt hz}) = p := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
  have : Algebra.norm ℤ (1 - rt hz) = p := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, Int.cast_natCast, ← normPi hz]
    exact congrArg _ ((map_sub (algebraMap (𝓞 K) K) _ _).trans (by rw [map_one]; rfl))
  rw [this, Int.natAbs_natCast]

lemma piPrime (hz : IsPrimitiveRoot z p) : (Ideal.span {1 - rt hz}).IsPrime := by
  -- a ring with `p` elements is `ℤ/p`
  have c := residueCount hz
  have : Finite (𝓞 K ⧸ Ideal.span {1 - rt hz}) := Nat.finite_of_card_ne_zero (by rw [c]; exact hp.out.ne_zero)
  let :=  Fintype.ofFinite (𝓞 K ⧸ Ideal.span {1 - rt hz})
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ Ideal.span {1 - rt hz}) hp.out
    (by rw [← Nat.card_eq_fintype_card, c])
  have := e.symm.toMulEquiv.isDomain (ZMod p)
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

lemma residue (hz : IsPrimitiveRoot z p) (x : 𝓞 K) :
    ∃ a : ℤ, x - a ∈ Ideal.span {1 - rt hz} := by
  obtain ⟨a, rfl⟩ := expand hz x
  refine ⟨∑ i ∈ range (p-1), a i, ?_⟩
  push_cast
  rw [← sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [show (a i : 𝓞 K)*(rt hz)^i - a i = -a i*(1 - (rt hz)^i) by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr (one_sub_dvd_one_sub_pow _ i))

lemma p_mem (hz : IsPrimitiveRoot z p) : (p : 𝓞 K) ∈ Ideal.span {1 - rt hz} := by
  have : (Nat.card (𝓞 K ⧸ Ideal.span {1 - rt hz})) • (1 : 𝓞 K ⧸ Ideal.span {1 - rt hz}) = 0 :=
    card_nsmul_eq_zero'
  rw [residueCount hz, nsmul_one, ← map_natCast (Ideal.Quotient.mk _)] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

/-- `(π) ∩ ℤ = pℤ`. -/
lemma int_mem (hz : IsPrimitiveRoot z p) (a : ℤ) :
    (a : 𝓞 K) ∈ Ideal.span {1 - rt hz} ↔ (p : ℤ) ∣ a := by
  constructor
  · intro h
    by_contra nd
    have co : IsCoprime (p : ℤ) a :=
      (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr nd
    obtain ⟨r, s, e⟩ := co
    apply (piPrime hz).ne_top
    rw [Ideal.eq_top_iff_one]
    have := congrArg (Int.cast : ℤ → 𝓞 K) e
    push_cast at this
    have m := Ideal.add_mem _ (Ideal.mul_mem_left _ (r : 𝓞 K) (p_mem hz))
      (Ideal.mul_mem_left _ (s : 𝓞 K) h)
    rwa [this] at m
  · rintro ⟨k, rfl⟩
    push_cast
    exact Ideal.mul_mem_right _ _ (p_mem hz)

lemma pthPower (hz : IsPrimitiveRoot z p) (x : 𝓞 K) :
    ∃ a : ℤ, x^p - a ∈ Ideal.span {(p : 𝓞 K)} := by
  obtain ⟨a, rfl⟩ := expand hz x
  refine ⟨∑ i ∈ range (p-1), (a i)^p, ?_⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)})
  have qp : (p : 𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have pn : ¬ IsUnit (p : 𝓞 K) := by
    intro u
    have pr := piPrime hz
    apply pr.ne_top
    apply Ideal.eq_top_of_isUnit_mem _ _ u
    exact p_mem hz
  have : Nontrivial (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun e => pn (Ideal.span_singleton_eq_top.mp e))
  -- the binomial theorem modulo `p`
  have : CharP (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr qp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow, map_sum, sum_pow_char,
    Int.cast_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow, mul_pow, ← pow_mul, mul_comm i, pow_mul, rt_pow, one_pow, mul_one, Int.cast_pow]

/-! ### The statement for `K = ℚ(e^(2πi/p))` -/

/-- `ζ = e^(2πi/p)`. -/
def zeta (p : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/p)
lemma zeta_primitive (p : ℕ) [hp : Fact p.Prime] : IsPrimitiveRoot (zeta p) p :=
  Complex.isPrimitiveRoot_exp p hp.out.ne_zero

/-- `K = ℚ(ζ)` as a subfield of `ℂ`. -/
abbrev Cyc (p : ℕ) : IntermediateField ℚ ℂ := ℚ⟮zeta p⟯
instance (p : ℕ) [Fact p.Prime] : IsCyclotomicExtension {p} ℚ (Cyc p) :=
  (zeta_primitive p).intermediateField_adjoin_isCyclotomicExtension ℚ
instance (p : ℕ) [Fact p.Prime] : NumberField (Cyc p) := IsCyclotomicExtension.numberField {p} ℚ _

/-- `ζ` as an element of `K`. -/
def zk (p : ℕ) : Cyc p := ⟨zeta p, mem_adjoin_simple_self ℚ _⟩
lemma zk_primitive (p : ℕ) [hp : Fact p.Prime] : IsPrimitiveRoot (zk p) p :=
  IsPrimitiveRoot.of_map_of_injective (f := (Cyc p).val) (zeta_primitive p) (Cyc p).val.injective

/-- nt.units.cyclotomic-integers.proof. For an odd prime `p`, `K = ℚ(e^(2πi/p)) ⊂ ℂ` and `π = 1 - ζ`:
the degree, the units `(1-ζ^a)/(1-ζ)` and `p = u π^(p-1)`, the ring of integers `ℤ[ζ]`, and the
residues modulo `π` and `p`. -/
theorem cyclotomicIntegers (p : ℕ) [Fact p.Prime] (_odd : p ≠ 2) :
    Module.finrank ℚ (Cyc p) = p - 1 ∧
    ((∀ a : ℕ, 1 ≤ a → a ≤ p-1 → ∃ e : (Algebra.adjoin ℤ {zk p})ˣ,
        ((e : Algebra.adjoin ℤ {zk p}) : Cyc p) = (1 - zk p^a)/(1 - zk p)) ∧
      ∃ u : (Algebra.adjoin ℤ {zk p})ˣ,
        (p : Cyc p) = ((u : Algebra.adjoin ℤ {zk p}) : Cyc p)*(1 - zk p)^(p-1)) ∧
    (∀ x : Cyc p, IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ {zk p}) ∧
    ((Ideal.span {1 - rt (zk_primitive p)}).IsPrime ∧
      Nat.card (𝓞 (Cyc p) ⧸ Ideal.span {1 - rt (zk_primitive p)}) = p ∧
      (∀ x : 𝓞 (Cyc p), ∃ a : ℤ, x - a ∈ Ideal.span {1 - rt (zk_primitive p)}) ∧
      ∀ x : 𝓞 (Cyc p), ∃ a : ℤ, x^p - a ∈ Ideal.span {(p : 𝓞 (Cyc p))}) := by
  have hz := zk_primitive p
  have := (Fact.out : p.Prime).pos
  exact ⟨degree p _, ⟨fun a h1 h2 => specialUnit hz h1 (by omega), primePower hz⟩,
    ringOfIntegers hz, piPrime hz, residueCount hz, residue hz, pthPower hz⟩
end Arche.Lessons.NumberFieldUnits.CyclotomicIntegers
