import Arche.Lessons.NumberFieldUnits.CyclotomicIntegers
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.NumberFieldUnits.KummerLemma
open Finset NumberField IntermediateField CyclotomicIntegers

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {z : K}

/-! ### Complex conjugation on `K` -/

variable (p K) in
/-- The automorphism of `K` that replaces `ζ` by `ζ⁻¹`. -/
def bar : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm (-1)

lemma bar_root (hz : IsPrimitiveRoot z p) : bar p K z = z⁻¹ := by
  have h := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K (bar p K) hz.pow_eq_one
  rw [h, bar, MulEquiv.apply_symm_apply]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  apply (hz.pow_eq_one_iff_dvd _).mpr
  rw [← ZMod.natCast_eq_zero_iff]
  simp

/-- `σ(ū) = conj σ(u)` for every embedding: both sides replace `ζ` by a power of `ζ⁻¹`. -/
lemma bar_embedding (hz : IsPrimitiveRoot z p) (φ : K →+* ℂ) (x : K) :
    φ (bar p K x) = (starRingEnd ℂ) (φ x) := by
  let f : K →ₐ[ℚ] ℂ := (φ.comp (bar p K : K →+* K)).toRatAlgHom
  let g : K →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
  have : f = g := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    change φ (bar p K z) = (starRingEnd ℂ) (φ z)
    have w := hz.map_of_injective φ.injective
    rw [bar_root hz, map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq,
      w.norm'_eq_one hp.out.ne_zero]
    simp
  exact DFunLike.congr_fun this x

/-! ### Step 1. The quotient -/

/-- The powers of an integer of absolute value one in all embeddings cannot all be different. -/
lemma isRoot {w : K} (hw : IsIntegral ℤ w) (h : ∀ φ : K →+* ℂ, ‖φ w‖ = 1) :
    ∃ n : ℕ, 0 < n ∧ w^n = 1 := by
  have fin := NumberField.Embeddings.finite_of_norm_le K ℂ 1
  have maps : ∀ n : ℕ, w^n ∈ {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 1} := fun n =>
    ⟨hw.pow n, fun φ => by rw [map_pow, norm_pow, h, one_pow]⟩
  have w0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
    simpa using h φ
  obtain ⟨a, b, lt, e⟩ : ∃ a b : ℕ, a < b ∧ w^a = w^b := by
    by_contra! hn
    have inj : Function.Injective fun n : ℕ => w^n := by
      intro a b e
      rcases lt_trichotomy a b with l | l | l
      · exact absurd e (hn a b l)
      · exact l
      · exact absurd e.symm (hn b a l)
    exact Set.infinite_of_injective_forall_mem inj maps fin
  refine ⟨b - a, by omega, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero a w0)
  rw [← pow_add, Nat.add_sub_cancel' lt.le, mul_one, e]

omit hp in
/-- If `m` does not divide `2p`, it is a multiple of `4`, of `p²`, or of a further odd prime. -/
lemma divisorCases (p : ℕ) {m : ℕ} (h : ¬ m ∣ 2*p) :
    4 ∣ m ∨ p^2 ∣ m ∨ ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ q ∣ m := by
  by_contra! hn
  obtain ⟨h4, hpp, hq⟩ := hn
  apply h
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k pq hk
  rcases k with _ | k
  · simp
  have qm : q ∣ m := (dvd_pow_self q (by omega)).trans hk
  by_cases q2 : q = 2
  · subst q2
    have : k = 0 := by
      by_contra k0
      exact h4 ((show 2^2 ∣ 2^(k+1) from pow_dvd_pow 2 (by omega)).trans hk)
    simp [this]
  · by_cases qp : q = p
    · subst qp
      have : k = 0 := by
        by_contra k0
        exact hpp ((pow_dvd_pow q (by omega)).trans hk)
      simp [this]
    · exact absurd qm (hq q pq q2 qp)

/-- A root of unity of order `r` in `K` generates with `ζ` a field of degree `φ(lcm(r,p))`. -/
lemma degreeBound (hz : IsPrimitiveRoot z p) {w : K} {r : ℕ} (hr : r ≠ 0)
    (hw : IsPrimitiveRoot w r) : (r.lcm p).totient ≤ p - 1 := by
  have h := hw.pow_mul_pow_lcm hz hr hp.out.ne_zero
  have pos : 0 < r.lcm p := Nat.lcm_pos (Nat.pos_of_ne_zero hr) hp.out.pos
  have : NeZero ((r.lcm p : ℕ) : ℚ) := ⟨by exact_mod_cast pos.ne'⟩
  have d := h.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat pos)
  rw [← Polynomial.natDegree_cyclotomic (r.lcm p) ℚ, d, ← degree p K]
  exact minpoly.natDegree_le _

/-- The order of a root of unity in `K` divides `2p`. -/
lemma order (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) {w : K} {m : ℕ} (hm : m ≠ 0)
    (hw : IsPrimitiveRoot w m) : m ∣ 2*p := by
  by_contra h
  have p3 : 3 ≤ p := by have := hp.out.two_le; omega
  have sub (r : ℕ) (hr : r ∣ m) : (r.lcm p).totient ≤ p - 1 := by
    obtain ⟨s, rfl⟩ := hr
    exact degreeBound hz (left_ne_zero_of_mul hm)
      (hw.pow (Nat.pos_of_ne_zero hm) (mul_comm r s))
  rcases divisorCases p h with h | h | ⟨q, pq, q2, qp, h⟩
  · -- a field of degree `2(p-1)`
    have b := sub 4 h
    have co : Nat.Coprime 4 p := by
      rw [show 4 = 2^2 by norm_num]
      exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp.out).mpr odd.symm)
    rw [co.lcm_eq_mul, Nat.totient_mul co, Nat.totient_prime hp.out,
      show Nat.totient 4 = 2 by decide] at b
    omega
  · -- a field of degree `p(p-1)`
    have b := sub (p^2) h
    rw [Nat.lcm_eq_left (dvd_pow_self p two_ne_zero), Nat.totient_prime_pow hp.out two_pos] at b
    have : 0 < p - 1 := by omega
    simp only [Nat.reduceSub, pow_one] at b
    nlinarith
  · -- a field of degree `(q-1)(p-1)`
    have b := sub q h
    have co := (Nat.coprime_primes pq hp.out).mpr qp
    rw [co.lcm_eq_mul, Nat.totient_mul co, Nat.totient_prime hp.out, Nat.totient_prime pq] at b
    have := pq.two_le
    have : 2 ≤ q - 1 := by omega
    have : 0 < p - 1 := by omega
    nlinarith

/-- Every root of unity in `K` is `± ζ^j`. -/
lemma rootsOfUnity (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) {w : K} {n : ℕ} (hn : 0 < n)
    (hw : w^n = 1) : ∃ j : ℕ, w = z^j ∨ w = -z^j := by
  have fin : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hw⟩
  have d := order hz odd fin.orderOf_pos.ne' (IsPrimitiveRoot.orderOf w)
  have e : (w^p)^2 = 1 := by rw [← pow_mul, mul_comm]; exact orderOf_dvd_iff_pow_eq_one.mp d
  rcases sq_eq_one_iff.mp e with e | e
  · obtain ⟨j, -, h⟩ := hz.eq_pow_of_pow_eq_one e
    exact ⟨j, .inl h.symm⟩
  · have e' : (-w)^p = 1 := by rw [(hp.out.odd_of_ne_two odd).neg_pow, e, neg_neg]
    obtain ⟨j, -, h⟩ := hz.eq_pow_of_pow_eq_one e'
    exact ⟨j, .inr (by rw [h, neg_neg])⟩

variable (p K) in
/-- Conjugation on the ring of integers. -/
abbrev conj : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (bar p K : K ≃+* K)

lemma quotient (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ j : ℕ, (u : 𝓞 K) = rt hz^j * conj p K u ∨ (u : 𝓞 K) = -(rt hz^j) * conj p K u := by
  let c : (𝓞 K)ˣ := Units.map (conj p K : 𝓞 K →* 𝓞 K) u
  let w : (𝓞 K)ˣ := u * c⁻¹
  have uw : (u : 𝓞 K) = w * conj p K u := by
    change _ = ((u * c⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (c : 𝓞 K)
    rw [← Units.val_mul, inv_mul_cancel_right]
  have norm1 (φ : K →+* ℂ) : ‖φ ((w : 𝓞 K) : K)‖ = 1 := by
    have e : φ ((u : 𝓞 K) : K) = φ ((w : 𝓞 K) : K) * (starRingEnd ℂ) (φ ((u : 𝓞 K) : K)) := by
      rw [← bar_embedding hz, ← map_mul]
      exact congrArg φ ((congrArg (algebraMap (𝓞 K) K) uw).trans (map_mul _ _ _))
    have ne : ‖φ ((u : 𝓞 K) : K)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, map_ne_zero_iff _ φ.injective]
      exact RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
    have := congrArg norm e
    rw [norm_mul, RCLike.norm_conj] at this
    exact mul_right_cancel₀ ne (by rw [one_mul]; exact this.symm)
  obtain ⟨n, n0, hn⟩ := isRoot (w : 𝓞 K).isIntegral_coe norm1
  obtain ⟨j, h⟩ := rootsOfUnity hz odd n0 hn
  refine ⟨j, h.imp (fun h => ?_) fun h => ?_⟩
  all_goals
    refine uw.trans (congrArg (· * conj p K (u : 𝓞 K)) ?_)
    apply RingOfIntegers.coe_injective
    rw [h]
    simp only [map_neg, map_pow]
    rfl

/-! ### Step 2. The sign -/

lemma conj_rt (hz : IsPrimitiveRoot z p) : rt hz * conj p K (rt hz) = 1 := by
  apply RingOfIntegers.coe_injective
  rw [map_mul, map_one]
  change z * bar p K z = 1
  rw [bar_root hz, mul_inv_cancel₀ (hz.ne_zero hp.out.ne_zero)]

/-- A number and its conjugate have the same residue modulo `π`. -/
lemma conj_residue (hz : IsPrimitiveRoot z p) (x : 𝓞 K) (a : ℤ)
    (h : x - a ∈ Ideal.span {1 - rt hz}) : conj p K x - a ∈ Ideal.span {1 - rt hz} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
  have e := congrArg (conj p K) hc
  rw [map_sub, map_intCast, map_mul, map_sub, map_one] at e
  rw [e]
  -- `1 - ζ⁻¹ = π · (-ζ⁻¹)`
  refine Ideal.mem_span_singleton.mpr ⟨-conj p K (rt hz) * conj p K c, ?_⟩
  linear_combination (-conj p K c) * conj_rt hz

lemma signPlus (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ j : ℕ, (u : 𝓞 K) = rt hz^j * conj p K u := by
  obtain ⟨j, h | h⟩ := quotient hz odd u
  · exact ⟨j, h⟩
  exfalso
  obtain ⟨a, ha⟩ := residue hz (u : 𝓞 K)
  have hb := conj_residue hz _ a ha
  have hj : 1 - rt hz^j ∈ Ideal.span {1 - rt hz} :=
    Ideal.mem_span_singleton.mpr (one_sub_dvd_one_sub_pow _ j)
  have two : ((2*a : ℤ) : 𝓞 K) ∈ Ideal.span {1 - rt hz} := by
    have m := Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_right (conj p K u) _ hj) ha) hb
    convert m using 1
    push_cast
    linear_combination h
  have d := (int_mem hz _).mp two
  have pa : (p : ℤ) ∣ a := by
    refine ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd d).resolve_left fun h => ?_
    have := Nat.le_of_dvd two_pos (by exact_mod_cast h)
    have := hp.out.two_le
    omega
  have um : (u : 𝓞 K) ∈ Ideal.span {1 - rt hz} := by
    simpa using Ideal.add_mem _ ha ((int_mem hz a).mpr pa)
  exact (piPrime hz).ne_top (Ideal.eq_top_of_isUnit_mem _ um u.isUnit)

/-- Kummer's lemma in the ring of integers: `u = ζ^k v` with `v̄ = v`. -/
lemma realUnit (hz : IsPrimitiveRoot z p) (odd : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ (k : ℕ) (v : (𝓞 K)ˣ), conj p K v = v ∧ (u : 𝓞 K) = rt hz^k * v := by
  obtain ⟨j, h⟩ := signPlus hz odd u
  obtain ⟨t, ht⟩ := hp.out.odd_of_ne_two odd
  -- `2k ≡ j` for `k = j (t+1)`
  let Z : (𝓞 K)ˣ := ⟨rt hz, conj p K (rt hz), conj_rt hz, by rw [mul_comm, conj_rt hz]⟩
  let k := j*(t+1)
  have zk : rt hz^(2*k) = rt hz^j := by
    rw [show 2*k = p*j + j by unfold k; rw [ht]; ring, pow_add, pow_mul, rt_pow, one_pow, one_mul]
  have ci : conj p K (rt hz)^k * rt hz^k = 1 := by
    rw [← mul_pow, mul_comm (conj p K _), conj_rt, one_pow]
  have cc : conj p K (conj p K (rt hz)) = rt hz := by
    have e := congrArg (conj p K) (conj_rt hz)
    rw [map_mul, map_one] at e
    have := conj_rt hz
    linear_combination rt hz * e - conj p K (conj p K (rt hz)) * this
  refine ⟨k, (Z⁻¹)^k * u, ?_, ?_⟩
  · change conj p K (conj p K (rt hz)^k * u) = conj p K (rt hz)^k * u
    rw [map_mul, map_pow, cc]
    linear_combination (-conj p K (rt hz)^k)*h + (conj p K (rt hz)^k * conj p K u)*zk
      + (-rt hz^k * conj p K u)*ci
  · change (u : 𝓞 K) = rt hz^k * (conj p K (rt hz)^k * u)
    linear_combination (-(u : 𝓞 K))*ci

/-! ### The statement in `ℂ` -/

/-- nt.units.kummer-lemma.proof. Let `p` be an odd prime and `ζ = e^(2πi/p)`. Every unit `u` of
`ℤ[ζ] ⊂ ℂ` is `ζ^k v` with a unit `v` of `ℤ[ζ]` that is a real number. -/
theorem kummerLemma (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (u : (Algebra.adjoin ℤ {zeta p})ˣ) :
    ∃ (k : ℤ) (v : (Algebra.adjoin ℤ {zeta p})ˣ),
      (((v : Algebra.adjoin ℤ {zeta p}) : ℂ)).im = 0 ∧
      ((u : Algebra.adjoin ℤ {zeta p}) : ℂ) = zeta p^k * ((v : Algebra.adjoin ℤ {zeta p}) : ℂ) := by
  have hz := zk_primitive p
  -- `ℤ[ζ]` in `ℂ` is the image of the ring of integers
  have up (x : ℂ) (hx : x ∈ Algebra.adjoin ℤ {zeta p}) : ∃ y : 𝓞 (Cyc p), ((y : Cyc p) : ℂ) = x := by
    have im : Algebra.adjoin ℤ {zeta p}
        = (Algebra.adjoin ℤ {zk p}).map ((Cyc p).val.restrictScalars ℤ) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [im] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨⟨y, (ringOfIntegers hz y).mpr hy⟩, rfl⟩
  have down (y : 𝓞 (Cyc p)) : ((y : Cyc p) : ℂ) ∈ Algebra.adjoin ℤ {zeta p} := by
    have im : Algebra.adjoin ℤ {zeta p}
        = (Algebra.adjoin ℤ {zk p}).map ((Cyc p).val.restrictScalars ℤ) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [im]
    exact ⟨_, (ringOfIntegers hz _).mp y.isIntegral_coe, rfl⟩
  have inj : Function.Injective fun y : 𝓞 (Cyc p) => ((y : Cyc p) : ℂ) :=
    Subtype.val_injective.comp RingOfIntegers.coe_injective
  obtain ⟨a, ha⟩ := up _ (u : Algebra.adjoin ℤ {zeta p}).2
  obtain ⟨b, hb⟩ := up _ ((u⁻¹ : (Algebra.adjoin ℤ {zeta p})ˣ) : Algebra.adjoin ℤ {zeta p}).2
  have ab : a*b = 1 := inj (by
    change ((a : Cyc p) : ℂ) * ((b : Cyc p) : ℂ) = 1
    rw [ha, hb]
    exact congrArg Subtype.val u.mul_inv)
  obtain ⟨k, v, hv, e⟩ := realUnit hz odd ⟨a, b, ab, by rw [mul_comm, ab]⟩
  have mulc (x y : 𝓞 (Cyc p)) (h : x*y = 1) : ((x : Cyc p) : ℂ) * ((y : Cyc p) : ℂ) = 1 :=
    congrArg (fun y : 𝓞 (Cyc p) => ((y : Cyc p) : ℂ)) h
  refine ⟨k, ⟨⟨_, down v⟩, ⟨_, down (v⁻¹ : (𝓞 (Cyc p))ˣ)⟩, Subtype.ext (mulc _ _ v.mul_inv),
    Subtype.ext (mulc _ _ v.inv_mul)⟩, ?_, ?_⟩
  · change (((v : 𝓞 (Cyc p)) : Cyc p) : ℂ).im = 0
    have := bar_embedding hz (Cyc p).val.toRingHom ((v : 𝓞 (Cyc p)) : Cyc p)
    apply Complex.conj_eq_iff_im.mp
    refine this.symm.trans ?_
    exact congrArg (fun y : 𝓞 (Cyc p) => ((y : Cyc p) : ℂ)) hv
  · rw [← ha, zpow_natCast]
    exact congrArg (fun y : 𝓞 (Cyc p) => ((y : Cyc p) : ℂ)) e
end Arche.Lessons.NumberFieldUnits.KummerLemma
