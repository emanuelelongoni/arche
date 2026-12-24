import Arche.Lessons.DedekindZeta.SharedPrimes
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.RamificationInertia.Basic

/-! Exponents of a prime ideal in the elements of a number field, for
`nt.dedekind-zeta.false-zeta.witness`. -/

namespace Arche.Lessons.DedekindZeta.SharedOrder
open NumberField Ideal IsDedekindDomain Module
open Arche.Lessons.DedekindZeta.SharedPrimes
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (Q : HeightOneSpectrum (𝓞 K))

/-- The exponent of the prime ideal `Q` in the factorisation of `x ≠ 0`. -/
def ord (x : K) : ℤ := -WithZero.log (Q.valuation K x)

variable {x y : K}

lemma ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : ord Q (x * y) = ord Q x + ord Q y := by
  rw [ord, map_mul, WithZero.log_mul (by simpa using hx) (by simpa using hy), ord, ord]; ring

lemma ord_pow (n : ℕ) : ord Q (x ^ n) = n * ord Q x := by
  rw [ord, map_pow, WithZero.log_pow, ord, nsmul_eq_mul]; ring

lemma min_le_ord (hx : x ≠ 0) (hy : y ≠ 0) (h : x + y ≠ 0) :
    min (ord Q x) (ord Q y) ≤ ord Q (x + y) := by
  have := (Q.valuation K).map_add x y
  have vx : Q.valuation K x ≠ 0 := by simpa using hx
  have vy : Q.valuation K y ≠ 0 := by simpa using hy
  have vs : Q.valuation K (x + y) ≠ 0 := (Valuation.ne_zero_iff _).mpr h
  rw [le_max_iff, ← WithZero.log_le_log vs vx, ← WithZero.log_le_log vs vy] at this
  simp only [ord]; omega

lemma ord_nonneg {x : 𝓞 K} (hx : x ≠ 0) : 0 ≤ ord Q (x : K) := by
  have h := Q.valuation_le_one (K := K) x
  have v : Q.valuation K (x : K) ≠ 0 := by simpa using hx
  rw [← WithZero.log_le_log v one_ne_zero, WithZero.log_one] at h
  simp only [ord]; omega

lemma ord_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < ord Q (x : K) ↔ x ∈ Q.asIdeal := by
  have v : Q.valuation K (x : K) ≠ 0 := by simpa using hx
  rw [← Q.valuation_lt_one_iff_mem (K := K), ← WithZero.log_lt_log v one_ne_zero, WithZero.log_one]
  simp only [ord]; omega

lemma ord_eq_zero {x : 𝓞 K} (h : x ∉ Q.asIdeal) : ord Q (x : K) = 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact h (zero_mem _)
  have a := ord_nonneg Q hx
  have b := mt (ord_pos Q hx).mp h
  omega

/-- The exponent of `p` is the ramification index. -/
lemma ord_prime {p : ℕ} (hp : p.Prime) (hQ : Q.asIdeal ∈ Over K p) :
    ord Q (p : K) = Q.asIdeal.ramificationIdx ℤ := by
  have := hQ.1
  have := hQ.2
  have p0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : Ideal.map (algebraMap ℤ (𝓞 K)) (span {(p : ℤ)}) = span {(p : 𝓞 K)} := by
    rw [map_span, Set.image_singleton]; simp
  rw [ramificationIdx_eq_multiplicity (span {(p : ℤ)}) Q.asIdeal (by rw [e]; simpa using p0), e]
  have := Q.valuation_of_algebraMap (K := K) (p : 𝓞 K)
  rw [Q.intValuation_eq_exp_neg_multiplicity p0] at this
  rw [ord, ← map_natCast (algebraMap (𝓞 K) K), this, WithZero.log_exp, neg_neg]

/-- If `8` divides the exponent of `p` for every prime ideal above `p` in a field of degree `8`,
there is only one prime ideal above `p`, and its norm is `p`. -/
theorem totally_ramified (h8 : finrank ℚ K = 8) {p : ℕ} (hp : p.Prime)
    (h : ∀ Q : HeightOneSpectrum (𝓞 K), Q.asIdeal ∈ Over K p → (8 : ℤ) ∣ ord Q (p : K)) :
    (Over K p).ncard = 1 ∧ ∀ P ∈ Over K p, absNorm P = p := by
  have := maximal hp
  have := (over_finite K hp).fintype
  have sum : ∑ P : Over K p, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = 8 := by
    rw [← h8, ← RingOfIntegers.rank K]
    exact sum_ramification_inertia_eq_finrank _ _
  have big (P : Over K p) : 8 ≤ P.1.ramificationIdx ℤ ∧ 1 ≤ P.1.inertiaDeg ℤ := by
    have pr := P.2.1
    let Q : HeightOneSpectrum (𝓞 K) := ⟨P.1, pr, ne_bot_of_mem_primesOver (bot_ne hp) P.2⟩
    have d := h Q P.2
    rw [ord_prime Q hp P.2] at d
    have : 8 ∣ P.1.ramificationIdx ℤ := by exact_mod_cast d
    exact ⟨Nat.le_of_dvd (P.1.ramificationIdx_pos ℤ) this, P.1.inertiaDeg_pos ℤ⟩
  have card : Fintype.card (Over K p) ≤ 1 := by
    have : ∑ P : Over K p, 8 ≤ 8 := by
      rw [← sum]
      conv_lhs => rw [sum]
      exact Finset.sum_le_sum fun P _ => by have := big P; nlinarith
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  obtain ⟨⟨P₀, hP₀⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have pos : 0 < Fintype.card (Over K p) := Fintype.card_pos_iff.mpr ⟨⟨P₀, hP₀⟩⟩
  refine ⟨by rw [← Set.fintypeCard_eq_ncard]; omega, fun P hP => ?_⟩
  have le := Finset.single_le_sum (f := fun P : Over K p => P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨P, hP⟩)
  rw [sum] at le
  have b := big ⟨P, hP⟩
  have f1 : P.inertiaDeg ℤ = 1 := by
    have : P.ramificationIdx ℤ * P.inertiaDeg ℤ ≤ 8 := le
    have b1 : 8 ≤ P.ramificationIdx ℤ := b.1
    have b2 : 1 ≤ P.inertiaDeg ℤ := b.2
    nlinarith
  have := hP.1
  have := hP.2
  rw [← pow_inertiaDeg p P, f1, pow_one]

end
end Arche.Lessons.DedekindZeta.SharedOrder
