import Arche.Developments.NoNumberToDivide.Claim1

set_option autoImplicit false

namespace Arche.Developments.NoNumberToDivide.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.whole.splitting.no-number-to-divide`, stated in the section
"Give s a value".

`R` is the ring of all `a + b s` with `s ^ 2 = -5`. The integers modulo `p` are `ZMod p`. The number
of cosets of an ideal `I` is `Nat.card (R ⧸ I)`.
-/

open Ideal Claim1
open Arche.Lessons.QuadraticIdeals.Five hiding R

/-- `a + b s ↦ a + b r`, for a square root `r` of `-5` in the integers modulo `p`. -/
noncomputable def value (p : ℕ) (r : ZMod p) (h : r ^ 2 = -5) : R →+* ZMod p :=
  (QuadraticAlgebra.lift (a := (-5 : ℤ)) (b := 0) ⟨r, by simp [← h, sq]⟩).toRingHom

theorem value_s (p : ℕ) (r : ZMod p) (h : r ^ 2 = -5) : value p r h s = r := by
  simp [value, s]

theorem value_apply (p : ℕ) (r : ZMod p) (h : r ^ 2 = -5) (a b : ℤ) :
    value p r h (a + b * s) = a + b * r := by
  rw [map_add, map_mul, map_intCast, map_intCast, value_s]

theorem cong_iff (p : ℕ) (r : ℤ) : r ^ 2 ≡ -5 [ZMOD p] ↔ (r : ZMod p) ^ 2 = -5 := by
  rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rfl

theorem value_surjective (p : ℕ) (r : ZMod p) (h : r ^ 2 = -5) :
    Function.Surjective (value p r h) := by
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨a, map_intCast _ a⟩

theorem ker_value (p : ℕ) (r : ℤ) (h : (r : ZMod p) ^ 2 = -5) :
    RingHom.ker (value p r h) = span {(p : R), s - r} := by
  apply le_antisymm
  · rintro ⟨a, b⟩ hz
    rw [RingHom.mem_ker, mk_eq, value_apply] at hz
    have d : ((a + b * r : ℤ) : ZMod p) = 0 := by push_cast; exact hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp d
    rw [mem_span_pair]
    refine ⟨k, b, ?_⟩
    have e : (a : R) + b * r = p * k := by exact_mod_cast hk
    rw [mk_eq]
    linear_combination -e
  · rw [span_le]
    rintro x (rfl | rfl)
    · simp
    · simp [value_s]

theorem card_ideal (p : ℕ) (r : ℤ) (h : (r : ZMod p) ^ 2 = -5) :
    Nat.card (R ⧸ span {(p : R), s - r}) = p := by
  rw [← ker_value p r h,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (value_surjective p r h)).toEquiv,
    Nat.card_zmod]

theorem norm_natCast (p : ℕ) : absNorm (span {(p : R)}) = p ^ 2 := by
  rw [absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply]
  simp [QuadraticAlgebra.norm_def, sq, Int.natAbs_mul]

theorem product (p : ℕ) (hp : p.Prime) (r t : ℤ) (h : (r : ZMod p) ^ 2 = -5)
    (ht : (t : ZMod p) = -r) :
    span {(p : R), s - r} * span {(p : R), s - t} = span {(p : R)} := by
  have h' : (t : ZMod p) ^ 2 = -5 := by rw [ht, neg_sq, h]
  apply sameSize
  · rw [span_pair_mul_span_pair, span_le]
    have e1 : (((r + t : ℤ)) : ZMod p) = 0 := by push_cast; rw [ht]; ring
    have e2 : (((r * t - 5 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [ht]; linear_combination -h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e1
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e2
    have hk' : (r : R) + t = p * k := by exact_mod_cast hk
    have hl' : (r : R) * t - 5 = p * l := by exact_mod_cast hl
    rintro x (rfl | rfl | rfl | rfl) <;> apply mem_span_singleton.mpr
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨l - k * s, by linear_combination s_sq - s * hk' + hl'⟩
  · rw [map_mul, norm_natCast, (absNorm_apply _).trans (card_ideal p r h),
      (absNorm_apply _).trans (card_ideal p t h'), sq]
  · rw [norm_natCast]; exact pow_ne_zero 2 hp.ne_zero

/-- An ideal with `p` cosets gives a value for `s` modulo `p`. -/
theorem value_of_card (p : ℕ) (hp : p.Prime) (I : Ideal R) (n : Nat.card (R ⧸ I) = p) :
    ∃ r : ℤ, (r : ZMod p) ^ 2 = -5 := by
  have : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (n.symm ▸ hp.ne_zero)
  let : Fintype (R ⧸ I) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at n
  let g := (ZMod.ringEquivOfPrime _ hp n).symm.toRingHom.comp (Ideal.Quotient.mk I)
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (g s)
  exact ⟨r, by rw [hr, ← map_pow, s_sq, map_neg, map_ofNat]⟩

theorem inert (p : ℕ) (hp : p.Prime) (h : ¬ ∃ r : ℤ, (r : ZMod p) ^ 2 = -5) :
    IsField (R ⧸ span {(p : R)}) := by
  have ne : span {(p : R)} ≠ ⊤ := by
    intro e
    have := norm_natCast p
    rw [e, absNorm_top] at this
    exact (Nat.one_lt_pow two_ne_zero hp.one_lt).ne this
  obtain ⟨M, hM, le⟩ := exists_le_maximal _ ne
  have d : absNorm M ∣ p ^ 2 := norm_natCast p ▸ absNorm_dvd_absNorm_of_le le
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp d
  have k2 : k = 2 := by
    interval_cases k
    · exact absurd (absNorm_eq_one_iff.mp (by simpa using e)) hM.ne_top
    · rw [pow_one, absNorm_apply] at e
      exact absurd (value_of_card p hp M e) h
    · rfl
  have eq : span {(p : R)} = M := sameSize le (by rw [norm_natCast, e, k2])
    (by rw [e]; exact pow_ne_zero _ hp.ne_zero)
  rw [eq]
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).mp hM

theorem P_eq : span ({3, 1 + 2 * s} : Set R) = span {3, s - 1} := by
  apply le_antisymm <;> rw [span_le] <;> rintro x (rfl | rfl)
  · exact subset_span (by simp)
  · exact mem_span_pair.mpr ⟨1, 2, by ring⟩
  · exact subset_span (by simp)
  · exact mem_span_pair.mpr ⟨s, -1, by ring⟩

/-- The claim `m3`. -/
theorem certificate :
    -- the values of `s` modulo 2, 3, 5, 7 and 11
    ((∀ r : ZMod 2, r ^ 2 = -5 ↔ r = 1) ∧
      (∀ r : ZMod 3, r ^ 2 = -5 ↔ r = 1 ∨ r = 2) ∧
      (∀ r : ZMod 5, r ^ 2 = -5 ↔ r = 0) ∧
      (∀ r : ZMod 7, r ^ 2 = -5 ↔ r = 3 ∨ r = 4) ∧
      (∀ r : ZMod 11, r ^ 2 ≠ -5)) ∧
    -- a value `r` of `s` modulo `p`: `a + b s ↦ a + b r` is a ring homomorphism onto the integers
    -- modulo `p`, its kernel is `(p, s - r)`, and this is a prime ideal with `p` cosets
    (∀ p : ℕ, p.Prime → ∀ r : ℤ, r ^ 2 ≡ -5 [ZMOD p] →
      (∃ f : R →+* ZMod p, (∀ a b : ℤ, f (a + b * s) = a + b * r) ∧ Function.Surjective f ∧
        RingHom.ker f = span {(p : R), s - r}) ∧
      (span {(p : R), s - r}).IsPrime ∧ Nat.card (R ⧸ span {(p : R), s - r}) = p) ∧
    -- the product of the ideals that belong to `r` and to `-r`
    (∀ p : ℕ, p.Prime → ∀ r t : ℤ, r ^ 2 ≡ -5 [ZMOD p] → t ≡ -r [ZMOD p] →
      span {(p : R), s - r} * span {(p : R), s - t} = span {(p : R)}) ∧
    -- no value: calculating modulo `p` is calculating in a field with `p ^ 2` elements
    (∀ p : ℕ, p.Prime → (¬ ∃ r : ℤ, r ^ 2 ≡ -5 [ZMOD p]) →
      IsField (R ⧸ span {(p : R)}) ∧ Nat.card (R ⧸ span {(p : R)}) = p ^ 2) ∧
    -- `(5) = (s) ^ 2`
    span {(5 : R)} = span {s} ^ 2 ∧
    -- `P = (3, 1 + 2 s)` is `(3, s - 1)`
    span ({3, 1 + 2 * s} : Set R) = span {3, s - 1} := by
  refine ⟨by decide, fun p hp r h => ?_, fun p hp r t h ht => ?_, fun p hp h => ?_, ?_, P_eq⟩
  · have h' := (cong_iff p r).mp h
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨⟨value p r h', value_apply p r h', value_surjective p r h', ker_value p r h'⟩, ?_,
      card_ideal p r h'⟩
    rw [← ker_value p r h']
    exact RingHom.ker_isPrime _
  · refine product p hp r t ((cong_iff p r).mp h) ?_
    have := (ZMod.intCast_eq_intCast_iff t (-r) p).mpr ht
    rw [this, Int.cast_neg]
  · simp only [cong_iff] at h
    refine ⟨inert p hp h, ?_⟩
    have := norm_natCast p
    rwa [absNorm_apply] at this
  · rw [span_singleton_pow, s_sq, span_singleton_neg]

end Arche.Developments.NoNumberToDivide.Claim3
