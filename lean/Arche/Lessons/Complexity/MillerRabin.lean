import Arche.Lessons.Complexity.MillerRabinSubgroup

/-!
# The Miller-Rabin test

Steps 1 and 4, and the theorem. Steps 2 and 3 are in `MillerRabinSubgroup`.
-/

namespace Arche.Lessons.Complexity.MillerRabin

open Finset MillerRabinSubgroup

/-- Step 1, part (a). Take the last nonidentity power. -/
theorem primeCase {n : ℕ} [Fact n.Prime] (s m : ℕ) (fac : n-1 = 2^s*m)
    (a : ZMod n) (ha : a ≠ 0) : passes a s m := by
  have last := ZMod.pow_card_sub_one_eq_one ha
  rw [fac] at last
  by_cases first : a^m = 1
  · exact .inl first
  right
  let S := (range (s+1)).filter fun i => a^(2^i*m) ≠ 1
  have ne : S.Nonempty := ⟨0,by simp [S,first]⟩
  let i := S.max' ne
  obtain ⟨h,bad⟩ := mem_filter.mp (S.max'_mem ne)
  have lt : i < s := by
    have le : i < s+1 := mem_range.mp h
    have diff : i ≠ s := fun eq => bad (by simpa only [show S.max' ne = s from eq] using last)
    omega
  have good : a^(2^(i+1)*m) = 1 := by
    by_contra fail
    have mem : i+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),fail⟩
    exact (Nat.not_succ_le_self i) (le_max' S _ mem)
  rw [show 2^(i+1)*m = 2^i*m*2 by ring, pow_mul] at good
  exact ⟨i,lt,(sq_eq_one_iff.mp good).resolve_left bad⟩

/-- Step 4. The exceptional modulus. -/
theorem nine (a : ZMod 9) : passes a 3 1 ↔ a = 1 ∨ a = 8 := by
  have small : passes a 3 1 ↔ a^1 = 1 ∨ a^(2^0*1) = -1 ∨
      a^(2^1*1) = -1 ∨ a^(2^2*1) = -1 := by
    unfold passes
    rw [show 3 = Nat.succ 2 by rfl, Nat.exists_lt_succ_right,
      Nat.exists_lt_succ_right, Nat.exists_lt_succ_right]
    simp [or_assoc]
  rw [small]
  clear small
  revert a
  decide

/-! ### Step 4: at most a quarter -/

/-- `n ≡ 1` modulo `2^ν`. -/
lemma one_mod {M : ℕ} (n : ℕ) : n ≠ 0 → (∀ p, p.Prime → p ∣ n → p ≡ 1 [MOD M]) → n ≡ 1 [MOD M] := by
  induction n using induction_on_primes with
  | zero => exact fun h => absurd rfl h
  | one => exact fun _ _ => rfl
  | prime_mul p a hp ih =>
    intro h all
    exact (all p hp (dvd_mul_right _ _)).mul
      (ih (right_ne_zero_of_mul h) fun q hq d => all q hq (d.mul_left _))

/-- Step 4: `4 |B| ≤ φ(n)` for composite `n ≠ 9`, by the number `r` of prime divisors. -/
theorem quarter {n s m j : ℕ} (hn : 3 ≤ n) (odd : Odd n) (hm : Odd m) (fac : n-1 = 2^s*m)
    (hj : common n j) (comp : ¬ n.Prime) (nine : n ≠ 9) :
    4 * Nat.card (liars n (2^j*m)) ≤ n.totient := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨k, hk, eq⟩ := ratio hn odd hm hj
  suffices h : 4 ≤ 2^(n.primeFactors.card-1) * ∏ p ∈ n.primeFactors, k p by
    rw [eq, mul_comm]
    exact Nat.mul_le_mul_left _ h
  have pr {p : ℕ} (hp : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have dv {p : ℕ} (hp : p ∈ n.primeFactors) := Nat.dvd_of_mem_primeFactors hp
  have apos {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (pr hp).factorization_pos_of_dvd hn0 (dv hp)
  have not_dvd {p : ℕ} (hp : p ∈ n.primeFactors) : ¬ p ∣ n-1 := fun d => by
    have := (Nat.dvd_sub_iff_right (by omega : 1 ≤ n) (dv hp)).mp d
    exact (pr hp).one_lt.ne' (Nat.dvd_one.mp this)
  have kpos {p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ k p := by
    refine Nat.one_le_iff_ne_zero.mpr fun z => ?_
    have := hk p hp
    rw [z, mul_zero] at this
    exact (Nat.totient_pos.mpr (pow_pos (pr hp).pos _)).ne' this
  have r1 : 1 ≤ n.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  rcases (by omega : 3 ≤ n.primeFactors.card ∨ n.primeFactors.card = 2 ∨ n.primeFactors.card = 1)
    with r | r | r
  · have a : 2^2 ≤ 2^(n.primeFactors.card-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have b : 1 ≤ ∏ p ∈ n.primeFactors, k p := Nat.one_le_iff_ne_zero.mpr
      (prod_ne_zero_iff.mpr fun p hp => Nat.one_le_iff_ne_zero.mp (kpos hp))
    exact (by norm_num : 4 = 2^2*1) ▸ Nat.mul_le_mul a b
  · obtain ⟨p, q, ne, set⟩ := card_eq_two.mp r
    have hp : p ∈ n.primeFactors := by simp [set]
    have hq : q ∈ n.primeFactors := by simp [set]
    rw [r, set, prod_pair ne]
    by_contra fail
    have prod1 : k p * k q ≤ 1 := by norm_num at fail; omega
    have both : k p = 1 ∧ k q = 1 := by
      have := Nat.mul_le_mul (kpos hp) (le_refl (k q))
      have := Nat.mul_le_mul (le_refl (k p)) (kpos hq)
      have := kpos hp
      have := kpos hq
      constructor <;> nlinarith
    -- `2^ν m` divides `n - 1`
    have cong : 2^(j+1) ∣ n-1 := (Nat.modEq_iff_dvd' (by omega)).mp
      (one_mod n hn0 fun p hp d =>
        ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr (hj p hp d)).symm).symm
    have whole : 2^(j+1) * m ∣ n-1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm))
        cong (fac ▸ dvd_mul_left _ _)
    -- so the exponents are 1 and `p - 1` divides `n - 1`
    have single {p : ℕ} (hp : p ∈ n.primeFactors) (one : k p = 1) :
        n.factorization p = 1 ∧ p-1 ∣ n-1 := by
      have d : (p^n.factorization p).totient ∣ n-1 := by
        rw [hk p hp, one, mul_one]
        exact (mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)).trans whole
      rw [Nat.totient_prime_pow (pr hp) (apos hp)] at d
      refine ⟨?_, (dvd_mul_left _ _).trans d⟩
      by_contra bad
      have := apos hp
      exact not_dvd hp (((dvd_pow_self p (by omega)).mul_right _).trans d)
    have hnpq : n = p * q := by
      have h := Nat.prod_primeFactors_pow_factorization hn0
      rw [set, prod_pair ne, (single hp both.1).1, (single hq both.2).1, pow_one, pow_one] at h
      exact h
    have cross {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (d : p-1 ∣ p*q-1) : p-1 ∣ q-1 := by
      have e : p*q-1 = (p-1)*q + (q-1) := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hp
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hq
        simp only [Nat.add_sub_cancel]
        rw [Nat.sub_eq_iff_eq_add (Nat.mul_pos (by omega) (by omega))]
        ring
      rw [e] at d
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp d
    have p1 := (pr hp).one_lt
    have q1 := (pr hq).one_lt
    have a := cross p1 q1 (hnpq ▸ (single hp both.1).2)
    have b := cross q1 p1 (by rw [mul_comm]; exact hnpq ▸ (single hq both.2).2)
    have := Nat.dvd_antisymm a b
    omega
  · obtain ⟨p, set⟩ := card_eq_one.mp r
    have hp : p ∈ n.primeFactors := by simp [set]
    have pow : n = p^n.factorization p := by
      have h := Nat.prod_primeFactors_pow_factorization hn0
      rw [set, prod_singleton] at h
      exact h
    have p2 := (pr hp).two_le
    have pne : p ≠ 2 := fun h => by
      have := dv hp
      rw [h] at this
      obtain ⟨k, hk⟩ := odd
      omega
    have a2 : 2 ≤ n.factorization p := by
      have := apos hp
      by_contra small
      rw [show n.factorization p = 1 by omega, pow_one] at pow
      exact comp (pow ▸ pr hp)
    -- `p^(a-1)` divides `k`, as `p` does not divide `2^ν g`
    have dk : p^(n.factorization p-1) ∣ k p := by
      have d : p^(n.factorization p-1) ∣ 2^(j+1) * m.gcd (p^n.factorization p).totient * k p := by
        rw [← hk p hp, Nat.totient_prime_pow (pr hp) (apos hp)]
        exact dvd_mul_right _ _
      refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _ ?_) d
      refine Nat.Coprime.mul_right (((Nat.coprime_primes (pr hp) Nat.prime_two).mpr pne).pow_right _)
        ((Nat.Prime.coprime_iff_not_dvd (pr hp)).mpr fun d => not_dvd hp ?_)
      exact (d.trans (Nat.gcd_dvd_left _ _)).trans (fac ▸ dvd_mul_left _ _)
    have low := Nat.le_of_dvd (kpos hp) dk
    rw [r, set, prod_singleton]
    norm_num
    refine le_trans ?_ low
    rcases a2.eq_or_lt with a | a
    · have : p ≠ 3 := fun h => nine (by rw [pow, ← a, h]; norm_num)
      have : p ≠ 4 := fun h => by have := pr hp; rw [h] at this; exact absurd this (by decide)
      rw [← a]
      norm_num
      omega
    · calc 4 = 2^2 := rfl
        _ ≤ p^2 := Nat.pow_le_pow_left p2 2
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Witnesses among the numbers `1, …, n-1` -/

/-- `a` is a witness against `n`, where `n - 1 = 2^s m`. -/
def IsWitness (n s m a : ℕ) : Prop :=
  ¬ a^m ≡ 1 [MOD n] ∧ ∀ i < s, ¬ (a:ℤ)^(2^i*m) ≡ -1 [ZMOD n]

lemma not_witness (n s m a : ℕ) : ¬ IsWitness n s m a ↔ passes (a : ZMod n) s m := by
  have one : a^m ≡ 1 [MOD n] ↔ (a : ZMod n)^m = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  have neg (i : ℕ) : (a:ℤ)^(2^i*m) ≡ -1 [ZMOD n] ↔ (a : ZMod n)^(2^i*m) = -1 := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rfl
  unfold IsWitness passes
  simp only [one, neg]
  rw [not_and_or, not_not]
  push Not
  rfl

open Classical in
/-- Part (b), as a bound for the numbers that are not witnesses. -/
theorem few {n s m : ℕ} (hn : 3 ≤ n) (odd : Odd n) (hm : Odd m) (fac : n-1 = 2^s*m)
    (comp : ¬ n.Prime) : 4 * #{a ∈ Icc 1 (n-1) | ¬ IsWitness n s m a} ≤ n-1 := by
  by_cases h9 : n = 9
  · subst h9
    have hm1 : m = 1 ∧ s = 3 := by
      have le : m ∣ 8 := ⟨2^s, by rw [mul_comm]; exact fac⟩
      have := Nat.le_of_dvd (by decide) le
      have m1 : m = 1 := by
        obtain ⟨t, rfl⟩ := hm
        have : t ≤ 3 := by omega
        interval_cases t <;> revert le <;> decide
      refine ⟨m1, Nat.pow_right_injective (le_refl 2) ?_⟩
      rw [m1] at fac
      simpa using fac.symm
    obtain ⟨rfl, rfl⟩ := hm1
    have sub : {a ∈ Icc 1 (9-1) | ¬ IsWitness 9 3 1 a} ⊆ ({1, 8} : Finset ℕ) := by
      intro a ha
      obtain ⟨r, h⟩ := mem_filter.mp ha
      have h := (nine _).mp ((not_witness _ _ _ _).mp h)
      have fin : ∀ a : ℕ, a ∈ Icc 1 (9-1) → ((a : ZMod 9) = 1 ∨ (a : ZMod 9) = 8) → a = 1 ∨ a = 8 := by
        decide
      simpa using fin a r h
    have := card_le_card sub
    rw [card_pair (by decide)] at this
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, hj, -, sub⟩ := containment (s := s) hn odd hm
  have inj : #{a ∈ Icc 1 (n-1) | ¬ IsWitness n s m a} ≤ Nat.card (liars n (2^j*m)) := by
    rw [Nat.card_eq_fintype_card, ← card_univ,
      ← card_image_of_injective univ (f := fun x : liars n (2^j*m) => ((x : (ZMod n)ˣ) : ZMod n))
        (Units.val_injective.comp Subtype.val_injective)]
    refine card_le_card_of_injOn (fun a => (a : ZMod n)) ?_ ?_
    · intro a ha
      obtain ⟨⟨u, hu⟩, h⟩ := sub a ((not_witness _ _ _ _).mp (mem_filter.mp ha).2)
      refine mem_image.mpr ⟨⟨u, ?_⟩, mem_univ _, hu⟩
      rw [← hu] at h
      exact h.imp (fun h => Units.ext (by simpa using h)) fun h => Units.ext (by simpa using h)
    · intro a ha b hb h
      have ha := mem_Icc.mp (mem_filter.mp ha).1
      have hb := mem_Icc.mp (mem_filter.mp hb).1
      have h := congrArg ZMod.val h
      dsimp only at h
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  have q := quarter hn odd hm fac hj comp h9
  have t := Nat.totient_lt n (by omega)
  omega

open Classical in
/-- logic.complexity.miller-rabin.proof. Let `n ≥ 3` be odd and `n - 1 = 2^s m` with odd `m`.
(a) A prime `n` has no witness. (b) If `n` is composite, at least `3/4 (n-1)` of the numbers
`1, …, n-1` are witnesses. Among all `k`-tuples of these numbers, the proportion of the tuples
without a witness is then at most `4^(-k)`. -/
theorem millerRabin (n s m : ℕ) (hn : 3 ≤ n) (odd : Odd n) (hm : Odd m) (fac : n-1 = 2^s*m) :
    (n.Prime → ∀ a ∈ Icc 1 (n-1), ¬ IsWitness n s m a) ∧
    (¬ n.Prime → 3/4 * ((n:ℝ)-1) ≤ #{a ∈ Icc 1 (n-1) | IsWitness n s m a}) ∧
    (¬ n.Prime → ∀ k : ℕ,
      (#{t ∈ Fintype.piFinset fun _ : Fin k => Icc 1 (n-1) | ∀ i, ¬ IsWitness n s m (t i)} : ℝ) /
        #(Fintype.piFinset fun _ : Fin k => Icc 1 (n-1)) ≤ ((4:ℝ)^k)⁻¹) := by
  have cast : ((n-1 : ℕ) : ℝ) = (n:ℝ)-1 := by push_cast [show 1 ≤ n by omega]; rfl
  refine ⟨fun pr a ha => ?_, fun comp => ?_, fun comp k => ?_⟩
  · have : Fact n.Prime := ⟨pr⟩
    refine (not_witness _ _ _ _).mpr (primeCase s m fac _ fun h => ?_)
    have ha := mem_Icc.mp ha
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  · have f : (4:ℝ) * #{a ∈ Icc 1 (n-1) | ¬ IsWitness n s m a} ≤ (n-1 : ℕ) := by
      exact_mod_cast few hn odd hm fac comp
    have all : (#{a ∈ Icc 1 (n-1) | IsWitness n s m a} : ℝ) +
        #{a ∈ Icc 1 (n-1) | ¬ IsWitness n s m a} = (n-1 : ℕ) := by
      have h := card_filter_add_card_filter_not (s := Icc 1 (n-1)) (IsWitness n s m)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact_mod_cast h
    rw [← cast]
    linarith
  · have f : (4:ℝ) * #{a ∈ Icc 1 (n-1) | ¬ IsWitness n s m a} ≤ (n-1 : ℕ) := by
      exact_mod_cast few hn odd hm fac comp
    have set : {t ∈ Fintype.piFinset fun _ : Fin k => Icc 1 (n-1) | ∀ i, ¬ IsWitness n s m (t i)} =
        Fintype.piFinset fun _ : Fin k => {a ∈ Icc 1 (n-1) | ¬ IsWitness n s m a} := by
      ext t
      simp only [mem_filter, Fintype.mem_piFinset, forall_and]
    have pos : (0:ℝ) < (n-1 : ℕ) := by exact_mod_cast (by omega : 0 < n-1)
    rw [set, Fintype.card_piFinset_const, Fintype.card_piFinset_const, Nat.card_Icc,
      Nat.add_sub_cancel]
    push_cast only [Nat.cast_pow]
    rw [← div_pow, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_iff₀ pos]
    linarith

end Arche.Lessons.Complexity.MillerRabin
