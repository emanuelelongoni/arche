import Mathlib
namespace Arche.Lessons.Primes.FermatDivisors

def F (n : ℕ) := 2 ^ (2 ^ n) + 1

private theorem period {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (x : ZMod p) (n : ℕ) (h : x ^ (2 ^ n) = -1) :
    orderOf x = 2 ^ (n+1) ∧ p ≡ 1 [MOD 2 ^ (n+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  have full : x ^ (2 ^ (n+1)) = 1 := by rw [pow_succ, pow_mul, h]; norm_num
  have hx : x ≠ 0 := by
    intro e
    simp [e, zero_pow (show 2 ^ (n+1) ≠ 0 by positivity)] at full
  let u := Units.mk0 x hx
  have divides := orderOf_dvd_of_pow_eq_one full
  have half : ¬orderOf x ∣ 2 ^ n := by
    intro d
    have e := orderOf_dvd_iff_pow_eq_one.mp d
    rw [h] at e
    have z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -e
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
      ((ZMod.natCast_eq_zero_iff 2 p).mp z)
  have exactOrder : orderOf x = 2 ^ (n+1) := by
    obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp divides
    have hj' : ¬j ≤ n := fun le => half (by rw [ej]; exact pow_dvd_pow 2 le : orderOf x ∣ 2 ^ n)
    rw [ej, show j = n+1 by omega]
  have size : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp, ← orderOf_units] at size
  change orderOf x ∣ p - 1 at size
  rw [exactOrder] at size
  exact ⟨exactOrder, ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr size).symm⟩

private lemma first (n p : ℕ) (hp : p.Prime) (d : p ∣ F n) :
    orderOf (2 : ZMod p) = 2 ^ (n+1) ∧ p ≡ 1 [MOD 2 ^ (n+1)] := by
  have odd : 2 < p := by
    have := hp.two_le
    by_contra! h
    obtain rfl : p = 2 := by omega
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right
      (dvd_pow (dvd_refl 2) (by positivity : 2 ^ n ≠ 0))).mp d)
  apply period hp odd
  apply eq_neg_of_add_eq_zero_left
  simpa [F] using (ZMod.natCast_eq_zero_iff _ p).mpr d

-- A common prime divisor would give the same order at both indices.
private lemma disjoint (i j p : ℕ) (hp : p.Prime) (di : p ∣ F i) (dj : p ∣ F j) :
    i = j := by
  have eq := (first i p hp di).1.symm.trans (first j p hp dj).1
  exact Nat.add_right_cancel (Nat.pow_right_injective (by decide : 1 < 2) eq)

private lemma second (k : ℕ) (hk : 1 ≤ k) :
    {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 2 ^ k]}.Infinite := by
  have ex (n : ℕ) : ∃ p, p.Prime ∧ p ∣ F n := by
    apply Nat.exists_prime_and_dvd
    unfold F
    have : 0 < 2 ^ (2 ^ n) := by positivity
    omega
  choose q prime divides using ex
  let f := fun i => q (k-1+i)
  have inj : Function.Injective f := by
    intro i j e
    change q (k-1+i) = q (k-1+j) at e
    exact Nat.add_left_cancel (disjoint _ _ _ (prime _) (divides (k-1+i))
      (by rw [e]; exact divides (k-1+j)))
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨prime _, (first _ _ (prime _) (divides (k-1+i))).2.of_dvd
    (pow_dvd_pow 2 (by omega))⟩

private lemma sieve (p : ℕ) (hp : p.Prime) (d : p ∣ F 5) (bound : p ≤ 641) :
    p = 641 := by
  have r : p % 64 = 1 := (first 5 p hp d).2
  have candidates : p = 65 ∨ p = 129 ∨ p = 193 ∨ p = 257 ∨ p = 321 ∨
      p = 385 ∨ p = 449 ∨ p = 513 ∨ p = 577 ∨ p = 641 := by
    have := hp.two_le
    omega
  have residues : 2^32 % 193 = 108 ∧ 2^32 % 257 = 1 ∧
      2^32 % 449 = 324 ∧ 2^32 % 577 = 287 := by decide
  have rem : (2^32 % p + 1) % p = 0 := by
    rw [Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd d
  have primes : p = 193 ∨ p = 257 ∨ p = 449 ∨ p = 577 ∨ p = 641 := by
    rcases candidates with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num at hp <;> norm_num
  rcases primes with h|h|h|h|h
  · rw [h, residues.1] at rem; contradiction
  · rw [h, residues.2.1] at rem; contradiction
  · rw [h, residues.2.2.1] at rem; contradiction
  · rw [h, residues.2.2.2] at rem; contradiction
  · exact h

private lemma third : Nat.minFac (F 5) = 641 ∧ F 5 = 641 * 6700417 := by
  have fac : F 5 = 641 * 6700417 := by norm_num [F]
  let p := Nat.minFac (F 5)
  have hp : p.Prime := Nat.minFac_prime (by rw [fac]; decide)
  have d : p ∣ F 5 := Nat.minFac_dvd _
  have bound : p ≤ 641 := Nat.minFac_le_of_dvd (by decide) (by rw [fac]; exact dvd_mul_right _ _)
  exact ⟨sieve p hp d bound,fac⟩

/-- x.nt.primes.fermat-divisors.solution, parts (a), (b), (c). -/
theorem solution :
    (∀ n p : ℕ, p.Prime → p ∣ F n →
      orderOf (2 : ZMod p) = 2 ^ (n+1) ∧ p ≡ 1 [MOD 2 ^ (n+1)]) ∧
    (∀ k : ℕ, 1 ≤ k → {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 2 ^ k]}.Infinite) ∧
    Nat.minFac (F 5) = 641 ∧ F 5 = 641 * 6700417 :=
  ⟨first, second, third⟩

end Arche.Lessons.Primes.FermatDivisors




