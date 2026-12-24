import Mathlib

namespace Arche.Lessons.Primes.Fermat

def F (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 1

private lemma size (n : ℕ) : 3 ≤ F n := by
  have h : 2 ^ 1 ≤ (2 : ℕ) ^ (2 ^ n) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (by positivity))
  unfold F
  omega

private lemma product (n : ℕ) : ∏ i ∈ Finset.range n, F i = F n - 2 := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    unfold F
    rw [pow_succ 2 n, pow_mul]
    have pos : 0 < (2 : ℕ) ^ (2 ^ n) := by positivity
    generalize (2 : ℕ) ^ (2 ^ n) = x at *
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [show y.succ + 1 - 2 = y by omega]
    have e : y.succ ^ 2 + 1 = y * (y.succ + 1) + 2 := by simp only [Nat.succ_eq_add_one]; ring
    omega

private lemma common {m n d : ℕ} (lt : m < n) (hm : d ∣ F m) (hn : d ∣ F n) :
    d = 1 := by
  have dv : d ∣ F n - 2 := by
    rw [← product]
    exact dvd_trans hm (Finset.dvd_prod_of_mem F (Finset.mem_range.mpr lt))
  have two : d ∣ 2 := by
    have := Nat.dvd_sub hn dv
    rwa [show F n - (F n - 2) = 2 by have := size n; omega] at this
  have even : 2 ∣ (2 : ℕ) ^ (2 ^ n) := dvd_pow_self _ (by positivity)
  refine (Nat.prime_two.eq_one_or_self_of_dvd d two).resolve_right ?_
  rintro rfl
  exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right even).mp hn)

/-- nt.primes.fermat-coprime.proof -/
theorem fermatPair :
    (∀ n, ∏ i ∈ Finset.range n, F i = F n - 2) ∧
    ∀ m n : ℕ, m ≠ n → ∀ d : ℕ, d ∣ F m → d ∣ F n → d = 1 := by
  refine ⟨product, ?_⟩
  intro m n ne d hm hn
  rcases ne.lt_or_gt with h | h
  · exact common h hm hn
  · exact common h hn hm

/-- nt.primes.infinite.proof-fermat-numbers -/
theorem fermatPrimes : Set.Infinite {p : ℕ | p.Prime} := by
  let q := fun n => (F n).minFac
  have prime (n) : (q n).Prime := Nat.minFac_prime (by have := size n; omega)
  have dv (n) : q n ∣ F n := Nat.minFac_dvd _
  have inj : Function.Injective q := by
    intro m n eq
    by_contra ne
    exact (prime m).ne_one (fermatPair.2 m n ne _ (dv m) (eq.symm ▸ dv n))
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  exact prime n

private lemma larger (p : ℕ) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p - 1 ∧ p ∣ q - 1 ∧ p < q := by
  have bound : 2 ^ 2 ≤ (2 : ℕ) ^ p := Nat.pow_le_pow_right (by decide) hp.two_le
  obtain ⟨q, hq, dv⟩ := Nat.exists_prime_and_dvd (show 2 ^ p - 1 ≠ 1 by omega)
  let : Fact q.Prime := ⟨hq⟩
  have power : (2 : ZMod q) ^ p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have inv : (2 : ZMod q) * 2 ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.pos, power]
  let u : (ZMod q)ˣ := ⟨2, 2 ^ (p - 1), inv, (mul_comm _ _).trans inv⟩
  have up : u ^ p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact power)
  have ord : orderOf u = p := by
    refine (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one up)).resolve_left ?_
    intro one
    have eq : (2 : ZMod q) = 1 := congrArg Units.val (orderOf_eq_one_iff.mp one)
    have z : (1 : ZMod q) = 0 := by linear_combination eq
    exact one_ne_zero z
  have divides : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [ord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at divides
  have le := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) divides
  exact ⟨q, hq, dv, divides, by have := hq.two_le; omega⟩

/-- nt.primes.infinite.proof-order-of-two -/
theorem orderPrimes : Set.Infinite {p : ℕ | p.Prime} := by
  intro fin
  obtain ⟨p, hp, maxp⟩ := fin.exists_maximalFor id _ ⟨2, Nat.prime_two⟩
  obtain ⟨q, hq, _, _, lt⟩ := larger p hp
  exact lt.not_ge (maxp hq lt.le)

end Arche.Lessons.Primes.Fermat
