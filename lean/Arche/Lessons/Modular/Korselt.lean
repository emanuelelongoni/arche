import Mathlib

open Polynomial Finset
namespace Arche.Lessons.Modular.Korselt

def Fixes (n : ℕ) := ∀ a : ℤ, (n : ℤ) ∣ a^n - a

def Conditions (n : ℕ) :=
  Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p-1 ∣ n-1

variable {n : ℕ}

private lemma reduceAt (h : Fixes n) {p : ℕ} (hd : p ∣ n) (a : ℤ) :
    (a : ZMod p)^n = a := by
  apply sub_eq_zero.mp
  rw [← Int.cast_pow, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_trans (by exact_mod_cast hd : (p : ℤ) ∣ n) (h a)

-- Step 1. Test the integer p itself.
private lemma noSquare (hn : 0 < n) (h : Fixes n) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hlt : p < p*p := by nlinarith [hp.two_le]
  have hn2 : 2 ≤ n := by have := Nat.le_of_dvd hn hd; have := hp.two_le; omega
  have pow : (p : ℤ) * p ∣ (p : ℤ)^n := by
    rw [← sq]
    exact pow_dvd_pow _ hn2
  have sub : (p : ℤ) * p ∣ (p : ℤ)^n - p :=
    dvd_trans (by exact_mod_cast hd : (p : ℤ) * p ∣ n) (h p)
  have impossible : (p : ℤ) * p ∣ p := by simpa using dvd_sub pow sub
  exact Nat.not_dvd_of_pos_of_lt hp.pos hlt (by exact_mod_cast impossible)

-- Step 2. Lift a generator and cancel its invertible class.
private lemma exponent (hn : 0 < n) (h : Fixes n) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
    p-1 ∣ n-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (g : ZMod p)
  have eq := reduceAt h hd a
  rw [ha] at eq
  have unit : g^n = g := Units.ext (by rw [Units.val_pow_eq_pow_val, eq])
  have one : g^(n-1) = 1 := by
    apply mul_right_cancel (b := g)
    rw [← pow_succ, Nat.sub_add_cancel hn, unit, one_mul]
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  rw [← hg]
  exact orderOf_dvd_iff_pow_eq_one.mpr one

-- Step 3. Work in each prime field, including the zero class.
private lemma eachPrime (hn : 0 < n) (h : Conditions n) (a : ℤ)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : (p : ℤ) ∣ a^n - a := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, sub_eq_zero]
  by_cases hz : (a : ZMod p) = 0
  · rw [hz, zero_pow hn.ne']
  obtain ⟨k, hk⟩ := h.2 p hp hd
  calc
    (a : ZMod p)^n = (a : ZMod p)^(n-1) * a := by rw [← pow_succ, Nat.sub_add_cancel hn]
    _ = a := by rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]

/-- nt.modular.korselt.proof for all positive moduli, with integer bases. -/
theorem korselt (hn : 0 < n) : Fixes n ↔ Conditions n := by
  refine ⟨fun h => ⟨noSquare hn h, exponent hn h⟩, ?_⟩
  intro h a
  -- Step 4. Multiply the distinct primes, allowing an empty product.
  have prod : (∏ p ∈ n.primeFactors, (p : ℤ)) ∣ a^n - a := by
    apply prod_dvd_of_coprime
    · intro p hp q hq ne
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr ne).isCoprime
    · intro p hp
      exact eachPrime hn h a p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  rwa [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h.1] at prod

private lemma triple {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r)
    (dp : p-1 ∣ p*q*r-1) (dq : q-1 ∣ p*q*r-1) (dr : r-1 ∣ p*q*r-1) :
    Conditions (p*q*r) := by
  have cp := (Nat.coprime_primes hp hq).mpr pq.ne
  have cr := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have cq := (Nat.coprime_primes hq hr).mpr qr.ne
  constructor
  · rw [Nat.squarefree_mul (cr.mul_left cq), Nat.squarefree_mul cp]
    exact ⟨⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  intro l hl hd
  rcases hl.dvd_mul.mp hd with d | d
  · rcases hl.dvd_mul.mp d with e | e
    · rwa [(Nat.prime_dvd_prime_iff_eq hl hp).mp e]
    · rwa [(Nat.prime_dvd_prime_iff_eq hl hq).mp e]
  rwa [(Nat.prime_dvd_prime_iff_eq hl hr).mp d]

/-- nt.modular.eg-chernick, first example with the three stated quotients. -/
theorem firstCase : Fixes 1729 := by
  apply (korselt (by decide)).mpr
  exact triple (p := 7) (q := 13) (r := 19) (by decide) (by decide) (by decide)
    (by decide) (by decide) ⟨288, rfl⟩ ⟨144, rfl⟩ ⟨96, rfl⟩

/-- nt.modular.eg-chernick, the pattern and its consequence for all integer bases. -/
theorem chernick (k : ℕ) (hk : 1 ≤ k) (hp : Nat.Prime (6*k+1))
    (hq : Nat.Prime (12*k+1)) (hr : Nat.Prime (18*k+1)) :
    let N := (6*k+1)*(12*k+1)*(18*k+1)
    N-1 = 36*k*(36*k^2+11*k+1) ∧ Conditions N ∧ Fixes N := by
  intro N
  have expansion : N = 36*k*(36*k^2+11*k+1)+1 := by unfold N; ring
  have eq : N-1 = 36*k*(36*k^2+11*k+1) := by omega
  have common : 36*k ∣ N-1 := ⟨_, eq⟩
  have cond : Conditions N := by
    apply triple hp hq hr (by omega) (by omega)
    · exact dvd_trans ⟨6, by omega⟩ common
    · exact dvd_trans ⟨3, by omega⟩ common
    · exact dvd_trans ⟨2, by omega⟩ common
  exact ⟨eq, cond, (korselt (by omega)).mpr cond⟩

/-- nt.modular.eg-chernick, failed k=2 and successful k=6. -/
theorem nextCase : ¬ Nat.Prime (12*2+1) ∧ 37*73*109 = 294409 ∧ Fixes 294409 := by
  exact ⟨by decide, rfl, (chernick 6 (by decide) (by decide) (by decide) (by decide)).2.2⟩

/-- x.nt.modular.three-primes.solution -/
theorem threePrimes (hn : 1 < n) (hc : ¬ n.Prime) (h : Fixes n) :
    Odd n ∧ 3 ≤ n.primeFactors.card := by
  obtain ⟨sqf, test⟩ := (korselt (by omega : 0 < n)).mp h
  have two : 2 ≤ n.primeFactors.card := by
    have nonempty := card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
    by_contra! lt
    obtain ⟨p, he⟩ := card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have prod := Nat.prod_primeFactors_of_squarefree sqf
    rw [he, prod_singleton] at prod
    exact hc (prod ▸ Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by simp [he]))
  have odd : Odd n := by
    have ex : ∃ p ∈ n.primeFactors, p ≠ 2 := by
      by_contra! bad
      have sub : n.primeFactors ⊆ {2} := fun p hp => mem_singleton.mpr (bad p hp)
      have := card_le_card sub
      simp at this
      omega
    obtain ⟨p, hmem, ne⟩ := ex
    have hp := Nat.prime_of_mem_primeFactors hmem
    have even := (hp.even_sub_one ne).trans_dvd (test p hp (Nat.dvd_of_mem_primeFactors hmem))
    obtain ⟨k, hk⟩ := even
    exact ⟨k, by omega⟩
  refine ⟨odd, ?_⟩
  by_contra! lt
  obtain ⟨p,q,pq,hp,hq,eq⟩ := (Nat.squarefree_and_primeFactors_card_eq_two_iff n).mp
    ⟨sqf, by omega⟩
  subst n
  have d := test q hq (dvd_mul_left q p)
  have split : p*q-1 = p*(q-1)+(p-1) := by
    rw [Nat.mul_sub, mul_one]
    have := hp.two_le
    have := Nat.mul_le_mul_left p hq.one_lt.le
    omega
  rw [split] at d
  have small : q-1 ∣ p-1 := by
    simpa using Nat.dvd_sub d (dvd_mul_left (q-1) p)
  have := hp.two_le
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) small


/-- x.nt.modular.three-primes.solution, equality at 561. -/
theorem sharp : 561 = 3*11*17 ∧ ¬ Nat.Prime 561 ∧ Fixes 561 ∧
    (561 : ℕ).primeFactors.card = 3 := by
  have cond : Conditions 561 := triple (p := 3) (q := 11) (r := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨rfl, by norm_num, (korselt (by decide)).mpr cond, ?_⟩
  rw [show 561 = 3*11*17 by rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 11).primeFactors,
    (by decide : Nat.Prime 17).primeFactors]
  decide

/-- nt.modular.eg-chernick, all three parts together. -/
theorem examples :
    Fixes 1729 ∧
    (∀ k : ℕ, 1 ≤ k → Nat.Prime (6*k+1) → Nat.Prime (12*k+1) → Nat.Prime (18*k+1) →
      let N := (6*k+1)*(12*k+1)*(18*k+1)
      N-1 = 36*k*(36*k^2+11*k+1) ∧ Conditions N ∧ Fixes N) ∧
    ¬ Nat.Prime (12*2+1) ∧ 37*73*109 = 294409 ∧ Fixes 294409 :=
  ⟨firstCase, chernick, nextCase⟩

end Arche.Lessons.Modular.Korselt
