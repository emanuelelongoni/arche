import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! The moduli for which the `n`-th power gives every number back. -/

namespace Arche.Lessons.Next.N5Remainders.FixesAll
open Finset

/-- The primes `p` for which `p - 1` divides `n - 1`. The bound `p ≤ n` is no restriction for
`n ≥ 2`, see `mem_factors`. -/
def factors (n : ℕ) : Finset ℕ := (range (n + 1)).filter fun p => p.Prime ∧ p - 1 ∣ n - 1

/-- The product of all primes `p` for which `p - 1` divides `n - 1`. -/
def G (n : ℕ) : ℕ := ∏ p ∈ factors n, p

lemma mem_factors {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    p ∈ factors n ↔ p.Prime ∧ p - 1 ∣ n - 1 := by
  simp only [factors, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨_, h⟩
  have := Nat.le_of_dvd (by omega) h
  omega

/-- `a ^ n ≡ a` modulo `m` for every integer `a`. -/
def Good (n m : ℕ) : Prop := ∀ a : ℤ, a ^ n ≡ a [ZMOD m]

lemma good_iff {n m : ℕ} : Good n m ↔ ∀ a : ℤ, (m : ℤ) ∣ a ^ n - a :=
  forall_congr' fun _ => ⟨fun h => h.symm.dvd, fun h => (Int.modEq_iff_dvd.mpr h).symm⟩

lemma Good.divisor {n m d : ℕ} (h : Good n m) (hd : d ∣ m) : Good n d :=
  fun a => (h a).of_dvd (Int.natCast_dvd_natCast.mpr hd)

/-- Step 1: no square of a prime divides a good number. -/
lemma no_square {n m p : ℕ} (hn : 2 ≤ n) (h : Good n m) (hp : p.Prime) : ¬ p ^ 2 ∣ m := by
  intro hd
  have h1 := good_iff.mp (h.divisor hd) p
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) ^ n := by
    push_cast; exact pow_dvd_pow _ hn
  have h3 := (dvd_sub_right h2).mp h1
  have h4 := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp h3)
  nlinarith [hp.two_le]

/-- Step 2: a primitive root shows that `p - 1` divides `n - 1`. -/
lemma prime_good {n p : ℕ} (hn : 2 ≤ n) (h : Good n p) (hp : p.Prime) : p - 1 ∣ n - 1 := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have h1 : (g : ZMod p) ^ n = g := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h ((g : ZMod p).val : ℤ))
    simpa using this
  have h2 : g ^ (n - 1) = 1 := by
    have h3 : g ^ (n - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul]
      exact Units.ext (by simpa using h1)
    exact mul_right_cancel h3
  exact ho ▸ orderOf_dvd_of_pow_eq_one h2

/-- Step 3: every good number divides `G n`. -/
lemma good_dvd {n m : ℕ} (hn : 2 ≤ n) (h : Good n m) : m ∣ G n := by
  have sq : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
    no_square hn h hp (by rwa [pow_two])
  rw [← Nat.prod_primeFactors_of_squarefree sq]
  apply prod_dvd_prod_of_subset
  intro p hp
  have hp1 := Nat.prime_of_mem_primeFactors hp
  exact (mem_factors hn p).mpr
    ⟨hp1, prime_good hn (h.divisor (Nat.dvd_of_mem_primeFactors hp)) hp1⟩

/-- Step 4: `G n` is good. -/
lemma G_good {n : ℕ} (hn : 2 ≤ n) : Good n (G n) := by
  rw [good_iff]
  intro a
  rw [G, Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes ((mem_factors hn p).mp hp).1
      ((mem_factors hn q).mp hq).1).mpr hpq)
  · intro p hp
    obtain ⟨hp, k, hk⟩ := (mem_factors hn p).mp hp
    have := Fact.mk hp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    by_cases ha : (a : ZMod p) = 0
    · rw [ha, zero_pow (by omega), sub_zero]
    · have h1 : (a : ZMod p) ^ (n - 1) = 1 := by
        rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow]
      rw [show n = (n - 1) + 1 by omega, pow_succ, h1, one_mul, sub_self]

/-- The statement for one `n`: the primes, (a) and (b). -/
theorem general {n : ℕ} (hn : 2 ≤ n) :
    ((∀ p, p ∈ factors n ↔ p.Prime ∧ p - 1 ∣ n - 1) ∧
      ∀ p : ℕ, p.Prime → p - 1 ∣ n - 1 → p ≤ n) ∧
    (∀ m : ℕ, 1 ≤ m → ((∀ a : ℤ, a ^ n ≡ a [ZMOD m]) ↔ m ∣ G n)) ∧
    (IsGreatest {d : ℕ | ∀ a : ℤ, (d : ℤ) ∣ a ^ n - a} (G n) ∧
      Ideal.span (Set.range fun a : ℤ => a ^ n - a) = Ideal.span {(G n : ℤ)}) := by
  refine ⟨⟨mem_factors hn, fun p hp hd => ?_⟩,
    fun m _ => ⟨good_dvd hn, (G_good hn).divisor⟩, ?_⟩
  · have := (mem_factors hn p).mpr ⟨hp, hd⟩
    simp only [factors, mem_filter, mem_range] at this
    omega
  -- Step 5: the greatest common divisor `g`, as the positive generator of the ideal of the values
  let I := Ideal.span (Set.range fun a : ℤ => a ^ n - a)
  let g := (Submodule.IsPrincipal.generator I).natAbs
  have hI : I = Ideal.span {(g : ℤ)} := by
    rw [Int.span_natAbs]; exact (Ideal.span_singleton_generator I).symm
  have common (d : ℕ) : (∀ a : ℤ, (d : ℤ) ∣ a ^ n - a) ↔ d ∣ g := by
    rw [← Int.natCast_dvd_natCast, ← Ideal.span_singleton_le_span_singleton, ← hI,
      Ideal.span_le]
    simp [Set.range_subset_iff, Ideal.mem_span_singleton]
  have hpos : 0 < g := by
    have h2 : (2 : ℤ) ^ n - 2 > 0 := by
      have : (2 : ℤ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      linarith
    apply Nat.pos_of_ne_zero
    intro h0
    have := (common g).mpr dvd_rfl 2
    rw [h0, Nat.cast_zero, zero_dvd_iff] at this
    omega
  have h1 : g ∣ G n := good_dvd hn (good_iff.mpr ((common g).mpr dvd_rfl))
  have h2 : G n ∣ g := (common _).mp (good_iff.mp (G_good hn))
  have he : g = G n := Nat.dvd_antisymm h1 h2
  refine ⟨⟨good_iff.mp (G_good hn), fun d hd => ?_⟩, he ▸ hI⟩
  exact he ▸ Nat.le_of_dvd hpos ((common d).mp hd)

/-- The table of `nt.remainders.power-fixes-all`, and the remark on `n = 13`. -/
theorem table :
    (G 2 = 2 ∧ G 3 = 6 ∧ G 4 = 2 ∧ G 5 = 30 ∧ G 6 = 2 ∧ G 7 = 42 ∧ G 13 = 2730 ∧ G 14 = 2) ∧
    Nat.divisors 12 = {1, 2, 3, 4, 6, 12} ∧
    (Nat.divisors 12).image (· + 1) = {2, 3, 4, 5, 7, 13} ∧
    ({2, 3, 4, 5, 7, 13} : Finset ℕ).filter (fun p => ¬ p.Prime) = {4} ∧
    G 13 = 2 * 3 * 5 * 7 * 13 := by
  decide +kernel

/-- Certifies `nt.remainders.power-fixes-all.proof`, with the table of the statement. -/
theorem fixesAll :
    (∀ n : ℕ, 2 ≤ n →
      ((∀ p, p ∈ factors n ↔ p.Prime ∧ p - 1 ∣ n - 1) ∧
        ∀ p : ℕ, p.Prime → p - 1 ∣ n - 1 → p ≤ n) ∧
      (∀ m : ℕ, 1 ≤ m → ((∀ a : ℤ, a ^ n ≡ a [ZMOD m]) ↔ m ∣ G n)) ∧
      (IsGreatest {d : ℕ | ∀ a : ℤ, (d : ℤ) ∣ a ^ n - a} (G n) ∧
        Ideal.span (Set.range fun a : ℤ => a ^ n - a) = Ideal.span {(G n : ℤ)})) ∧
    ((G 2 = 2 ∧ G 3 = 6 ∧ G 4 = 2 ∧ G 5 = 30 ∧ G 6 = 2 ∧ G 7 = 42 ∧ G 13 = 2730 ∧ G 14 = 2) ∧
      Nat.divisors 12 = {1, 2, 3, 4, 6, 12} ∧
      (Nat.divisors 12).image (· + 1) = {2, 3, 4, 5, 7, 13} ∧
      ({2, 3, 4, 5, 7, 13} : Finset ℕ).filter (fun p => ¬ p.Prime) = {4} ∧
      G 13 = 2 * 3 * 5 * 7 * 13) :=
  ⟨fun _ hn => general hn, table⟩

end Arche.Lessons.Next.N5Remainders.FixesAll
