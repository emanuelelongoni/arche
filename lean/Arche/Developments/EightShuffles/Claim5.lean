import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.EightShuffles.Claim5

/-!
Certificate for the claim `m5` of `dev.grp.permutations.cycle-decomposition.eight-shuffles`, stated
in the problem "As few points as possible".

A product of powers of different primes is written `∏ p ∈ P, p ^ e p` with a finite set `P` of
primes and an exponent `e p ≥ 1` for each `p` in `P`.
-/

/-- A sum of numbers that are at least 2 is at most their product. -/
theorem sum_le_prod {ι : Type*} (s : Finset ι) (q : ι → ℕ) (hs : s.Nonempty)
    (hq : ∀ i ∈ s, 2 ≤ q i) : ∑ i ∈ s, q i ≤ ∏ i ∈ s, q i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have h1 := ih fun i hi => hq i (Finset.mem_cons_of_mem hi)
    have h2 := hq a (Finset.mem_cons_self a s)
    obtain ⟨b, hb⟩ := hs
    have h3 : 2 ≤ ∑ i ∈ s, q i :=
      (hq b (Finset.mem_cons_of_mem hb)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb)
    nlinarith

/-- Powers of different primes have no common divisor. -/
theorem pairwise_coprime (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.Pairwise (P : Set ℕ) (Nat.Coprime.onFun fun p => p ^ e p) := fun p hp q hq hpq =>
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq)

/-- The powers of the primes in `P` are at least 2. -/
theorem two_le_pow {P : Finset ℕ} {e : ℕ → ℕ} (hP : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, 1 ≤ e p) :
    ∀ p ∈ P, 2 ≤ p ^ e p := fun p hp =>
  (hP p hp).two_le.trans (Nat.le_self_pow (by have := he p hp; omega) p)

/-- If every one of the prime powers divides the least common multiple of some positive numbers,
the sum of the prime powers is at most the sum of those numbers. -/
theorem sum_le_sum (e : ℕ → ℕ) (M : Multiset ℕ) (hM : ∀ a ∈ M, 0 < a) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 1 ≤ e p) → (∀ p ∈ P, p ^ e p ∣ M.lcm) →
      ∑ p ∈ P, p ^ e p ≤ M.sum := by
  induction M using Multiset.induction with
  | empty =>
    intro P hP he hd
    rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have h1 := Nat.le_of_dvd Nat.one_pos (Multiset.lcm_zero (α := ℕ) ▸ hd p hp)
      have h2 := two_le_pow hP he p hp
      omega
  | cons a M ih =>
    intro P hP he hd
    have ha : 0 < a := hM a (Multiset.mem_cons_self a M)
    rw [Multiset.sum_cons, ← Finset.sum_filter_add_sum_filter_not P (fun p => p ^ e p ∣ a)]
    refine Nat.add_le_add ?_ ?_
    · rcases (P.filter fun p => p ^ e p ∣ a).eq_empty_or_nonempty with h | h
      · rw [h]
        simp
      · have hP' : ∀ p ∈ P.filter (fun p => p ^ e p ∣ a), p.Prime := fun p hp =>
          hP p (Finset.mem_filter.1 hp).1
        refine (sum_le_prod _ _ h (two_le_pow hP' fun p hp =>
          he p (Finset.mem_filter.1 hp).1)).trans (Nat.le_of_dvd ha ?_)
        rw [← Finset.lcm_eq_prod (pairwise_coprime _ e hP')]
        exact Finset.lcm_dvd fun p hp => (Finset.mem_filter.1 hp).2
    · refine ih (fun b hb => hM b (Multiset.mem_cons_of_mem hb)) _
        (fun p hp => hP p (Finset.mem_filter.1 hp).1)
        (fun p hp => he p (Finset.mem_filter.1 hp).1) fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have h := hd p hp1
      rw [Multiset.lcm_cons] at h
      change p ^ e p ∣ Nat.lcm a M.lcm at h
      have hM0 : M.lcm ≠ 0 := fun h0 =>
        (hM 0 (Multiset.mem_cons_of_mem ((Multiset.lcm_eq_zero_iff M).1 h0))).ne rfl
      have hpr := hP p hp1
      rw [hpr.pow_dvd_iff_le_factorization hM0]
      rw [hpr.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne' hM0),
        Nat.factorization_lcm ha.ne' hM0, Finsupp.sup_apply, le_sup_iff] at h
      rw [hpr.pow_dvd_iff_le_factorization ha.ne'] at hp2
      exact h.resolve_left hp2

/-- A permutation whose order is a product of powers of different primes needs as many points as
the sum of these powers, and no more. -/
theorem exists_iff {X : Type*} [Finite X] (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (he : ∀ p ∈ P, 1 ≤ e p) :
    (∃ σ : Equiv.Perm X, orderOf σ = ∏ p ∈ P, p ^ e p) ↔ ∑ p ∈ P, p ^ e p ≤ Nat.card X := by
  classical
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨σ, hσ⟩
    refine (sum_le_sum e σ.cycleType (fun a ha => ?_) P hP he fun p hp => ?_).trans
      (Equiv.Perm.sum_cycleType_le σ)
    · exact Nat.zero_lt_of_lt (Equiv.Perm.two_le_of_mem_cycleType ha)
    · rw [Equiv.Perm.lcm_cycleType, hσ]
      exact Finset.dvd_prod_of_mem _ hp
  · intro h
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff X
      (m := P.val.map fun p => p ^ e p)).2 ⟨h, fun a ha => by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
        exact two_le_pow hP he p hp⟩
    refine ⟨σ, ?_⟩
    rw [← Equiv.Perm.lcm_cycleType, hσ, ← Finset.lcm_eq_prod (pairwise_coprime P e hP)]
    rfl

/-- The claim `m5`. -/
theorem certificate :
    -- `m` is the product of the powers `p ^ e p > 1` of the different primes `p` in `P`
    (∀ (P : Finset ℕ) (e : ℕ → ℕ), P.Nonempty → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 1 ≤ e p) →
      ∀ (X : Type*) [Finite X],
        (∃ σ : Equiv.Perm X, orderOf σ = ∏ p ∈ P, p ^ e p) ↔
          ∑ p ∈ P, p ^ e p ≤ Nat.card X) ∧
    -- every `m > 1` is such a product
    (∀ m : ℕ, 1 < m → ∃ (P : Finset ℕ) (e : ℕ → ℕ), P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧
      (∀ p ∈ P, 1 ≤ e p) ∧ m = ∏ p ∈ P, p ^ e p) ∧
    -- the least number of points for the order 12
    IsLeast {n : ℕ | ∃ σ : Equiv.Perm (Fin n), orderOf σ = 12} 7 := by
  refine ⟨fun P e _ hP he X _ => exists_iff P e hP he, fun m hm => ?_, ?_⟩
  · refine ⟨m.primeFactors, m.factorization, Nat.nonempty_primeFactors.2 hm,
      fun p => Nat.prime_of_mem_primeFactors, fun p hp => ?_, ?_⟩
    · exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (by simpa using hp))
    · exact (Nat.prod_factorization_pow_eq_self (by omega)).symm
  · have key : ∀ n : ℕ, (∃ σ : Equiv.Perm (Fin n), orderOf σ = 12) ↔ 7 ≤ n := by
      intro n
      have h := exists_iff (X := Fin n) {2, 3} (fun p => if p = 2 then 2 else 1)
        (by decide) (by decide)
      have h1 : ∏ p ∈ ({2, 3} : Finset ℕ), p ^ (if p = 2 then 2 else 1) = 12 := by decide
      have h2 : ∑ p ∈ ({2, 3} : Finset ℕ), p ^ (if p = 2 then 2 else 1) = 7 := by decide
      rwa [h1, h2, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact ⟨(key 7).2 le_rfl, fun n hn => (key n).1 hn⟩

end Arche.Developments.EightShuffles.Claim5
