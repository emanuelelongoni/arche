import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Arche.Lessons.GroupProofs.Foundations.CyclicSubgroupCounts
import Arche.Lessons.GroupProofs.Foundations.TotientRules

/-!
# The totient identity

The sum of `φ(d)` over the divisors `d` of `n` is `n`, proved three times: by sorting a cyclic group
by order, by fractions in lowest terms, and by multiplicativity.
-/

namespace Arche.Lessons.GroupProofs.Foundations.TotientIdentity

open Finset TotientRules

/-- The identity for every `n ≥ 1`, with the terms of the example `n = 12` in order. -/
def Identity : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, phi d = n) ∧
    Nat.divisors 12 = {1, 2, 3, 4, 6, 12} ∧
    [1, 2, 3, 4, 6, 12].map phi = [1, 1, 2, 2, 2, 4] ∧ [1, 1, 2, 2, 2, 4].sum = 12

theorem identity_of (h : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, phi d = n) : Identity :=
  ⟨h, by decide, by decide, by decide⟩

/-- Atom `grp.foundations.totient-sum.proof-sort-elements-by-order`.
The `n` elements of `ℤ/n`, written multiplicatively, are sorted by order; the class of order `d` has
`φ(d)` elements by the theorem on the elements of each order in a cyclic group. -/
theorem identity_by_order : Identity := by
  refine identity_of fun n hn => ?_
  have : NeZero n := ⟨by omega⟩
  let g : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
  have hg : Subgroup.zpowers g = ⊤ := by
    refine (Subgroup.eq_top_iff' _).mpr fun x => ⟨(ZMod.val x.toAdd : ℤ), ?_⟩
    change g ^ (ZMod.val x.toAdd : ℤ) = x
    rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rfl
  have card : Nat.card (Multiplicative (ZMod n)) = n := Nat.card_zmod n
  obtain ⟨dvd, count⟩ := CyclicSubgroupCounts.elements_by_solving_exponent hn hg card
  have sorted := card_eq_sum_card_fiberwise (s := (univ : Finset (Multiplicative (ZMod n))))
    (t := n.divisors) (f := orderOf) fun x _ => Nat.mem_divisors.mpr ⟨dvd x, by omega⟩
  rw [card_univ, ← Nat.card_eq_fintype_card, card] at sorted
  refine Eq.trans (sum_congr rfl fun d hd => ?_) sorted.symm
  have hd := Nat.dvd_of_mem_divisors hd
  rw [phi_eq_totient, ← (count d (Nat.pos_of_dvd_of_pos hd hn) hd).2.2, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Atom `grp.foundations.totient-sum.proof-fractions-in-lowest-terms`.
The fraction `k / n` has the lowest terms `a / d` with `d = n / gcd (k, n)` and `a = k / gcd (k, n)`, and
`k ↦ (d, a)` is a bijection from `1, …, n` to the pairs counted by the sum. -/
theorem identity_by_fractions : Identity := by
  refine identity_of fun n hn => ?_
  let P : Finset (Σ _ : ℕ, ℕ) := n.divisors.sigma fun d => {a ∈ Icc 1 d | Nat.gcd a d = 1}
  have cardP : #P = ∑ d ∈ n.divisors, phi d := card_sigma _ _
  let f : ℕ → Σ _ : ℕ, ℕ := fun k => ⟨n / Nat.gcd k n, k / Nat.gcd k n⟩
  have gpos : ∀ k, 0 < Nat.gcd k n := fun k => Nat.gcd_pos_of_pos_right k hn
  rw [← cardP]
  refine Eq.trans (Eq.symm (card_nbij f (fun k hk => ?_) (fun k hk l hl e => ?_) ?_))
    (show #(Icc 1 n) = n by simp)
  · obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), by omega⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd h1 (Nat.gcd_dvd_left k n)) (gpos k)
    · exact Nat.div_le_div_right h2
    · exact Nat.coprime_div_gcd_div_gcd (gpos k)
  · -- `k / n = a / d = l / n`
    have value : ∀ k, ((f k).2 : ℚ) / (f k).1 = k / n := by
      intro k
      have g0 : ((Nat.gcd k n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (gpos k).ne'
      change ((k / Nat.gcd k n : ℕ) : ℚ) / ((n / Nat.gcd k n : ℕ) : ℚ) = k / n
      rw [Nat.cast_div (Nat.gcd_dvd_left k n) g0, Nat.cast_div (Nat.gcd_dvd_right k n) g0,
        div_div_div_cancel_right₀ g0]
    have h := (value k).symm.trans ((congrArg (fun q : Σ _ : ℕ, ℕ => (q.2 : ℚ) / q.1) e).trans
      (value l))
    have n0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact_mod_cast (div_left_inj₀ n0).mp h
  · rintro ⟨d, a⟩ h
    obtain ⟨hd, ha⟩ := mem_sigma.mp h
    obtain ⟨ha, cop⟩ := mem_filter.mp ha
    obtain ⟨a1, a2⟩ := mem_Icc.mp ha
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mem_divisors hd
    change 1 ≤ a at a1
    change a ≤ d at a2
    change Nat.gcd a d = 1 at cop
    have cpos : 0 < c := Nat.pos_of_mul_pos_left hn
    have gcd : Nat.gcd (a * c) (d * c) = c := by rw [Nat.gcd_mul_right, cop, one_mul]
    refine ⟨a * c, mem_coe.mpr (mem_Icc.mpr
      ⟨Nat.mul_pos a1 cpos, Nat.mul_le_mul_right c a2⟩), ?_⟩
    change (⟨d * c / Nat.gcd (a * c) (d * c), a * c / Nat.gcd (a * c) (d * c)⟩ : Σ _ : ℕ, ℕ) = ⟨d, a⟩
    rw [gcd, Nat.mul_div_cancel _ cpos, Nat.mul_div_cancel _ cpos]

/-! ### Multiplicativity -/

section Multiplicative

variable {n r : ℕ} {p k : Fin r → ℕ}

/-- The exponent of `p_i` in `p_1 ^ j_1 ⋯ p_r ^ j_r` is `j_i`. -/
theorem factorization_prod (inj : Function.Injective p) (hp : ∀ i, (p i).Prime) (j : Fin r → ℕ)
    (i : Fin r) : (∏ i, p i ^ j i).factorization (p i) = j i := by
  rw [Nat.factorization_prod fun i _ => pow_ne_zero _ (hp i).ne_zero, _root_.sum_apply,
    sum_eq_single i]
  · rw [(hp i).factorization_pow, Finsupp.single_eq_same]
  · intro l _ hl
    rw [(hp l).factorization_pow, Finsupp.single_eq_of_ne fun e => hl (inj e).symm]
  · exact fun h => absurd (mem_univ i) h

/-- By unique factorisation, a divisor of `n` is the product of the `p_i ^ j_i`, with its own
exponents `j_i`, and these are at most `k_i`. -/
theorem eq_prod_of_dvd (h : IsFactorisation n p k) {d : ℕ} (hd : d ∣ n) :
    (∀ i, d.factorization (p i) ≤ k i) ∧ d = ∏ i, p i ^ d.factorization (p i) := by
  have primes := primeFactors_eq h
  obtain ⟨inj, hp, hk, hn⟩ := h
  have n0 : n ≠ 0 := by
    rw [hn]; exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero
  have d0 : d ≠ 0 := fun e => n0 (Nat.eq_zero_of_zero_dvd (e ▸ hd))
  constructor
  · intro i
    calc d.factorization (p i) ≤ n.factorization (p i) :=
          (Nat.factorization_le_iff_dvd d0 n0).mpr hd (p i)
      _ = k i := by rw [hn, factorization_prod inj hp]
  · conv_lhs => rw [← Nat.prod_factorization_pow_eq_self d0]
    rw [Finsupp.prod_of_support_subset (s := univ.image p) _ _ _ fun q _ => pow_zero q,
      prod_image fun i _ j _ e => inj e]
    rw [Nat.support_factorization, ← primes]
    exact Nat.primeFactors_mono hd n0

/-- Part 1 of the rules, applied to one pairwise coprime factor after another. -/
theorem phi_prod (mul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 → phi (m * n) = phi m * phi n)
    (inj : Function.Injective p) (hp : ∀ i, (p i).Prime) (j : Fin r → ℕ) (s : Finset (Fin r)) :
    phi (∏ i ∈ s, p i ^ j i) = ∏ i ∈ s, phi (p i ^ j i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; decide
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul _ _ (pow_pos (hp a).pos _)
      (prod_pos fun i _ => pow_pos (hp i).pos _), ih]
    refine Nat.Coprime.prod_right fun i hi => Nat.Coprime.pow _ _ ?_
    exact (Nat.coprime_primes (hp a) (hp i)).mpr fun e => ha (inj e ▸ hi)

/-- The telescoping sum for one prime. -/
theorem sum_prime_pow (pow : ∀ p k : ℕ, p.Prime → 1 ≤ k → phi (p ^ k) = p ^ k - p ^ (k - 1))
    {q : ℕ} (hq : q.Prime) (m : ℕ) : ∑ j ∈ range (m + 1), phi (q ^ j) = q ^ m := by
  induction m with
  | zero => simp [show phi 1 = 1 by decide]
  | succ m ih =>
    rw [sum_range_succ, ih, pow q (m + 1) hq (by omega), Nat.add_sub_cancel]
    exact Nat.add_sub_cancel' (Nat.pow_le_pow_right hq.pos (by omega))

end Multiplicative

/-- Atom `grp.foundations.totient-sum.proof-multiplicative-functions`.
The divisors of `n` are named by the choices of exponents, `φ` is multiplied out over the prime powers,
the sum of products becomes a product of sums, and each factor telescopes to `p_i ^ k_i`. -/
theorem identity_by_multiplicativity : Identity := by
  refine identity_of fun n hn => ?_
  obtain ⟨mul, pow, -⟩ := rules_by_residue_pairs.{0}
  obtain ⟨r, p, k, h⟩ := exists_factorisation hn
  have ⟨inj, hp, hk, hprod⟩ := h
  let J : Finset (Fin r → ℕ) := Fintype.piFinset fun i => range (k i + 1)
  have divisors : ∑ d ∈ n.divisors, phi d = ∑ j ∈ J, phi (∏ i, p i ^ j i) := by
    symm
    refine sum_nbij (fun j => ∏ i, p i ^ j i) (fun j hj => ?_) (fun j _ l _ e => ?_)
      (fun d hd => ?_) fun _ _ => rfl
    · refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rw [hprod]
      refine prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ ?_
      have := mem_range.mp (Fintype.mem_piFinset.mp hj i)
      omega
    · funext i
      rw [← factorization_prod inj hp j i, ← factorization_prod inj hp l i]
      exact congrArg (fun d => d.factorization (p i)) e
    · obtain ⟨le, e⟩ := eq_prod_of_dvd h (Nat.dvd_of_mem_divisors hd)
      exact ⟨fun i => d.factorization (p i),
        mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (le i))), e.symm⟩
  calc ∑ d ∈ n.divisors, phi d = ∑ j ∈ J, ∏ i, phi (p i ^ j i) := by
        rw [divisors]
        exact sum_congr rfl fun j _ => phi_prod mul inj hp j univ
    _ = ∏ i, ∑ j ∈ range (k i + 1), phi (p i ^ j) :=
        (prod_univ_sum (fun i => range (k i + 1)) fun i j => phi (p i ^ j)).symm
    _ = ∏ i, p i ^ k i :=
        prod_congr rfl fun i _ => sum_prime_pow (fun p k hp hk => (pow p k hp hk).1) (hp i) (k i)
    _ = n := hprod.symm

end Arche.Lessons.GroupProofs.Foundations.TotientIdentity
