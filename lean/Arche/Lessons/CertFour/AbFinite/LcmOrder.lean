import Arche.Lessons.CertFour.AbFinite.Shared

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.LcmOrder

universe u

/-- `m'`: the product of the full powers of `p` in `m` over the primes `p` given to `m`, those that
occur in `m` to at least as high a power as in `n`. -/
def leftPart (m n : ℕ) : ℕ :=
  ∏ p ∈ (m * n).primeFactors with n.factorization p ≤ m.factorization p, p ^ m.factorization p

/-- `n'`: the product of the full powers of `p` in `n` over the other primes. -/
def rightPart (m n : ℕ) : ℕ :=
  ∏ p ∈ (m * n).primeFactors with ¬ n.factorization p ≤ m.factorization p, p ^ n.factorization p

/-- A partial product of the prime powers in `m` divides `m`. -/
theorem partial_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (P : ℕ → Prop) [DecidablePred P] :
    ∏ p ∈ (m * n).primeFactors with P p, p ^ m.factorization p ∣ m := by
  have full : ∏ p ∈ (m * n).primeFactors, p ^ m.factorization p = m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod]
    refine (Finset.prod_subset ?_ ?_).symm
    · rw [Nat.support_factorization]
      exact Nat.primeFactors_mono (Dvd.intro _ rfl) (mul_ne_zero hm hn)
    · intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  conv_rhs => rw [← full]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem left_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : leftPart m n ∣ m := partial_dvd hm hn _

theorem right_dvd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : rightPart m n ∣ n := by
  have := partial_dvd hn hm (fun p => ¬ n.factorization p ≤ m.factorization p)
  rwa [mul_comm n m] at this

theorem coprime_parts (m n : ℕ) : Nat.Coprime (leftPart m n) (rightPart m n) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  rw [Finset.mem_filter] at hp hq
  have ne : p ≠ q := fun e => hq.2 (e ▸ hp.2)
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp.1)
    (Nat.prime_of_mem_primeFactors hq.1)).mpr ne)

/-- The least common multiple takes the larger of the two powers of each prime. -/
theorem parts_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    leftPart m n * rightPart m n = Nat.lcm m n := by
  have hl : Nat.lcm m n ≠ 0 := Nat.lcm_ne_zero hm hn
  have max_form : Nat.lcm m n =
      ∏ p ∈ (m * n).primeFactors, p ^ max (m.factorization p) (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hl]
    rw [Finsupp.prod, Nat.support_factorization]
    have fac (p : ℕ) : (Nat.lcm m n).factorization p =
        max (m.factorization p) (n.factorization p) := by
      rw [Nat.factorization_lcm hm hn]; rfl
    simp only [fac]
    refine Finset.prod_subset (Nat.primeFactors_mono (Nat.lcm_dvd_mul m n) (mul_ne_zero hm hn)) ?_
    intro p _ hp
    rw [← fac, Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]
  rw [max_form, ← Finset.prod_filter_mul_prod_filter_not (m * n).primeFactors
    (fun p => n.factorization p ≤ m.factorization p)]
  unfold leftPart rightPart
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [max_eq_left (Finset.mem_filter.mp hp).2]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [max_eq_right (not_le.mp (Finset.mem_filter.mp hp).2).le]

/-- grp.abelian.element-of-lcm-order.proof-split-the-primes. -/
theorem element_of_lcm_order {G : Type u} [Group G] (a b : G) (comm : Commute a b)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) :
    let m := orderOf a
    let n := orderOf b
    leftPart m n ∣ m ∧ rightPart m n ∣ n ∧ Nat.gcd (leftPart m n) (rightPart m n) = 1 ∧
      leftPart m n * rightPart m n = Nat.lcm m n ∧
      orderOf (a ^ (m / leftPart m n) * b ^ (n / rightPart m n)) = Nat.lcm m n := by
  intro m n
  have hm : m ≠ 0 := ha.orderOf_pos.ne'
  have hn : n ≠ 0 := hb.orderOf_pos.ne'
  have dl := left_dvd hm hn
  have dr := right_dvd hm hn
  have cop := coprime_parts m n
  have prod := parts_mul hm hn
  have oa : orderOf (a ^ (m / leftPart m n)) = leftPart m n := orderOf_pow_orderOf_div hm dl
  have ob : orderOf (b ^ (n / rightPart m n)) = rightPart m n := orderOf_pow_orderOf_div hn dr
  refine ⟨dl, dr, cop, prod, ?_⟩
  rw [(comm.pow_pow _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, ob]; exact cop),
    oa, ob, prod]

/-- The numerical example: `m = 12`, `n = 18`, `m' = 4`, `n' = 9`. -/
theorem example_twelve_eighteen {G : Type u} [Group G] (a b : G) (comm : Commute a b)
    (ha : orderOf a = 12) (hb : orderOf b = 18) :
    leftPart 12 18 = 4 ∧ rightPart 12 18 = 9 ∧ orderOf (a ^ 3 * b ^ 2) = 36 := by
  have f12 : (12 : ℕ).factorization = Finsupp.single 2 2 + Finsupp.single 3 1 := by
    rw [show 12 = 2 ^ 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization Nat.prime_three]
  have f18 : (18 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 3 2 := by
    rw [show 18 = 2 * 3 ^ 2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_three, Nat.Prime.factorization Nat.prime_two]
  have pf : (12 * 18 : ℕ).primeFactors = {2, 3} := by
    rw [show 12 * 18 = 2 ^ 3 * 3 ^ 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    rfl
  have l : leftPart 12 18 = 4 := by
    simp [leftPart, pf, f12, f18, Finset.filter_insert, Finset.filter_singleton]
  have r : rightPart 12 18 = 9 := by
    simp [rightPart, pf, f12, f18, Finset.filter_insert, Finset.filter_singleton]
  have main := (element_of_lcm_order a b comm
    (orderOf_pos_iff.mp (by omega)) (orderOf_pos_iff.mp (by omega))).2.2.2.2
  rw [ha, hb, l, r] at main
  exact ⟨l, r, main.trans (by norm_num)⟩

end Arche.Lessons.CertFour.AbFinite.LcmOrder
