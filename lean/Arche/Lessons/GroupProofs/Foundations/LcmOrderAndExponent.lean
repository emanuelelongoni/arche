import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Elements of order `lcm (m, n)` and the exponent of a group

Certificates for the two proofs about the order `lcm (m, n)` among the products `a ^ i * b ^ j` of powers
of two commuting elements, and for the theorem on the exponent and the orders of the elements.
-/

namespace Arche.Lessons.GroupProofs.Foundations.LcmOrderAndExponent

variable {G : Type*} [Group G]

section PrimeParts

/-- The part of `m` made of the primes that `m` contains at least as often as `n` does. -/
def leftPart (m n : ℕ) : ℕ :=
  ∏ p ∈ (m * n).primeFactors with n.factorization p ≤ m.factorization p, p ^ m.factorization p

/-- The part of `n` made of the primes that `n` contains more often than `m` does. -/
def rightPart (m n : ℕ) : ℕ :=
  ∏ p ∈ (m * n).primeFactors with m.factorization p < n.factorization p, p ^ n.factorization p

/-- The exponent of a prime in a product of prime powers over a set of primes. -/
theorem factorization_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (f : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ T, p ^ f p).factorization q = if q ∈ T then f q else 0 := by
  rw [Nat.factorization_prod fun p hp => pow_ne_zero _ (hT p hp).ne_zero, sum_apply]
  rw [Finset.sum_congr rfl fun p hp => by
    rw [(hT p hp).factorization_pow, Finsupp.single_apply]]
  simp

variable {m n : ℕ}

theorem leftPart_factorization (hm : 0 < m) (hn : 0 < n) (q : ℕ) :
    (leftPart m n).factorization q =
      if n.factorization q ≤ m.factorization q then m.factorization q else 0 := by
  rw [leftPart, factorization_prod_primes _
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  by_cases hq : q ∈ (m * n).primeFactors
  · simp [Finset.mem_filter, hq]
  · have h0 : (m * n).factorization q = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [Nat.factorization_mul hm.ne' hn.ne', add_apply] at h0
    simp [Finset.mem_filter, hq, show m.factorization q = 0 by omega]

theorem rightPart_factorization (hm : 0 < m) (hn : 0 < n) (q : ℕ) :
    (rightPart m n).factorization q =
      if m.factorization q < n.factorization q then n.factorization q else 0 := by
  rw [rightPart, factorization_prod_primes _
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
  by_cases hq : q ∈ (m * n).primeFactors
  · simp [Finset.mem_filter, hq]
  · have h0 : (m * n).factorization q = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [Nat.factorization_mul hm.ne' hn.ne', add_apply] at h0
    simp [Finset.mem_filter, hq, show n.factorization q = 0 by omega]

theorem leftPart_ne_zero (m n : ℕ) : leftPart m n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem rightPart_ne_zero (m n : ℕ) : rightPart m n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

/-- The first property: each prime occurs in `m'` with its exponent in `m`, or not at all. -/
theorem leftPart_dvd (hm : 0 < m) (hn : 0 < n) : leftPart m n ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (leftPart_ne_zero m n) hm.ne']
  intro q
  rw [leftPart_factorization hm hn]
  split_ifs <;> omega

theorem rightPart_dvd (hm : 0 < m) (hn : 0 < n) : rightPart m n ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (rightPart_ne_zero m n) hn.ne']
  intro q
  rw [rightPart_factorization hm hn]
  split_ifs <;> omega

/-- The second property: no prime satisfies both conditions. -/
theorem parts_coprime (m n : ℕ) : (leftPart m n).Coprime (rightPart m n) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  rw [Finset.mem_filter] at hp hq
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp.1)
    (Nat.prime_of_mem_primeFactors hq.1) ?_
  rintro rfl
  exact absurd hp.2 (not_le.mpr hq.2)

/-- The third property: each prime occurs in `m' n'` with the larger of its two exponents. -/
theorem parts_mul (hm : 0 < m) (hn : 0 < n) : leftPart m n * rightPart m n = m.lcm n := by
  refine Nat.eq_of_factorization_eq (mul_ne_zero (leftPart_ne_zero m n) (rightPart_ne_zero m n))
    (Nat.lcm_ne_zero hm.ne' hn.ne') fun q => ?_
  rw [Nat.factorization_mul (leftPart_ne_zero m n) (rightPart_ne_zero m n), add_apply,
    leftPart_factorization hm hn, rightPart_factorization hm hn,
    Nat.factorization_lcm hm.ne' hn.ne', Finsupp.sup_apply]
  split_ifs <;> omega

end PrimeParts

/-- Part 1 of the theorem on the order of a power, for an exponent dividing the order. -/
theorem order_pow_of_dvd {g : G} (hg : 0 < orderOf g) {k : ℕ} (hk : k ∣ orderOf g) :
    orderOf (g ^ k) = orderOf g / k := by
  rw [orderOf_pow_of_dvd (Nat.pos_of_dvd_of_pos hk hg).ne' hk]

/-- `grp.foundations.element-of-lcm-order.proof-split-the-lcm-into-coprime-parts`.
The four properties of `m'` and `n'` are proved by comparing exponents of primes, then the theorem on
commuting elements of coprime orders is applied to `a ^ (m / m')` and `b ^ (n / n')`. -/
theorem lcm_order_by_coprime_parts {a b : G} (ab : a * b = b * a) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (ha : orderOf a = m) (hb : orderOf b = n) :
    (∃ i j : ℤ, orderOf (a ^ i * b ^ j) = m.lcm n) ∧
    leftPart m n ∣ m ∧ rightPart m n ∣ n ∧ (leftPart m n).gcd (rightPart m n) = 1 ∧
    leftPart m n * rightPart m n = m.lcm n ∧
    orderOf (a ^ (m / leftPart m n) * b ^ (n / rightPart m n)) = m.lcm n := by
  have dm := leftPart_dvd hm hn
  have dn := rightPart_dvd hm hn
  have cop := parts_coprime m n
  have oa : orderOf (a ^ (m / leftPart m n)) = leftPart m n := by
    rw [order_pow_of_dvd (by omega) (by rw [ha]; exact Nat.div_dvd_of_dvd dm), ha, Nat.div_div_self dm hm.ne']
  have ob : orderOf (b ^ (n / rightPart m n)) = rightPart m n := by
    rw [order_pow_of_dvd (by omega) (by rw [hb]; exact Nat.div_dvd_of_dvd dn), hb, Nat.div_div_self dn hn.ne']
  have comm : Commute (a ^ (m / leftPart m n)) (b ^ (n / rightPart m n)) :=
    Commute.pow_pow ab _ _
  have main : orderOf (a ^ (m / leftPart m n) * b ^ (n / rightPart m n)) = m.lcm n := by
    rw [comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [oa, ob]), oa, ob, parts_mul hm hn]
  exact ⟨⟨(m / leftPart m n : ℕ), (n / rightPart m n : ℕ), by
    rw [zpow_natCast, zpow_natCast, main]⟩, dm, dn, cop, parts_mul hm hn, main⟩

/-- `grp.foundations.element-of-lcm-order.proof-element-of-largest-order`.
Among the finitely many `a ^ i * b ^ j` take one of largest order `M`. If some order did not divide `M`,
a prime `p` would show it, and a product of two powers would have the larger order `p ^ t * M₀`. -/
theorem lcm_order_by_largest_order {a b : G} (ab : a * b = b * a) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (ha : orderOf a = m) (hb : orderOf b = n) :
    ∃ i j : ℤ, orderOf (a ^ i * b ^ j) = m.lcm n := by
  have cab : Commute a b := ab
  let H : Set G := Set.range fun z : ℤ × ℤ => a ^ z.1 * b ^ z.2
  have mulMem {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    obtain ⟨⟨k, l⟩, rfl⟩ := hy
    refine ⟨(i + k, j + l), ?_⟩
    change a ^ (i + k) * b ^ (j + l) = a ^ i * b ^ j * (a ^ k * b ^ l)
    rw [zpow_add, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (a ^ k),
      (cab.zpow_zpow k j).eq, mul_assoc]
  have comm {x y : G} (hx : x ∈ H) (hy : y ∈ H) : Commute x y := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    obtain ⟨⟨k, l⟩, rfl⟩ := hy
    exact (((Commute.refl a).zpow_zpow i k).mul_right (cab.zpow_zpow i l)).mul_left
      ((cab.symm.zpow_zpow j k).mul_right ((Commute.refl b).zpow_zpow j l))
  have powMem {x : G} (hx : x ∈ H) (k : ℕ) : x ^ k ∈ H := by
    induction k with
    | zero => exact ⟨(0, 0), by simp⟩
    | succ k ih => rw [pow_succ]; exact mulMem ih hx
  -- the exponents only matter modulo `m` and `n`, so `H` is finite
  have finH : H.Finite := by
    have := NeZero.of_pos hm
    have := NeZero.of_pos hn
    refine (Set.finite_range fun z : Fin m × Fin n => a ^ (z.1 : ℕ) * b ^ (z.2 : ℕ)).subset ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have reduce {g : G} {r : ℕ} (hr : 0 < r) (hg : orderOf g = r) (i : ℤ) :
        ∃ s : Fin r, g ^ (s : ℕ) = g ^ i := by
      have h0 : 0 ≤ i % (r : ℤ) := Int.emod_nonneg _ (by omega)
      have h1 : i % (r : ℤ) < r := Int.emod_lt_of_pos _ (by omega)
      refine ⟨⟨(i % (r : ℤ)).toNat, by omega⟩, ?_⟩
      change g ^ (i % (r : ℤ)).toNat = g ^ i
      rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← hg, zpow_mod_orderOf]
    obtain ⟨s, hs⟩ := reduce hm ha i
    obtain ⟨t, ht⟩ := reduce hn hb j
    exact ⟨(s, t), by simp only [hs, ht]⟩
  have orderDvd {x : G} (hx : x ∈ H) : orderOf x ∣ m.lcm n := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    apply orderOf_dvd_of_pow_eq_one
    change (a ^ i * b ^ j) ^ m.lcm n = 1
    have ea : a ^ m.lcm n = 1 := orderOf_dvd_iff_pow_eq_one.mp (ha ▸ Nat.dvd_lcm_left m n)
    have eb : b ^ m.lcm n = 1 := orderOf_dvd_iff_pow_eq_one.mp (hb ▸ Nat.dvd_lcm_right m n)
    rw [(cab.zpow_zpow i j).mul_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm a, zpow_comm b,
      zpow_natCast, zpow_natCast, ea, eb, one_zpow, one_zpow, one_mul]
  have posL : 0 < m.lcm n := Nat.lcm_pos hm hn
  have am : a ∈ H := ⟨(1, 0), by simp⟩
  have bm : b ∈ H := ⟨(0, 1), by simp⟩
  obtain ⟨h, hh, largest⟩ := Set.exists_max_image H orderOf finH ⟨a, am⟩
  have mp : 0 < orderOf h := Nat.pos_of_dvd_of_pos (orderDvd hh) posL
  have claim {x : G} (hx : x ∈ H) : orderOf x ∣ orderOf h := by
    have kp : 0 < orderOf x := Nat.pos_of_dvd_of_pos (orderDvd hx) posL
    by_contra hd
    obtain ⟨p, hp⟩ : ∃ p, (orderOf h).factorization p < (orderOf x).factorization p := by
      by_contra! hn
      exact hd ((Nat.factorization_le_iff_dvd kp.ne' mp.ne').mp hn)
    have prime : p.Prime := by
      by_contra np
      rw [Nat.factorization_eq_zero_of_not_prime (orderOf x) np] at hp
      omega
    set s := (orderOf h).factorization p
    set t := (orderOf x).factorization p
    have sd : p ^ s ∣ orderOf h := Nat.ordProj_dvd _ _
    have td : p ^ t ∣ orderOf x := Nat.ordProj_dvd _ _
    have o1 : orderOf (h ^ p ^ s) = orderOf h / p ^ s := order_pow_of_dvd mp sd
    have o2 : orderOf (x ^ (orderOf x / p ^ t)) = p ^ t := by
      rw [order_pow_of_dvd kp (Nat.div_dvd_of_dvd td), Nat.div_div_self td kp.ne']
    have cop : (orderOf h / p ^ s).Coprime (p ^ t) :=
      (Nat.coprime_ordCompl prime mp.ne').symm.pow_right t
    have o3 : orderOf (h ^ p ^ s * x ^ (orderOf x / p ^ t)) = orderOf h / p ^ s * p ^ t := by
      rw [(comm (powMem hh _) (powMem hx _)).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rwa [o1, o2]), o1, o2]
    have bound := largest _ (mulMem (powMem hh (p ^ s)) (powMem hx (orderOf x / p ^ t)))
    rw [o3] at bound
    have M₀pos : 0 < orderOf h / p ^ s := Nat.div_pos (Nat.le_of_dvd mp sd) (pow_pos prime.pos _)
    have bigger : orderOf h / p ^ s * p ^ s < orderOf h / p ^ s * p ^ t :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right prime.one_lt hp) M₀pos
    rw [Nat.div_mul_cancel sd] at bigger
    omega
  have eq : orderOf h = m.lcm n :=
    Nat.dvd_antisymm (orderDvd hh) (Nat.lcm_dvd (ha ▸ claim am) (hb ▸ claim bm))
  obtain ⟨⟨i, j⟩, hij⟩ := hh
  exact ⟨i, j, by rw [← eq, ← hij]⟩

section Exponent

/-- Part 1: divide `k` by the exponent; the remainder kills every element, so it is `0`. -/
theorem exponent_divides (G : Type*) [Group G] (fin : Monoid.ExponentExists G) (k : ℤ) :
    (∀ x : G, x ^ k = 1) ↔ (Monoid.exponent G : ℤ) ∣ k := by
  have hn : 0 < Monoid.exponent G := Monoid.exponent_pos.mpr fin
  have period (x : G) : x ^ (Monoid.exponent G : ℤ) = 1 := by
    rw [zpow_natCast, Monoid.pow_exponent_eq_one]
  constructor
  · intro hx
    have h0 : 0 ≤ k % (Monoid.exponent G : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : k % (Monoid.exponent G : ℤ) < Monoid.exponent G := Int.emod_lt_of_pos _ (by omega)
    have kill (x : G) : x ^ (k % (Monoid.exponent G : ℤ)) = 1 := by
      rw [Int.emod_def, zpow_sub, zpow_mul, hx x, period, one_zpow, inv_one, mul_one]
    have zero : k % (Monoid.exponent G : ℤ) = 0 := by
      by_contra hr
      have least := Monoid.exponent_min' (G := G) (k % (Monoid.exponent G : ℤ)).toNat (by omega)
        fun x => by rw [← zpow_natCast, Int.toNat_of_nonneg h0, kill x]
      omega
    exact Int.dvd_of_emod_eq_zero zero
  · rintro ⟨t, rfl⟩ x
    rw [zpow_mul, period, one_zpow]

theorem exponent_divides_nat (G : Type*) [Group G] (fin : Monoid.ExponentExists G) {k : ℕ}
    (h : ∀ x : G, x ^ k = 1) : Monoid.exponent G ∣ k :=
  Int.natCast_dvd_natCast.mp <| (exponent_divides G fin k).mp fun x => by rw [zpow_natCast, h x]

theorem order_divides_exponent (G : Type*) [Group G] (fin : Monoid.ExponentExists G) (x : G) :
    IsOfFinOrder x ∧ orderOf x ∣ Monoid.exponent G := by
  refine ⟨isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Monoid.exponent_pos.mpr fin, Monoid.pow_exponent_eq_one x⟩, ?_⟩
  exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)

/-- Part 2, from finitely many finite orders to the exponent: their lcm `ℓ` kills every element, and
the exponent and `ℓ` divide each other. -/
theorem exponent_eq_lcm (G : Type*) [Group G] (tors : ∀ x : G, IsOfFinOrder x)
    (few : (Set.range (orderOf : G → ℕ)).Finite) :
    Monoid.ExponentExists G ∧ Monoid.exponent G = few.toFinset.lcm id := by
  have mem (x : G) : orderOf x ∈ few.toFinset := few.mem_toFinset.mpr ⟨x, rfl⟩
  have pos : 0 < few.toFinset.lcm id := by
    refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi => ?_)
    obtain ⟨x, rfl⟩ := few.mem_toFinset.mp hi
    exact (tors x).orderOf_pos.ne'
  have kill (x : G) : x ^ few.toFinset.lcm id = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm (f := id) (mem x))
  have fin : Monoid.ExponentExists G := ⟨_, pos, kill⟩
  refine ⟨fin, Nat.dvd_antisymm (exponent_divides_nat G fin kill) (Finset.lcm_dvd fun i hi => ?_)⟩
  obtain ⟨x, rfl⟩ := few.mem_toFinset.mp hi
  exact (order_divides_exponent G fin x).2

theorem few_orders (G : Type*) [Group G] (fin : Monoid.ExponentExists G) :
    (Set.range (orderOf : G → ℕ)).Finite := by
  refine (Monoid.exponent G).divisors.finite_toSet.subset ?_
  rintro _ ⟨x, rfl⟩
  exact Nat.mem_divisors.mpr
    ⟨(order_divides_exponent G fin x).2, (Monoid.exponent_pos.mpr fin).ne'⟩

/-- `grp.foundations.exponent-and-element-orders.proof-divide-by-the-exponent`.
The four parts in the order of the prose: division with remainder by the exponent, two numbers that
divide each other, the group order as a common multiple, and part 1 applied to the subgroup. -/
theorem exponent_and_orders (G : Type*) [Group G] :
    (Monoid.ExponentExists G →
      (∀ k : ℤ, (∀ x : G, x ^ k = 1) ↔ (Monoid.exponent G : ℤ) ∣ k) ∧
      ∀ x : G, IsOfFinOrder x ∧ orderOf x ∣ Monoid.exponent G) ∧
    ((Monoid.ExponentExists G ↔
        (∀ x : G, IsOfFinOrder x) ∧ (Set.range (orderOf : G → ℕ)).Finite) ∧
      (Monoid.ExponentExists G → ∃ few : (Set.range (orderOf : G → ℕ)).Finite,
        Monoid.exponent G = few.toFinset.lcm id)) ∧
    (Finite G → Monoid.ExponentExists G ∧
      (∃ few : (Set.range (orderOf : G → ℕ)).Finite,
        Monoid.exponent G = few.toFinset.lcm id) ∧
      Monoid.exponent G ∣ Nat.card G) ∧
    (∀ H : Subgroup G, Monoid.ExponentExists G →
      Monoid.ExponentExists H ∧ Monoid.exponent H ∣ Monoid.exponent G) := by
  refine ⟨fun fin => ⟨exponent_divides G fin, order_divides_exponent G fin⟩, ⟨⟨fun fin => ?_, ?_⟩,
    fun fin => ?_⟩, fun _ => ?_, fun H fin => ?_⟩
  · exact ⟨fun x => (order_divides_exponent G fin x).1, few_orders G fin⟩
  · exact fun h => (exponent_eq_lcm G h.1 h.2).1
  · exact ⟨few_orders G fin,
      (exponent_eq_lcm G (fun x => (order_divides_exponent G fin x).1) (few_orders G fin)).2⟩
  · have few : (Set.range (orderOf : G → ℕ)).Finite := Set.finite_range _
    obtain ⟨fin, eq⟩ := exponent_eq_lcm G isOfFinOrder_of_finite few
    refine ⟨fin, ⟨few, eq⟩, eq ▸ Finset.lcm_dvd fun i hi => ?_⟩
    obtain ⟨x, rfl⟩ := few.mem_toFinset.mp hi
    exact orderOf_dvd_natCard x
  · have kill (x : H) : x ^ Monoid.exponent G = 1 :=
      Subtype.ext (Monoid.pow_exponent_eq_one (x : G))
    have finH : Monoid.ExponentExists H := ⟨_, Monoid.exponent_pos.mpr fin, kill⟩
    exact ⟨finH, exponent_divides_nat H finH kill⟩

end Exponent

end Arche.Lessons.GroupProofs.Foundations.LcmOrderAndExponent
