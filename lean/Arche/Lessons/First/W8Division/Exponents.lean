import Arche.Lessons.First.W8Division.Factorisation

/-!
# Exponents of primes, and the numbers whose cube is a square

`v p n` is the greatest `e` with `p ^ e ∣ n`, as in `nt.division.exponent`. Mathlib's valuations and
its unique factorisation are not used; from `Factorisation` only the existence of a factorisation is.
-/

namespace Arche.Lessons.First.W8Division.Exponents

open Factorisation (exists_factors)

/-- The exponent of `p` in the integer `n`. -/
def v (p : ℕ) (n : ℤ) : ℕ := Nat.findGreatest (fun e => (p : ℤ) ^ e ∣ n) n.natAbs

theorem le_of_pow_dvd {p : ℕ} (hp : 1 < p) {n : ℤ} (hn : n ≠ 0) {e : ℕ} (h : (p : ℤ) ^ e ∣ n) :
    e ≤ n.natAbs := by
  have h1 : p ^ e ∣ n.natAbs := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  exact (Nat.lt_pow_self hp).le.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h1)

/-- `v p n` is the greatest `e` with `p ^ e ∣ n`. -/
theorem v_isGreatest {p : ℕ} (hp : 1 < p) {n : ℤ} (hn : n ≠ 0) :
    IsGreatest {e : ℕ | (p : ℤ) ^ e ∣ n} (v p n) :=
  ⟨Nat.findGreatest_spec (P := fun e => (p : ℤ) ^ e ∣ n) (Nat.zero_le _) (by simp),
    fun _ he => Nat.le_findGreatest (le_of_pow_dvd hp hn he) he⟩

/-- `n = p ^ v * n'` with `p ∤ n'`. -/
theorem exists_form {p : ℕ} (hp : 1 < p) {n : ℤ} (hn : n ≠ 0) :
    ∃ n' : ℤ, n = (p : ℤ) ^ v p n * n' ∧ ¬ (p : ℤ) ∣ n' := by
  obtain ⟨n', h⟩ := (v_isGreatest hp hn).1
  refine ⟨n', h, ?_⟩
  rintro ⟨k, rfl⟩
  have := (v_isGreatest hp hn).2 (show (p : ℤ) ^ (v p n + 1) ∣ n from ⟨k, by rw [pow_succ, mul_assoc, ← h]⟩)
  omega

/-- This form determines the exponent. -/
theorem v_eq {p : ℕ} (hp : 1 < p) {n n' : ℤ} {e : ℕ} (h : n = (p : ℤ) ^ e * n')
    (h' : ¬ (p : ℤ) ∣ n') : v p n = e := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hn : n ≠ 0 := by
    rw [h]; exact mul_ne_zero (pow_ne_zero _ hp0) (by rintro rfl; exact h' (dvd_zero _))
  refine le_antisymm ?_ ((v_isGreatest hp hn).2 ⟨n', h⟩)
  by_contra hlt
  push Not at hlt
  have hd : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ e * n' :=
    h ▸ (pow_dvd_pow _ hlt).trans (v_isGreatest hp hn).1
  rw [pow_succ] at hd
  exact h' ((mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp hd)

/-- Step 1, rule (a). -/
theorem v_mul {p : ℕ} (hp : p.Prime) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    v p (m * n) = v p m + v p n := by
  obtain ⟨m', h1, h1'⟩ := exists_form hp.one_lt hm
  obtain ⟨n', h2, h2'⟩ := exists_form hp.one_lt hn
  refine v_eq hp.one_lt (n' := m' * n') ?_ ?_
  · calc m * n = ((p : ℤ) ^ v p m * m') * ((p : ℤ) ^ v p n * n') := by rw [← h1, ← h2]
      _ = _ := by ring
  · -- Euclid's lemma
    intro h
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim h1' h2'

/-- Step 2 for `v p m ≤ v p n`; here `p` need only be greater than `1`. -/
theorem v_add_aux {p : ℕ} (hp : 1 < p) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hst : v p m ≤ v p n) :
    (m + n ≠ 0 → v p m ≤ v p (m + n)) ∧ (v p m < v p n → m + n ≠ 0 ∧ v p (m + n) = v p m) := by
  obtain ⟨m', h1, h1'⟩ := exists_form hp hm
  obtain ⟨n', h2, -⟩ := exists_form hp hn
  have hsum : m + n = (p : ℤ) ^ v p m * (m' + (p : ℤ) ^ (v p n - v p m) * n') := by
    have e : (p : ℤ) ^ v p n = (p : ℤ) ^ v p m * (p : ℤ) ^ (v p n - v p m) := by
      rw [← pow_add, Nat.add_sub_cancel' hst]
    calc m + n = (p : ℤ) ^ v p m * m' + (p : ℤ) ^ v p n * n' := by rw [← h1, ← h2]
      _ = _ := by rw [e]; ring
  refine ⟨fun h0 => (v_isGreatest hp h0).2 ⟨_, hsum⟩, fun hlt => ?_⟩
  have hb : ¬ (p : ℤ) ∣ m' + (p : ℤ) ^ (v p n - v p m) * n' := fun h =>
    h1' ((dvd_add_left ((dvd_pow_self _ (by omega)).mul_right n')).mp h)
  refine ⟨?_, v_eq hp hsum hb⟩
  rw [hsum]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0)))
    fun h => hb (h ▸ dvd_zero _)

/-- Step 2, rule (b), for every integer `p > 1`. -/
theorem v_add {p : ℕ} (hp : 1 < p) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (m + n ≠ 0 → min (v p m) (v p n) ≤ v p (m + n)) ∧
      (v p m ≠ v p n → m + n ≠ 0 ∧ v p (m + n) = min (v p m) (v p n)) := by
  rcases le_total (v p m) (v p n) with h | h
  · obtain ⟨h1, h2⟩ := v_add_aux hp hm hn h
    rw [min_eq_left h]
    exact ⟨h1, fun hne => h2 (lt_of_le_of_ne h hne)⟩
  · obtain ⟨h1, h2⟩ := v_add_aux hp hn hm h
    rw [min_eq_right h, add_comm m n]
    exact ⟨h1, fun hne => h2 (lt_of_le_of_ne h hne.symm)⟩

/-! ### Step 3 -/

theorem v_one {p : ℕ} (hp : 1 < p) : v p 1 = 0 :=
  v_eq hp (n' := 1) (by simp) fun h => by
    have := Int.le_of_dvd one_pos h
    omega

theorem v_pow {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) (k : ℕ) : v p (n ^ k) = k * v p n := by
  induction k with
  | zero => simp [v_one hp.one_lt]
  | succ k ih => rw [pow_succ, v_mul hp (pow_ne_zero _ hn) hn, ih]; ring

/-- A prime `q` has exponent `1` in itself and divides no other prime. -/
theorem v_prime {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    v q (p : ℤ) = if p = q then 1 else 0 := by
  split_ifs with h
  · subst h
    refine v_eq hp.one_lt (n' := 1) (by simp) fun h => ?_
    have := Int.le_of_dvd one_pos h
    have := hp.two_le
    omega
  · refine v_eq hq.one_lt (n' := p) (by simp) fun hd => h ?_
    exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hd)).symm

/-- The exponents of a product of prime powers can be read off. -/
theorem v_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) {q : ℕ} (hq : q.Prime) :
    v q ((∏ p ∈ S, p ^ e p : ℕ) : ℤ) = if q ∈ S then e q else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [v_one hq.one_lt]
  | insert a S ha ih =>
    have hap : a.Prime := hS a (by simp)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (by simp [hp])
    have h1 : ((a : ℤ) ^ e a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hap.ne_zero)
    have h2 : ((∏ p ∈ S, p ^ e p : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS' p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.cast_mul, Nat.cast_pow, v_mul hq h1 h2,
      v_pow hq (by exact_mod_cast hap.ne_zero), v_prime hq hap, ih hS']
    by_cases h : a = q
    · subst h; simp [ha]
    · simp [h, Ne.symm h]

theorem v_natAbs (p : ℕ) (n : ℤ) : v p (n.natAbs : ℤ) = v p n := by
  simp [v, Int.natAbs_abs]

/-- The primes that divide `n`. -/
theorem mem_primes {n : ℤ} (hn : n ≠ 0) {q : ℕ} :
    q ∈ n.natAbs.primeFactors ↔ q.Prime ∧ (q : ℤ) ∣ n := by
  rw [Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.mpr hn), Int.natCast_dvd]

theorem v_eq_zero {q : ℕ} (hq : 1 < q) {n : ℤ} (h : ¬ (q : ℤ) ∣ n) : v q n = 0 :=
  v_eq hq (n' := n) (by simp) h

/-- If `|n|` is the product of a list of primes, then `v q n` counts `q` in the list. -/
theorem v_list {q : ℕ} (hq : q.Prime) : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
    v q (l.prod : ℤ) = l.count q
  | [], _ => by simp [v_one hq.one_lt]
  | p :: l, hl => by
      have hp : p.Prime := hl p (by simp)
      have hl' : ∀ r ∈ l, r.Prime := fun r hr => hl r (by simp [hr])
      have h2 : ((l.prod : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast (List.prod_pos fun r hr => (hl' r hr).pos).ne'
      rw [List.prod_cons, Nat.cast_mul, v_mul hq (by exact_mod_cast hp.ne_zero) h2,
        v_prime hq hp, v_list hq l hl', List.count_cons, add_comm]
      simp

/-- Step 3, first part of rule (c): `|n| = ∏ q ^ v q n` over the primes that divide `n`. -/
theorem natAbs_eq_prod {n : ℤ} (hn : n ≠ 0) :
    n.natAbs = ∏ q ∈ n.natAbs.primeFactors, q ^ v q n := by
  obtain ⟨l, hl, hprod⟩ := exists_factors n.natAbs (Int.natAbs_pos.mpr hn)
  have hv : ∀ q, q.Prime → v q n = l.count q := fun q hq => by
    rw [← v_natAbs, ← hprod, v_list hq l hl]
  have hsub : l.toFinset ⊆ n.natAbs.primeFactors := fun q hq => by
    have hq := List.mem_toFinset.mp hq
    rw [Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.mpr hn)]
    exact ⟨hl q hq, hprod ▸ List.dvd_prod hq⟩
  calc n.natAbs = l.prod := hprod.symm
    _ = ∏ q ∈ l.toFinset, q ^ l.count q := Finset.prod_list_count l
    _ = ∏ q ∈ n.natAbs.primeFactors, q ^ l.count q :=
        Finset.prod_subset hsub fun q _ h => by
          rw [List.count_eq_zero_of_not_mem (by simpa using h), pow_zero]
    _ = _ := Finset.prod_congr rfl fun q hq => by rw [hv q (Nat.prime_of_mem_primeFactors hq)]

/-- The same product over any larger finite set of primes. -/
theorem natAbs_eq_prod_of_subset {n : ℤ} (hn : n ≠ 0) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (h : n.natAbs.primeFactors ⊆ S) : n.natAbs = ∏ q ∈ S, q ^ v q n := by
  conv_lhs => rw [natAbs_eq_prod hn]
  refine Finset.prod_subset h fun q hq hq' => ?_
  rw [v_eq_zero (hS q hq).one_lt fun hd => hq' ((mem_primes hn).mpr ⟨hS q hq, hd⟩), pow_zero]

/-- Step 3, second part of rule (c). -/
theorem dvd_iff {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    m ∣ n ↔ ∀ q : ℕ, q.Prime → v q m ≤ v q n := by
  constructor
  · rintro ⟨k, rfl⟩ q hq
    rw [v_mul hq hm (right_ne_zero_of_mul hn)]
    exact Nat.le_add_right _ _
  · intro h
    set S := m.natAbs.primeFactors ∪ n.natAbs.primeFactors with hSdef
    have hS : ∀ p ∈ S, p.Prime := fun p hp => by
      rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    -- the integer `k = ∏ q ^ (v q n - v q m)`
    have key : n.natAbs = m.natAbs * ∏ q ∈ S, q ^ (v q n - v q m) := by
      rw [natAbs_eq_prod_of_subset hn hS Finset.subset_union_right,
        natAbs_eq_prod_of_subset hm hS Finset.subset_union_left, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun q hq => by
        rw [← pow_add, Nat.add_sub_cancel' (h q (hS q hq))]
    exact Int.natAbs_dvd_natAbs.mp ⟨_, key⟩

/-- A positive integer is determined by its exponents. -/
theorem eq_of_v_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ q : ℕ, q.Prime → v q (a : ℤ) = v q (b : ℤ)) : a = b := by
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  exact Nat.dvd_antisymm
    (Int.natCast_dvd_natCast.mp ((dvd_iff ha' hb').mpr fun q hq => (h q hq).le))
    (Int.natCast_dvd_natCast.mp ((dvd_iff hb' ha').mpr fun q hq => (h q hq).ge))

/-! ### Step 4 -/

/-- A positive integer whose exponents are `f`, for `f` that is `0` outside the primes of `m n`. -/
theorem exists_with_exponents {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (f : ℕ → ℕ)
    (hf : ∀ q, v q m = 0 → v q n = 0 → f q = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ q : ℕ, q.Prime → v q (D : ℤ) = f q := by
  set S := m.natAbs.primeFactors ∪ n.natAbs.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  refine ⟨∏ p ∈ S, p ^ f p, Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _, fun q hq => ?_⟩
  rw [v_prod hS f hq]
  split_ifs with h
  · rfl
  · have h' := Finset.notMem_union.mp h
    exact (hf q (v_eq_zero hq.one_lt fun hd => h'.1 ((mem_primes hm).mpr ⟨hq, hd⟩))
      (v_eq_zero hq.one_lt fun hd => h'.2 ((mem_primes hn).mpr ⟨hq, hd⟩))).symm

/-- Step 4: the positive integer with exponents `min` is a common divisor that all others divide, so
it is the greatest one, `gcd m n`. -/
theorem gcd_spec {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsGreatest {d : ℤ | d ∣ m ∧ d ∣ n} (Int.gcd m n) ∧
      ∀ q : ℕ, q.Prime → v q (Int.gcd m n) = min (v q m) (v q n) := by
  obtain ⟨D, hD, hv⟩ := exists_with_exponents hm hn (fun q => min (v q m) (v q n))
    fun q h1 h2 => by simp [h1, h2]
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  -- the common divisors are the `d ≠ 0` with exponents at most `min`
  have hcommon : ∀ d : ℤ, d ≠ 0 →
      ((d ∣ m ∧ d ∣ n) ↔ ∀ q : ℕ, q.Prime → v q d ≤ min (v q m) (v q n)) := fun d hd => by
    rw [dvd_iff hd hm, dvd_iff hd hn]
    exact ⟨fun h q hq => le_min (h.1 q hq) (h.2 q hq),
      fun h => ⟨fun q hq => (h q hq).trans (min_le_left _ _),
        fun q hq => (h q hq).trans (min_le_right _ _)⟩⟩
  have hDmem : (D : ℤ) ∣ m ∧ (D : ℤ) ∣ n := (hcommon D hD0).mpr fun q hq => (hv q hq).le
  have hall : ∀ d : ℤ, d ∣ m ∧ d ∣ n → d ∣ D := fun d hd => by
    have hd0 : d ≠ 0 := by rintro rfl; exact hm (zero_dvd_iff.mp hd.1)
    exact (dvd_iff hd0 hD0).mpr fun q hq => ((hcommon d hd0).mp hd q hq).trans (hv q hq).ge
  have hgreat : IsGreatest {d : ℤ | d ∣ m ∧ d ∣ n} (D : ℤ) :=
    ⟨hDmem, fun d hd => Int.le_of_dvd (by exact_mod_cast hD) (hall d hd)⟩
  -- Mathlib's `gcd` is this number
  have heq : Int.gcd m n = D := Nat.dvd_antisymm
    (Int.natCast_dvd_natCast.mp (hall _ ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩))
    (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hDmem.1 hDmem.2))
  rw [heq]
  exact ⟨hgreat, hv⟩

/-- Step 4: the positive integer with exponents `max` is a common multiple that divides all others,
so it is the least positive one, `lcm m n`. -/
theorem lcm_spec {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    IsLeast {c : ℤ | 0 < c ∧ m ∣ c ∧ n ∣ c} (Int.lcm m n) ∧
      ∀ q : ℕ, q.Prime → v q (Int.lcm m n) = max (v q m) (v q n) := by
  obtain ⟨L, hL, hv⟩ := exists_with_exponents hm hn (fun q => max (v q m) (v q n))
    fun q h1 h2 => by simp [h1, h2]
  have hL0 : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have hcommon : ∀ c : ℤ, c ≠ 0 →
      ((m ∣ c ∧ n ∣ c) ↔ ∀ q : ℕ, q.Prime → max (v q m) (v q n) ≤ v q c) := fun c hc => by
    rw [dvd_iff hm hc, dvd_iff hn hc]
    exact ⟨fun h q hq => max_le (h.1 q hq) (h.2 q hq),
      fun h => ⟨fun q hq => (le_max_left _ _).trans (h q hq),
        fun q hq => (le_max_right _ _).trans (h q hq)⟩⟩
  have hLmem : m ∣ (L : ℤ) ∧ n ∣ (L : ℤ) := (hcommon L hL0).mpr fun q hq => (hv q hq).ge
  have hall : ∀ c : ℤ, c ≠ 0 → m ∣ c ∧ n ∣ c → (L : ℤ) ∣ c := fun c hc h =>
    (dvd_iff hL0 hc).mpr fun q hq => (hv q hq).le.trans ((hcommon c hc).mp h q hq)
  have hleast : IsLeast {c : ℤ | 0 < c ∧ m ∣ c ∧ n ∣ c} (L : ℤ) :=
    ⟨⟨by exact_mod_cast hL, hLmem⟩, fun c hc => Int.le_of_dvd hc.1 (hall c hc.1.ne' hc.2)⟩
  have heq : Int.lcm m n = L := Nat.dvd_antisymm
    (Int.natCast_dvd_natCast.mp (Int.coe_lcm_dvd hLmem.1 hLmem.2))
    (Int.natCast_dvd_natCast.mp (hall _ (by exact_mod_cast Int.lcm_ne_zero hm hn)
      ⟨Int.dvd_lcm_left .., Int.dvd_lcm_right ..⟩))
  rw [heq]
  exact ⟨hleast, hv⟩

/-- Step 4: `min + max` is the sum, for each prime. -/
theorem gcd_mul_lcm {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Int.gcd m n * Int.lcm m n = (m * n).natAbs := by
  have hg : 0 < Int.gcd m n := by exact_mod_cast Int.gcd_pos_of_ne_zero_left n hm
  have hl : 0 < Int.lcm m n := Nat.pos_of_ne_zero (Int.lcm_ne_zero hm hn)
  refine eq_of_v_eq (Nat.mul_pos hg hl) (Int.natAbs_pos.mpr (mul_ne_zero hm hn)) fun q hq => ?_
  rw [Nat.cast_mul, v_mul hq (by exact_mod_cast hg.ne') (by exact_mod_cast hl.ne'),
    (gcd_spec hm hn).2 q hq, (lcm_spec hm hn).2 q hq, v_natAbs, v_mul hq hm hn, min_add_max]

/-- `nt.division.exponents.proof`: the rules (a) to (d). -/
theorem exponents {p : ℕ} (hp : p.Prime) {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    v p (m * n) = v p m + v p n ∧
    ((m + n ≠ 0 → min (v p m) (v p n) ≤ v p (m + n)) ∧
      (v p m ≠ v p n → m + n ≠ 0 ∧ v p (m + n) = min (v p m) (v p n))) ∧
    ((m ∣ n ↔ ∀ q : ℕ, q.Prime → v q m ≤ v q n) ∧
      |n| = ∏ q ∈ n.natAbs.primeFactors, (q : ℤ) ^ v q n) ∧
    (v p (Int.gcd m n) = min (v p m) (v p n) ∧ v p (Int.lcm m n) = max (v p m) (v p n) ∧
      (Int.gcd m n : ℤ) * Int.lcm m n = |m * n|) := by
  refine ⟨v_mul hp hm hn, v_add hp.one_lt hm hn, ⟨dvd_iff hm hn, ?_⟩,
    (gcd_spec hm hn).2 p hp, (lcm_spec hm hn).2 p hp, ?_⟩
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast natAbs_eq_prod hn
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast gcd_mul_lcm hm hn

/-! ## When a cube is a square -/

/-- Step 1. The exponents of `a` and `b` are `2 e` and `3 e`. -/
theorem square_cube_exponents {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 3 = b ^ 2) {p : ℕ}
    (hp : p.Prime) : ∃ e : ℕ, v p (a : ℤ) = 2 * e ∧ v p (b : ℤ) = 3 * e := by
  have h3 : 3 * v p (a : ℤ) = 2 * v p (b : ℤ) := by
    rw [← v_pow hp (by exact_mod_cast ha.ne'), ← v_pow hp (by exact_mod_cast hb.ne')]
    exact_mod_cast congrArg (fun x : ℕ => v p (x : ℤ)) h
  exact ⟨v p (a : ℤ) / 2, by omega, by omega⟩

/-- `x.nt.division.square-cube.solution`: exactly one positive `c` has `a = c ^ 2` and `b = c ^ 3`,
and it is `b / a`. -/
theorem square_cube {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ^ 3 = b ^ 2) :
    (∃! c : ℕ, 0 < c ∧ a = c ^ 2 ∧ b = c ^ 3) ∧
      ∀ c : ℕ, 0 < c → a = c ^ 2 → b = c ^ 3 → (c : ℚ) = b / a := by
  -- Step 3. `c = c ^ 3 / c ^ 2 = b / a`
  have hquot : ∀ c : ℕ, 0 < c → a = c ^ 2 → b = c ^ 3 → (c : ℚ) = b / a := by
    rintro c hc rfl rfl
    have : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
  refine ⟨?_, hquot⟩
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  choose! e he using fun (p : ℕ) (hp : p.Prime) => square_cube_exponents ha hb h hp
  -- Step 2. `c = ∏ p ^ e p` over the primes that divide `a`
  have hS : ∀ p ∈ a.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set c := ∏ p ∈ a.primeFactors, p ^ e p with hcdef
  have hc : 0 < c := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hvc : ∀ q : ℕ, q.Prime → v q (c : ℤ) = e q := fun q hq => by
    rw [hcdef, v_prod hS e hq]
    split_ifs with hqa
    · rfl
    · -- for the other primes `e q = 0`
      have h0 : v q (a : ℤ) = 0 := v_eq_zero hq.one_lt fun hd =>
        hqa ((mem_primes ha0).mpr ⟨hq, hd⟩)
      have := (he q hq).1
      omega
  have hac : a = c ^ 2 := eq_of_v_eq ha (pow_pos hc 2) fun q hq => by
    rw [Nat.cast_pow, v_pow hq hc0, hvc q hq, (he q hq).1]
  have hbc : b = c ^ 3 := eq_of_v_eq hb (pow_pos hc 3) fun q hq => by
    rw [Nat.cast_pow, v_pow hq hc0, hvc q hq, (he q hq).2]
  refine ⟨c, ⟨hc, hac, hbc⟩, ?_⟩
  rintro d ⟨hd, h1, h2⟩
  exact_mod_cast (hquot d hd h1 h2).trans (hquot c hc hac hbc).symm

end Arche.Lessons.First.W8Division.Exponents
