import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# The rules for Euler's function

Multiplicativity, the values at prime powers and the product formula, proved twice: by pairs of
residues with an induction on the number of primes, and by inclusion and exclusion.
-/

namespace Arche.Lessons.GroupProofs.Foundations.TotientRules

open Finset

/-- Euler's function: the number of `a` with `1 ≤ a ≤ n` and `gcd (a, n) = 1`. -/
def phi (n : ℕ) : ℕ := #{a ∈ Icc 1 n | Nat.gcd a n = 1}

/-- `n = p_1 ^ k_1 ⋯ p_r ^ k_r` with distinct primes and positive exponents. -/
def IsFactorisation (n : ℕ) {r : ℕ} (p k : Fin r → ℕ) : Prop :=
  Function.Injective p ∧ (∀ i, (p i).Prime) ∧ (∀ i, 1 ≤ k i) ∧ n = ∏ i, p i ^ k i

/-- The three rules, for every factorisation of `n`, with the remarks that follow them. -/
def Rules.{u} : Prop :=
  -- part 1
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 → phi (m * n) = phi m * phi n) ∧
  -- part 2
  (∀ p k : ℕ, p.Prime → 1 ≤ k →
    phi (p ^ k) = p ^ k - p ^ (k - 1) ∧ phi (p ^ k) = p ^ (k - 1) * (p - 1)) ∧
  -- part 3
  (∀ n : ℕ, 1 ≤ n → ∃ (r : ℕ) (p k : Fin r → ℕ), IsFactorisation n p k) ∧
  (∀ (n r : ℕ) (p k : Fin r → ℕ), IsFactorisation n p k →
    phi n = ∏ i, p i ^ (k i - 1) * (p i - 1) ∧ (phi n : ℚ) = n * ∏ i, (1 - 1 / (p i : ℚ))) ∧
  -- the value at 1 and parts 1 and 2 determine the function
  phi 1 = 1 ∧
  (∀ (R : Type u) [CommRing R] (f : ℕ → R), f 1 = 1 →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 → f (m * n) = f m * f n) →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → f (p ^ k) = (p : R) ^ k - (p : R) ^ (k - 1)) →
    ∀ n : ℕ, 1 ≤ n → f n = phi n) ∧
  -- the example, and the count of units
  (phi 2250 = phi 2 * phi (3 ^ 2) * phi (5 ^ 3) ∧ phi 2250 = 600) ∧
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 →
    Nat.card (ZMod (m * n))ˣ = Nat.card ((ZMod m)ˣ × (ZMod n)ˣ)) ∧
  -- neither hypothesis can be dropped
  (∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ phi (m * n) ≠ phi m * phi n) ∧
  ∃ b k : ℕ, 1 ≤ b ∧ 1 ≤ k ∧ phi (b ^ k) ≠ b ^ k - b ^ (k - 1)

/-! ### Shared facts -/

/-- `φ(n)` is also the count over the range `0, …, n - 1`, which is Mathlib's definition. -/
theorem phi_eq_totient (n : ℕ) : phi n = n.totient := by
  rw [← Nat.filter_coprime_Ico_eq_totient n 1, phi]
  congr 1
  ext a
  simp only [mem_filter, mem_Icc, mem_Ico]
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
  exact and_congr_left fun _ => by omega

/-- There are `m` multiples of `e` in `1, …, e m`, namely `e, 2e, …, m e`. -/
theorem card_multiples {e : ℕ} (he : 0 < e) (m : ℕ) : #{a ∈ Icc 1 (e * m) | e ∣ a} = m := by
  have : {a ∈ Icc 1 (e * m) | e ∣ a} = (Icc 1 m).image (e * ·) := by
    ext a
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, t, rfl⟩
      exact ⟨t, ⟨Nat.pos_of_mul_pos_left h1, Nat.le_of_mul_le_mul_left h2 he⟩, rfl⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos he h1, Nat.mul_le_mul_left e h2⟩, dvd_mul_right e t⟩
  rw [this, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left he h), Nat.card_Icc,
    Nat.add_sub_cancel]

theorem pow_sub_pow {p k : ℕ} (hk : 1 ≤ k) : p ^ k - p ^ (k - 1) = p ^ (k - 1) * (p - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, Nat.mul_sub, mul_one, pow_succ]

/-- The two forms of the product agree, since `p ^ (k - 1) (p - 1) = p ^ k (1 - 1 / p)`. -/
theorem two_forms {n r : ℕ} {p k : Fin r → ℕ} (h : IsFactorisation n p k) :
    ((∏ i, p i ^ (k i - 1) * (p i - 1) : ℕ) : ℚ) = n * ∏ i, (1 - 1 / (p i : ℚ)) := by
  obtain ⟨-, hp, hk, rfl⟩ := h
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (hk i)
  have p0 : (p i : ℚ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
  rw [hj, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sub (hp i).one_le]
  push_cast
  field_simp
  ring

theorem exists_factorisation {n : ℕ} (hn : 1 ≤ n) :
    ∃ (r : ℕ) (p k : Fin r → ℕ), IsFactorisation n p k := by
  let e := n.primeFactors.equivFin.symm
  refine ⟨_, fun i => e i, fun i => n.factorization (e i),
    fun i j h => e.injective (Subtype.ext h), fun i => Nat.prime_of_mem_primeFactors (e i).2,
    fun i => ?_, ?_⟩
  · have mem := (e i).2
    exact (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors mem)
  · rw [e.prod_comp fun q : n.primeFactors => (q : ℕ) ^ n.factorization q,
      prod_coe_sort n.primeFactors fun q => q ^ n.factorization q]
    exact (Nat.prod_factorization_pow_eq_self (by omega)).symm

/-- The induction on the number of primes: it uses the value at `1` and parts 1 and 2 only. -/
theorem product_of_rules {R : Type*} [CommSemiring R] (f : ℕ → R) (one : f 1 = 1)
    (mul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 → f (m * n) = f m * f n)
    (pow : ∀ p k : ℕ, p.Prime → 1 ≤ k → f (p ^ k) = (p ^ (k - 1) * (p - 1) : ℕ)) :
    ∀ (r : ℕ) (p k : Fin r → ℕ), Function.Injective p → (∀ i, (p i).Prime) → (∀ i, 1 ≤ k i) →
      f (∏ i, p i ^ k i) = (∏ i, p i ^ (k i - 1) * (p i - 1) : ℕ) := by
  intro r
  induction r with
  | zero => intro p k _ _ _; simpa using one
  | succ r ih =>
    intro p k inj hp hk
    have cop : Nat.Coprime (∏ i : Fin r, p i.castSucc ^ k i.castSucc)
        (p (Fin.last r) ^ k (Fin.last r)) := by
      refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes (hp _) (hp _)).mpr fun h => (Fin.castSucc_lt_last i).ne (inj h)
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      mul _ _ (prod_pos fun i _ => pow_pos (hp _).pos _) (pow_pos (hp _).pos _) cop,
      ih (fun i => p i.castSucc) (fun i => k i.castSucc) (inj.comp (Fin.castSucc_injective r))
        (fun i => hp _) (fun i => hk _),
      pow _ _ (hp _) (hk _), ← Nat.cast_mul]

/-- The remarks after the three parts follow from the parts. -/
theorem rules_of_parts.{u}
    (mul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 → phi (m * n) = phi m * phi n)
    (pow : ∀ p k : ℕ, p.Prime → 1 ≤ k →
      phi (p ^ k) = p ^ k - p ^ (k - 1) ∧ phi (p ^ k) = p ^ (k - 1) * (p - 1))
    (prod : ∀ (n r : ℕ) (p k : Fin r → ℕ), IsFactorisation n p k →
      phi n = ∏ i, p i ^ (k i - 1) * (p i - 1) ∧ (phi n : ℚ) = n * ∏ i, (1 - 1 / (p i : ℚ))) :
    Rules.{u} := by
  have ex : phi 2250 = phi 2 * phi (3 ^ 2) * phi (5 ^ 3) := by
    rw [← mul 2 (3 ^ 2) (by norm_num) (by norm_num) (by norm_num),
      ← mul (2 * 3 ^ 2) (5 ^ 3) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨mul, pow, fun n => exists_factorisation, prod, by decide, ?_, ⟨ex, ?_⟩, ?_,
    ⟨2, 2, by decide⟩, ⟨4, 1, by decide⟩⟩
  · intro R _ f one fmul fpow n hn
    obtain ⟨r, p, k, h⟩ := exists_factorisation hn
    rw [(prod n r p k h).1]
    obtain ⟨inj, hp, hk, rfl⟩ := h
    refine product_of_rules f one fmul (fun p k hp hk => ?_) r p k inj hp hk
    rw [fpow p k hp hk, ← pow_sub_pow hk, Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by omega)),
      Nat.cast_pow, Nat.cast_pow]
  · rw [ex, (pow 3 2 (by norm_num) (by norm_num)).2, (pow 5 3 (by norm_num) (by norm_num)).2,
      show phi 2 = 1 by decide]
    norm_num
  · intro m n hm hn h
    have units : ∀ N : ℕ, 1 ≤ N → Nat.card (ZMod N)ˣ = phi N := by
      intro N hN
      have : NeZero N := ⟨by omega⟩
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, phi_eq_totient]
    rw [Nat.card_prod, units _ (Nat.mul_pos hm hn), units m hm, units n hn, mul m n hm hn h]

/-! ### Pairs of residues -/

/-- The set `U_N` of the `x` in `0, …, N - 1` prime to `N`. -/
def U (N : ℕ) : Finset ℕ := {x ∈ range N | Nat.gcd x N = 1}

theorem card_U (N : ℕ) : #(U N) = phi N := by
  rw [phi_eq_totient, Nat.totient, U]
  congr 1
  ext x
  simp only [mem_filter]
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]

/-- Part 1: `x ↦ (x mod m, x mod n)` matches `U_{mn}` with `U_m × U_n`. -/
theorem phi_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Nat.gcd m n = 1) :
    phi (m * n) = phi m * phi n := by
  let ρ : ℕ → ℕ × ℕ := fun x => (x % m, x % n)
  have maps : ∀ x ∈ range (m * n), ρ x ∈ range m ×ˢ range n := fun x _ =>
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), mem_range.mpr (Nat.mod_lt _ hn)⟩
  have inj : Set.InjOn ρ (range (m * n)) := by
    intro x hx y hy e
    have hx := mem_range.mp hx
    have hy := mem_range.mp hy
    have em : (m : ℤ) ∣ x - y :=
      (Nat.modEq_iff_dvd.mp (show y ≡ x [MOD m] from (congrArg Prod.fst e).symm))
    have en : (n : ℤ) ∣ x - y :=
      (Nat.modEq_iff_dvd.mp (show y ≡ x [MOD n] from (congrArg Prod.snd e).symm))
    obtain ⟨t, ht⟩ := em
    have nt : (n : ℤ) ∣ t := by
      rw [ht] at en
      exact (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_comm.mp h)).dvd_of_dvd_mul_left en
    have mn : ((m * n : ℕ) : ℤ) ∣ x - y := by
      rw [ht, Nat.cast_mul]
      exact mul_dvd_mul_left _ nt
    have := Int.eq_zero_of_abs_lt_dvd mn (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  have surj : Set.SurjOn ρ (range (m * n)) (range m ×ˢ range n : Finset (ℕ × ℕ)) :=
    surjOn_of_injOn_of_card_le ρ maps inj (by simp)
  have units : ∀ x, Nat.gcd x (m * n) = 1 ↔ Nat.gcd (x % m) m = 1 ∧ Nat.gcd (x % n) n = 1 := by
    intro x
    rw [(Nat.mod_modEq x m).gcd_eq, (Nat.mod_modEq x n).gcd_eq]
    exact Nat.coprime_mul_iff_right
  rw [← card_U, ← card_U, ← card_U, ← card_product]
  refine card_nbij ρ (fun x hx => ?_) (inj.mono fun x hx => (mem_filter.mp hx).1) ?_
  · obtain ⟨hx, hu⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp (maps x hx)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h1, ((units x).mp hu).1⟩,
      mem_filter.mpr ⟨h2, ((units x).mp hu).2⟩⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨ha, ua⟩ := mem_filter.mp ha
    obtain ⟨hb, ub⟩ := mem_filter.mp hb
    obtain ⟨x, hx, e⟩ := surj (mem_product.mpr ⟨ha, hb⟩)
    refine ⟨x, mem_filter.mpr ⟨hx, (units x).mpr ?_⟩, e⟩
    rw [show x % m = a from congrArg Prod.fst e, show x % n = b from congrArg Prod.snd e]
    exact ⟨ua, ub⟩

/-- Part 2: strike out the multiples of `p`. -/
theorem phi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    phi (p ^ k) = p ^ k - p ^ (k - 1) := by
  have bad : ∀ a, ¬ Nat.gcd a (p ^ k) = 1 ↔ p ∣ a := by
    intro a
    rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      hp.coprime_iff_not_dvd, not_not]
  have split := card_filter_add_card_filter_not (s := Icc 1 (p ^ k)) fun a => Nat.gcd a (p ^ k) = 1
  have count := card_multiples hp.pos (p ^ (k - 1))
  rw [← pow_succ', Nat.sub_add_cancel hk] at count
  simp only [bad, count, Nat.card_Icc] at split
  change phi (p ^ k) + _ = _ at split
  omega

/-- Atom `grp.foundations.totient-multiplicative.proof-residue-pairs`.
The map to pairs of residues is injective, hence bijective by size, and matches the residues prime to the
modulus; prime powers are counted directly; the product formula is an induction on the number of primes. -/
theorem rules_by_residue_pairs.{u} : Rules.{u} := by
  have pow : ∀ p k : ℕ, p.Prime → 1 ≤ k →
      phi (p ^ k) = p ^ k - p ^ (k - 1) ∧ phi (p ^ k) = p ^ (k - 1) * (p - 1) := fun p k hp hk =>
    ⟨phi_prime_pow hp hk, (phi_prime_pow hp hk).trans (pow_sub_pow hk)⟩
  refine rules_of_parts (fun m n => phi_mul) pow fun n r p k h => ?_
  have e : phi n = ∏ i, p i ^ (k i - 1) * (p i - 1) := by
    obtain ⟨inj, hp, hk, rfl⟩ := h
    exact product_of_rules phi (by decide) (fun m n => phi_mul) (fun p k hp hk => (pow p k hp hk).2)
      r p k inj hp hk
  exact ⟨e, by rw [← two_forms h, e]⟩

/-! ### Inclusion and exclusion -/

/-- The product formula over the set of primes that divide `n`, by inclusion and exclusion. -/
theorem phi_eq_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    (phi n : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ)) := by
  -- `T a` is the set of the primes of `n` that divide `a`
  let T : ℕ → Finset ℕ := fun a => {p ∈ n.primeFactors | p ∣ a}
  have prime : ∀ p ∈ n.primeFactors, p.Prime := fun p => Nat.prime_of_mem_primeFactors
  have divides : ∀ S ∈ n.primeFactors.powerset, ∀ a, (∏ p ∈ S, p) ∣ a ↔ S ∈ (T a).powerset := by
    intro S hS a
    have hS := mem_powerset.mp hS
    rw [mem_powerset]
    constructor
    · exact fun h p hp => mem_filter.mpr ⟨hS hp, (dvd_prod_of_mem _ hp).trans h⟩
    · exact fun h => prod_primes_dvd a (fun p hp => (prime p (hS hp)).prime)
        fun p hp => (mem_filter.mp (h hp)).2
  -- the number of multiples of `e_S`
  have count : ∀ S ∈ n.primeFactors.powerset,
      (n : ℚ) / ((∏ p ∈ S, p : ℕ) : ℚ) = #{a ∈ Icc 1 n | (∏ p ∈ S, p) ∣ a} := by
    intro S hS
    have pos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (prime p (mem_powerset.mp hS hp)).pos
    obtain ⟨m, hm⟩ : (∏ p ∈ S, p) ∣ n := prod_primes_dvd n
      (fun p hp => (prime p (mem_powerset.mp hS hp)).prime)
      fun p hp => Nat.dvd_of_mem_primeFactors (mem_powerset.mp hS hp)
    generalize ∏ p ∈ S, p = e at pos hm
    subst hm
    rw [card_multiples pos, Nat.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')]
  have coprime_iff : ∀ a, T a = ∅ ↔ Nat.gcd a n = 1 := by
    intro a
    rw [← Nat.coprime_iff_gcd_eq_one, ← not_iff_not, Nat.Prime.not_coprime_iff_dvd,
      ← ne_eq, ne_empty_iff_nonempty]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨hp, ha⟩ := mem_filter.mp hp
      exact ⟨p, prime p hp, ha, Nat.dvd_of_mem_primeFactors hp⟩
    · rintro ⟨p, hp, ha, hd⟩
      exact ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, ha⟩⟩
  symm
  calc (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ))
      = ∑ S ∈ n.primeFactors.powerset, (-1 : ℚ) ^ #S * (n / ((∏ p ∈ S, p : ℕ) : ℚ)) := by
        simp only [sub_eq_add_neg]
        rw [prod_one_add, mul_sum]
        refine sum_congr rfl fun S _ => ?_
        rw [prod_neg, Nat.cast_prod, prod_div_distrib, prod_const_one]
        ring
    _ = ∑ S ∈ n.primeFactors.powerset, ∑ a ∈ Icc 1 n,
          if S ∈ (T a).powerset then (-1 : ℚ) ^ #S else 0 := by
        refine sum_congr rfl fun S hS => ?_
        rw [count S hS, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        simp only [divides S hS]
    _ = ∑ a ∈ Icc 1 n, ∑ S ∈ (T a).powerset, (-1 : ℚ) ^ #S := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr]
        exact powerset_mono.mpr (filter_subset _ _)
    _ = ∑ a ∈ Icc 1 n, if Nat.gcd a n = 1 then 1 else 0 := by
        refine sum_congr rfl fun a _ => ?_
        have := congrArg (Int.cast : ℤ → ℚ) (sum_powerset_neg_one_pow_card (x := T a))
        push_cast at this
        rw [this]
        simp only [coprime_iff]
    _ = phi n := by rw [sum_boole]; rfl

/-- The primes of a factorisation are the primes that divide `n`. -/
theorem primeFactors_eq {n r : ℕ} {p k : Fin r → ℕ} (h : IsFactorisation n p k) :
    n.primeFactors = univ.image p := by
  obtain ⟨-, hp, hk, rfl⟩ := h
  ext q
  rw [Nat.mem_primeFactors, mem_image]
  constructor
  · rintro ⟨hq, hd, -⟩
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
    exact ⟨i, mem_univ i, ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp (hq.dvd_of_dvd_pow hi)).symm⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨hp i, (dvd_pow_self _ (by have := hk i; omega)).trans
      (dvd_prod_of_mem (fun i => p i ^ k i) (mem_univ i)),
      prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero⟩

/-- Atom `grp.foundations.totient-multiplicative.proof-inclusion-exclusion`.
The alternating sum over the sets of primes of `n` counts the integers divisible by none of them; this
is the product formula, and parts 1 and 2 are read off from it. -/
theorem rules_by_inclusion_exclusion.{u} : Rules.{u} := by
  have prod : ∀ (n r : ℕ) (p k : Fin r → ℕ), IsFactorisation n p k →
      phi n = ∏ i, p i ^ (k i - 1) * (p i - 1) ∧
        (phi n : ℚ) = n * ∏ i, (1 - 1 / (p i : ℚ)) := by
    intro n r p k h
    have hn : 1 ≤ n := by
      obtain ⟨-, hp, -, rfl⟩ := h
      exact prod_pos fun i _ => pow_pos (hp i).pos _
    have e : (phi n : ℚ) = n * ∏ i, (1 - 1 / (p i : ℚ)) := by
      rw [phi_eq_primeFactors hn, primeFactors_eq h, prod_image fun i _ j _ e => h.1 e]
    exact ⟨by exact_mod_cast e.trans (two_forms h).symm, e⟩
  refine rules_of_parts (fun m n hm hn h => ?_) (fun p k hp hk => ?_) prod
  · have : (phi (m * n) : ℚ) = phi m * phi n := by
      rw [phi_eq_primeFactors (Nat.mul_pos hm hn), phi_eq_primeFactors hm, phi_eq_primeFactors hn,
        Nat.Coprime.primeFactors_mul h, prod_union (Nat.Coprime.disjoint_primeFactors h),
        Nat.cast_mul]
      ring
    exact_mod_cast this
  · have := (prod (p ^ k) 1 (fun _ => p) (fun _ => k)
      ⟨Function.injective_of_subsingleton _, fun _ => hp, fun _ => hk, by simp⟩).1
    rw [Fin.prod_univ_one] at this
    exact ⟨this.trans (pow_sub_pow hk).symm, this⟩

end Arche.Lessons.GroupProofs.Foundations.TotientRules
