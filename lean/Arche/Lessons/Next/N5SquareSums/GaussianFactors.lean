import Arche.Lessons.First.W8Whole.GaussianTable
import Arche.Lessons.Next.N5SquareSums.SharedA

/-! # The number of representations by two squares, from the factors of the Gaussian integers -/

namespace Arche.Lessons.Next.N5SquareSums.GaussianFactors
open Finset Arche.Gauss First.W8Whole.GaussianTable SharedA

/-! ## Step 1: the Gaussian integers with a given norm -/

/-- The primes of `s` that are `1` modulo `4`. -/
abbrev one (s : Finset ℕ) := {p ∈ s | p % 4 = 1}
/-- The primes of `s` that are `3` modulo `4`. -/
abbrev three (s : Finset ℕ) := {p ∈ s | p % 4 = 3}

/-- A product over primes, sorted by the three kinds. -/
theorem sorted {M : Type*} [CommMonoid M] {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h2 : 2 ∈ s)
    (F : ℕ → M) : ∏ p ∈ s, F p = F 2 * (∏ q ∈ three s, F q) * ∏ p ∈ one s, F p := by
  have e : s = ({2} ∪ three s) ∪ one s := by
    ext p
    simp only [mem_union, mem_singleton, mem_filter]
    constructor
    · intro h; rcases mod_cases (hs p h) with a | a | a <;> simp [a, h]
    · rintro ((rfl | h) | h)
      exacts [h2, h.1, h.1]
  have d1 : Disjoint ({2} ∪ three s) (one s) := by
    rw [disjoint_left]; intro p; simp only [mem_union, mem_singleton, mem_filter]; omega
  have d2 : Disjoint {2} (three s) := by
    rw [disjoint_left]; intro p; simp only [mem_singleton, mem_filter]; omega
  conv_lhs => rw [e]
  rw [prod_union d1, prod_union d2, prod_singleton]

/-- The product of a unit and members of the list, with exponents. -/
noncomputable def build (π : ℕ → G) (s : Finset ℕ) (u : G) (c : ℕ) (f g h : ℕ → ℕ) : G :=
  u * (1 + i) ^ c * (∏ q ∈ three s, (q : G) ^ f q) *
    ∏ p ∈ one s, (π p ^ g p * star (π p) ^ h p)

theorem bump {M : Type*} [CommMonoid M] {s : Finset ℕ} {q : ℕ} (hq : q ∈ s) (F : ℕ → M)
    (f : ℕ → ℕ) : ∏ x ∈ s, F x ^ (f x + if x = q then 1 else 0) = F q * ∏ x ∈ s, F x ^ f x := by
  simp_rw [pow_add]
  rw [prod_mul_distrib, mul_comm]
  congr 1
  rw [prod_eq_single q (fun b _ h => by simp [h]) (fun h => absurd hq h)]
  simp

theorem normProd (s : Finset ℕ) (F : ℕ → G) : N (∏ x ∈ s, F x) = ∏ x ∈ s, N (F x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N]
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, normMul, ih]

theorem normPow (z : G) (k : ℕ) : N (z ^ k) = N z ^ k := by
  induction k with
  | zero => simp [N]
  | succ k ih => rw [pow_succ, normMul, ih, pow_succ]

theorem norm_star (z : G) : N (star z) = N z := by simp [normFormula]

section
variable {π : ℕ → G} (hπ : Choice π)
include hπ

/-- Every Gaussian integer other than `0` is a unit times a product of members of the list. -/
theorem factors {s : Finset ℕ} (z : G) (hz : z ≠ 0) (hs : ∀ p : ℕ, p.Prime → p ∣ N z → p ∈ s) :
    ∃ u c f g h, IsUnit u ∧ z = build π s u c f g h := by
  classical
  let _ : UniqueFactorizationMonoid G := Arche.QuadraticNorm.unique
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hz
  | h₂ u hu => exact ⟨u, 0, 0, 0, 0, hu, by simp [build]⟩
  | h₃ w ρ hw hρ ih =>
    obtain ⟨u, c, f, g, h, hu, e⟩ := ih hw fun p hp d => hs p hp (by
      rw [normMul]; exact d.mul_left _)
    obtain ⟨z, ⟨hl, a⟩, -⟩ := step4 hπ hρ
    obtain ⟨ε, rfl⟩ := a.symm
    -- the prime number below `z` divides the norm
    have mem {p : ℕ} (hp : p.Prime) (d : p ∣ N z) : p ∈ s :=
      hs p hp (by rw [normMul, normMul]; exact (d.mul_right _).mul_right _)
    have hu' := ε.isUnit.mul hu
    rcases hl with rfl | ⟨q, hq, h3, rfl⟩ | ⟨p, hp, h1, rfl | rfl⟩
    · refine ⟨_, c + 1, f, g, h, hu', ?_⟩
      rw [e]; unfold build; rw [pow_succ]; ring
    · refine ⟨_, c, fun x => f x + if x = q then 1 else 0, g, h, hu', ?_⟩
      have m : q ∈ three s := mem_filter.mpr
        ⟨mem hq (by rw [normCast]; exact dvd_pow_self _ two_ne_zero), h3⟩
      rw [e]; unfold build; rw [bump m fun x => (x : G)]; ring
    · refine ⟨_, c, f, fun x => g x + if x = p then 1 else 0, h, hu', ?_⟩
      have m : p ∈ one s := mem_filter.mpr
        ⟨mem hp (by rw [norm_of_factor (hπ p hp h1).2]), h1⟩
      rw [e]; unfold build
      rw [prod_mul_distrib, prod_mul_distrib, bump m π]; ring
    · refine ⟨_, c, f, g, fun x => h x + if x = p then 1 else 0, hu', ?_⟩
      have m : p ∈ one s := mem_filter.mpr
        ⟨mem hp (by rw [norm_star, norm_of_factor (hπ p hp h1).2]), h1⟩
      rw [e]; unfold build
      rw [prod_mul_distrib, prod_mul_distrib, bump m fun x => star (π x)]; ring

/-- The norm of such a product. -/
theorem norm_build {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h2 : 2 ∈ s) {u : G} (hu : IsUnit u)
    (c : ℕ) (f g h : ℕ → ℕ) : N (build π s u c f g h) =
      ∏ p ∈ s, p ^ (if p = 2 then c else if p % 4 = 3 then 2 * f p else g p + h p) := by
  rw [sorted hs h2]
  unfold build
  rw [normMul, normMul, normMul, normPow, normProd, normProd, unit.mpr hu, step3.2.2.1, one_mul]
  congr 1
  · congr 1
    refine prod_congr rfl fun q hq => ?_
    have := (mem_filter.mp hq).2
    rw [ite_eq_right (by omega), ite_eq_left this, normPow, normCast, ← pow_mul]
  · refine prod_congr rfl fun p hp => ?_
    have h1 := (mem_filter.mp hp).2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), normMul, normPow, normPow, norm_star,
      norm_of_factor (hπ p (hs p (mem_filter.mp hp).1) h1).2, pow_add]

/-- One way only: the number of factors `π_p` can be read off. -/
theorem read_off {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {u : G} (hu : IsUnit u)
    (c : ℕ) (f g h : ℕ → ℕ) {p : ℕ} (hp : p ∈ one s) :
    emultiplicity (π p) (build π s u c f g h) = g p := by
  classical
  obtain ⟨ps, p1⟩ := mem_filter.mp hp
  have pp := hs p ps
  obtain ⟨prime, e⟩ := hπ p pp p1
  have above : π p ∣ (p : G) := e ▸ dvd_mul_right _ _
  -- `π_p` divides no other prime number
  have only {q : ℕ} (hq : q.Prime) (d : π p ∣ (q : G)) : q = p :=
    (onePrime prime).unique ⟨hq, d⟩ ⟨pp, above⟩
  have none {z : G} (nd : ¬ π p ∣ z) (k : ℕ) : emultiplicity (π p) (z ^ k) = 0 :=
    emultiplicity_eq_zero.mpr fun d => nd (prime.dvd_of_dvd_pow d)
  unfold build
  rw [emultiplicity_mul prime, emultiplicity_mul prime, emultiplicity_mul prime,
    Finset.emultiplicity_prod prime, Finset.emultiplicity_prod prime,
    emultiplicity_eq_zero.mpr fun d => prime.not_isUnit (isUnit_of_dvd_unit d hu),
    none (fun d => by
      have := only Nat.prime_two (d.trans ⟨1 - i, by decide⟩)
      omega),
    sum_eq_zero fun q hq => none (fun d => by
      have := only (hs q (mem_filter.mp hq).1) d
      have := (mem_filter.mp hq).2
      omega) _,
    sum_eq_single p]
  · rw [emultiplicity_mul prime, none (fun d => not_associated pp p1 prime (norm_of_factor e)
      (prime.associated_of_dvd (star_prime prime) d)),
      emultiplicity_pow_self prime.ne_zero prime.not_isUnit]
    simp
  · intro q hq ne
    obtain ⟨qs, q1⟩ := mem_filter.mp hq
    have eq := (hπ q (hs q qs) q1).2
    rw [emultiplicity_mul prime, none (fun d => ne (only (hs q qs) (d.trans (eq ▸ dvd_mul_right _ _)))),
      none (fun d => ne (only (hs q qs) (d.trans (eq ▸ dvd_mul_left _ _)))), add_zero]
  · exact fun n => absurd hp n

end

/-- There are four units. -/
theorem units : Nat.card Gˣ = 4 := by
  have e : Set.range (Units.val : Gˣ → G) = (({1, -1, i, -i} : Finset G) : Set G) := by
    ext z
    have := associated_iff 1 z
    rw [associated_one_iff_isUnit.symm.trans ⟨Associated.symm, Associated.symm⟩ |>.symm] at this
    simp only [mul_one] at this
    simpa [IsUnit] using this
  rw [Nat.card_congr (Equiv.ofInjective Units.val Units.val_injective), e, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  decide

/-- The primes of `n`, with `2`. -/
theorem prime_power_product {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ insert 2 n.primeFactors, p ^ n.factorization p = n := by
  rw [← prod_subset (subset_insert 2 n.primeFactors) fun p _ h => by
    rw [Finsupp.notMem_support_iff.mp (by simpa using h), pow_zero]]
  exact Nat.prod_factorization_pow_eq_self hn

/-- The exponents of a product of prime powers. -/
theorem exponents {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (E : ℕ → ℕ) {q : ℕ} (hq : q ∈ s) :
    (∏ p ∈ s, p ^ E p).factorization q = E q := by
  rw [Nat.factorization_prod_apply fun p hp => pow_ne_zero _ (hs p hp).ne_zero,
    sum_eq_single q (fun p hp ne => by
      rw [(hs p hp).factorization_pow, Finsupp.single_eq_of_ne' ne])
      (fun h => absurd hq h), (hs q hq).factorization_pow, Finsupp.single_eq_same]

/-- Step 1. The Gaussian integers with the norm `n`. -/
theorem step1 (n : ℕ) (hn : n ≠ 0) : Nat.card {z : G // N z = n} =
    if ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q) then
      4 * ∏ p ∈ one n.primeFactors, (n.factorization p + 1) else 0 := by
  classical
  choose! π hπ' using fun p (hp : p.Prime) (h : p % 4 = 1) => step2 hp h
  have hπ : Choice π := fun p hp h => ⟨(hπ' p hp h).1, (hπ' p hp h).2.1⟩
  set s := insert 2 n.primeFactors with hsdef
  have hs : ∀ p ∈ s, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    exacts [Nat.prime_two, Nat.prime_of_mem_primeFactors h]
  have h2 : 2 ∈ s := mem_insert_self _ _
  have o : one s = one n.primeFactors := by rw [one, hsdef, filter_insert, ite_eq_right (by norm_num)]
  have t : three s = three n.primeFactors := by
    rw [three, hsdef, filter_insert, ite_eq_right (by norm_num)]
  -- the exponents of a factorisation of `z`
  have shape (z : G) (hz : N z = n) : ∃ u g, IsUnit u ∧
      (∀ q ∈ three s, Even (n.factorization q)) ∧ (∀ p ∈ one s, g p ≤ n.factorization p) ∧
      z = build π s u (n.factorization 2) (fun q => n.factorization q / 2) g
        (fun p => n.factorization p - g p) := by
    have z0 : z ≠ 0 := by rintro rfl; exact hn (by rw [← hz]; decide)
    obtain ⟨u, c, f, g, h, hu, e⟩ := factors hπ (s := s) z z0 fun p hp d =>
      mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hz ▸ d, hn⟩)
    have E {p : ℕ} (hp : p ∈ s) : n.factorization p =
        if p = 2 then c else if p % 4 = 3 then 2 * f p else g p + h p := by
      conv_lhs => rw [← hz, e, norm_build hπ hs h2 hu]
      exact exponents hs _ hp
    have E3 {q : ℕ} (hq : q ∈ three s) : n.factorization q = 2 * f q := by
      have a := (mem_filter.mp hq).2
      rw [E (mem_filter.mp hq).1, ite_eq_right (by omega), ite_eq_left a]
    have E1 {p : ℕ} (hp : p ∈ one s) : n.factorization p = g p + h p := by
      have a := (mem_filter.mp hp).2
      rw [E (mem_filter.mp hp).1, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨u, g, hu, fun q hq => by rw [E3 hq]; exact even_two_mul _,
      fun p hp => by rw [E1 hp]; omega, ?_⟩
    rw [e, E h2, ite_eq_left rfl]
    unfold build
    congr 1
    · congr 1
      exact prod_congr rfl fun q hq => by
        dsimp only; rw [E3 hq, Nat.mul_div_cancel_left _ two_pos]
    · exact prod_congr rfl fun p hp => by
        dsimp only; rw [E1 hp, Nat.add_sub_cancel_left]
  by_cases even : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q)
  · rw [ite_eq_left even]
    -- a unit, and for each `p` a number from `0` to `a_p`
    let ext' (e : (p : one s) → Fin (n.factorization p + 1)) (p : ℕ) : ℕ :=
      if h : p ∈ one s then e ⟨p, h⟩ else 0
    have ext_le (e) (p : ℕ) (hp : p ∈ one s) : ext' e p ≤ n.factorization p := by
      simp only [ext', hp, dite_true]; exact Nat.le_of_lt_succ (e ⟨p, hp⟩).isLt
    let Φ (a : Gˣ × ((p : one s) → Fin (n.factorization p + 1))) : G :=
      build π s a.1 (n.factorization 2) (fun q => n.factorization q / 2) (ext' a.2)
        (fun p => n.factorization p - ext' a.2 p)
    have norm (a) : N (Φ a) = n := by
      simp only [Φ]
      rw [norm_build hπ hs h2 a.1.isUnit]
      conv_rhs => rw [← prime_power_product hn]
      refine prod_congr rfl fun p hp => ?_
      congr 1
      split_ifs with a1 a2
      · rw [a1]
      · have m : p ∈ n.primeFactors := (mem_insert.mp hp).resolve_left a1
        exact Nat.two_mul_div_two_of_even (even p m a2)
      · have m : p ∈ one s := mem_filter.mpr
          ⟨hp, ((mod_cases (hs p hp)).resolve_left a1).resolve_left a2⟩
        exact Nat.add_sub_cancel' (ext_le _ p m)
    have bij : Function.Bijective fun a => (⟨Φ a, norm a⟩ : {z : G // N z = n}) := by
      constructor
      · rintro ⟨u, e⟩ ⟨u', e'⟩ h
        have h : Φ (u, e) = Φ (u', e') := congrArg Subtype.val h
        obtain rfl : e = e' := by
          funext ⟨p, hp⟩
          have a := read_off hπ hs u.isUnit (n.factorization 2) (fun q => n.factorization q / 2)
            (ext' e) (fun p => n.factorization p - ext' e p) hp
          have b := read_off hπ hs u'.isUnit (n.factorization 2) (fun q => n.factorization q / 2)
            (ext' e') (fun p => n.factorization p - ext' e' p) hp
          have c := a.symm.trans ((congrArg (emultiplicity (π p)) h).trans b)
          have c : ext' e p = ext' e' p := by exact_mod_cast c
          simp only [ext', hp, dite_true] at c
          exact Fin.ext c
        have nz : Φ (1, e) ≠ 0 := by
          intro z; have := norm (1, e); rw [z] at this; exact hn (by rw [← this]; decide)
        have pull (u : Gˣ) : Φ (u, e) = u * Φ (1, e) := by simp only [Φ, build, Units.val_one]; ring
        rw [pull, pull u'] at h
        rw [Units.ext (mul_right_cancel₀ nz h)]
      · rintro ⟨z, hz⟩
        obtain ⟨u, g, hu, -, le, e⟩ := shape z hz
        refine ⟨(hu.unit, fun p => ⟨g p, Nat.lt_succ_of_le (le p p.2)⟩), Subtype.ext ?_⟩
        refine Eq.trans ?_ e.symm
        simp only [Φ, build, IsUnit.unit_spec]
        congr 1
        exact prod_congr rfl fun p hp => by simp only [ext', hp, dite_true]
    rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_prod, units, Nat.card_pi]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [prod_coe_sort (one s) fun p => n.factorization p + 1, o]
  · rw [ite_eq_right even]
    have : IsEmpty {z : G // N z = n} := ⟨fun ⟨z, hz⟩ => even fun q hq h => by
      obtain ⟨-, -, -, ev, -⟩ := shape z hz
      exact ev q (mem_filter.mpr ⟨mem_insert_of_mem hq, h⟩)⟩
    exact Nat.card_of_isEmpty

/-! ## Step 2: the divisors with signs -/

/-- The sign of a divisor. -/
def χ (d : ℕ) : ℤ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

theorem χ_mul (d e : ℕ) : χ (d * e) = χ d * χ e := by
  have a : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have b : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold χ
  rw [Nat.mul_mod]
  interval_cases d % 4 <;> interval_cases e % 4 <;> simp

theorem χ_pow (d k : ℕ) : χ (d ^ k) = χ d ^ k := by
  induction k with
  | zero => simp [χ]
  | succ k ih => rw [pow_succ, χ_mul, ih, pow_succ]

/-- The sum of the signs of the divisors. -/
def D (n : ℕ) : ℤ := ∑ d ∈ n.divisors, χ d

/-- A divisor of a product of coprime numbers is a product of one divisor of each. -/
theorem D_mul {m n : ℕ} (h : m.Coprime n) : D (m * n) = D m * D n := by
  unfold D
  rw [Nat.divisors_mul, mul_def, sum_image fun x hx y hy e =>
    h.mul_injOn_divisors (mem_coe.mp hx) (mem_coe.mp hy) e, sum_mul_sum, ← sum_product']
  exact sum_congr rfl fun d _ => χ_mul _ _

/-- The sum for a power of a prime number. -/
theorem D_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : D (p ^ k) = ∑ j ∈ range (k + 1), χ p ^ j := by
  unfold D
  rw [Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun j _ => χ_pow p j

theorem alternating_ones (k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases h : Even k
    · rw [ite_eq_left h, ite_eq_right (by rw [Nat.even_add_one]; exact not_not.mpr h),
        (h.add_one).neg_one_pow]; norm_num
    · rw [ite_eq_right h, ite_eq_left (Nat.even_add_one.mpr h),
        (Nat.even_add_one.mpr h).neg_one_pow]; norm_num

/-- Step 2. -/
theorem signs (n : ℕ) (hn : n ≠ 0) : D n =
    if ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (n.factorization q) then
      ((∏ p ∈ one n.primeFactors, (n.factorization p + 1) : ℕ) : ℤ) else 0 := by
  have mult : D n = ∏ p ∈ n.primeFactors, D (p ^ n.factorization p) :=
    Nat.multiplicative_factorization D (fun _ _ => D_mul) (by simp [D, χ]) hn
  have value (p : ℕ) (hp : p.Prime) (k : ℕ) : D (p ^ k) =
      if p % 4 = 1 then (k : ℤ) + 1 else if p % 4 = 3 then (if Even k then 1 else 0) else 1 := by
    rw [D_pow hp]
    unfold χ
    split_ifs with a b c
    · simp
    · rw [alternating_ones, ite_eq_left c]
    · rw [alternating_ones, ite_eq_right c]
    · rw [sum_range_succ', sum_eq_zero fun j _ => by simp]; simp
  rw [mult, prod_congr rfl fun p hp => value p (Nat.prime_of_mem_primeFactors hp) _]
  split_ifs with even
  · rw [prod_filter]
    push_cast
    refine prod_congr rfl fun p hp => ?_
    split_ifs with a b c
    · rfl
    · rfl
    · exact absurd (even p hp b) c
    · rfl
  · push Not at even
    obtain ⟨q, hq, h3, odd⟩ := even
    refine prod_eq_zero hq ?_
    rw [ite_eq_right (by omega), ite_eq_left h3, ite_eq_right (Nat.not_even_iff_odd.mpr odd)]

/-- nt.q-series.two-squares.proof-by-gaussian-factors. The number of the pairs of integers with
`x² + y² = n` is `4 (d₁(n) - d₃(n))`. -/
theorem two_squares (n : ℕ) (hn : 1 ≤ n) :
    Finite {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = n} ∧
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = n} : ℤ) =
      4 * ((#{d ∈ n.divisors | d % 4 = 1} : ℤ) - #{d ∈ n.divisors | d % 4 = 3}) := by
  -- the pairs are the Gaussian integers with the norm `n`
  let pairs : {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = n} ≃ {z : G // N z = n} :=
    { toFun := fun p => ⟨⟨p.1.1, p.1.2⟩, by
        have := p.2; zify; rw [normFormula]; push_cast; simpa using this⟩
      invFun := fun z => ⟨(z.1.re, z.1.im), by
        have := z.2; zify at this; rw [normFormula] at this; push_cast at this; simpa using this⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor
  · refine Set.Finite.to_subtype (s := {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = n})
      (((Set.finite_Icc (-n : ℤ) n).prod (Set.finite_Icc (-n : ℤ) n)).subset fun p hp => ?_)
    have hp : p.1 ^ 2 + p.2 ^ 2 = n := hp
    have a := Int.le_self_sq p.1
    have b := Int.le_self_sq (-p.1)
    have c := Int.le_self_sq p.2
    have d := Int.le_self_sq (-p.2)
    rw [neg_sq] at b d
    have := sq_nonneg p.1
    have := sq_nonneg p.2
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · -- Step 3
    have e := signs n (by omega)
    unfold D χ at e
    rw [sum_signs fun d a b => by omega] at e
    rw [Nat.card_congr pairs, step1 n (by omega), e]
    split_ifs
    · push_cast; ring
    · simp

end Arche.Lessons.Next.N5SquareSums.GaussianFactors
