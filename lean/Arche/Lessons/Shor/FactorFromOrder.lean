import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# From the order of a number to a factor

`ana.quantum.factor-from-order.proof`. The numbers in `{1, …, n}` without a common prime divisor
with `n` are represented by the units of `ZMod n`, and the uniform distribution on them by counting
units. The exponent of `2` in a number `r` is `r.factorization 2`. The splitting of `ZMod n` into
the rings `ZMod q` for the prime powers `q` of `n` (`ring.crt.family-product`) is Mathlib's
`ZMod.prodEquivPi`; that the units modulo a power of an odd prime form a cyclic group
(`grp.homs.primitive-root-lifts-to-odd-prime-powers`) is Mathlib's `ZMod.isCyclic_units_of_prime_pow`.
-/

open Finset

namespace Arche.Lessons.Shor.FactorFromOrder

/-! ### Step 1: part (a) -/

/-- Step 1, part (a): let `a` be an integer prime to `n ≥ 1` whose order `r` modulo `n` is even
with `a ^ (r/2) ≢ -1`. Then `gcd (a ^ (r/2) - 1, n)` is a divisor of `n` different from `1` and `n`. -/
theorem part_a (n : ℕ) [NeZero n] (a : ℤ) (ha : IsUnit (a : ZMod n))
    (heven : Even (orderOf (a : ZMod n)))
    (hneg : (a : ZMod n) ^ (orderOf (a : ZMod n) / 2) ≠ -1) :
    let g := Int.gcd (a ^ (orderOf (a : ZMod n) / 2) - 1) n
    g ∣ n ∧ g ≠ 1 ∧ g ≠ n := by
  intro g
  set r := orderOf (a : ZMod n) with hr
  set c := a ^ (r / 2) with hc
  have hrpos : 0 < r := by
    have : IsOfFinOrder (a : ZMod n) := ha.isOfFinOrder
    exact this.orderOf_pos
  have hr2 : r / 2 * 2 = r := Nat.div_mul_cancel heven.two_dvd
  -- `n` divides `c² - 1 = (c - 1)(c + 1)`
  have hsq : ((c : ℤ) : ZMod n) ^ 2 = 1 := by
    rw [hc]; push_cast; rw [← pow_mul, hr2, hr, pow_orderOf_eq_one]
  have hdvd : (n : ℤ) ∣ (c - 1) * (c + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    linear_combination hsq
  -- `n` does not divide `c - 1`, as `r` is the order
  have hndvd : ¬ (n : ℤ) ∣ c - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    intro h
    have : (a : ZMod n) ^ (r / 2) = 1 := by rw [hc] at h; push_cast at h; linear_combination h
    exact pow_ne_one_of_lt_orderOf (by omega) (by omega) this
  refine ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), ?_, ?_⟩
  · -- if `g = 1`, then `n` would divide `c + 1`
    intro hg
    have hcop : IsCoprime (n : ℤ) (c - 1) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hg
    have h1 : (n : ℤ) ∣ c + 1 := hcop.dvd_of_dvd_mul_left hdvd
    apply hneg
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    rw [hc] at h1; push_cast at h1; linear_combination h1
  · intro hg
    apply hndvd
    have : (g : ℤ) ∣ c - 1 := Int.gcd_dvd_left _ _
    rwa [hg] at this

/-! ### Step 2: bad numbers have equal powers of two in their orders -/

/-- If `d ∣ r`, `2 ∣ r` and `d ∤ r / 2`, then `d` and `r` have the same exponent of `2`. -/
lemma two_exp_eq {d r : ℕ} (hr : r ≠ 0) (h2 : 2 ∣ r) (hd : d ∣ r) (hnd : ¬ d ∣ r / 2) :
    d.factorization 2 = r.factorization 2 := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hr (zero_dvd_iff.mp hd)
  have hle := (Nat.factorization_le_iff_dvd hd0 hr).mpr hd
  refine le_antisymm (hle 2) ?_
  by_contra hlt
  push Not at hlt
  apply hnd
  have hr2 : r / 2 ≠ 0 := by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr) h2; omega
  rw [← Nat.factorization_le_iff_dvd hd0 hr2, Nat.factorization_div h2]
  intro p
  rw [Nat.prime_two.factorization]
  simp only [Finsupp.coe_tsub, Pi.sub_apply]
  by_cases hp : p = 2
  · subst hp; simp only [Finsupp.single_eq_same]; omega
  · simp only [Finsupp.single_apply, hp, ite_false, Nat.sub_zero]; exact hle p


/-! ### Step 3: orders in one cyclic group -/

/-- Step 3, for a cyclic group of even order `2^u m`: write `a = w ^ j` with a generator `w` and
`0 ≤ j < 2^u m`. For odd `j` the exponent of `2` in the order of `a` is `u`, for even `j` it is
less. So each value `t` of the exponent is taken by at most half of the elements. -/
lemma step3_cyclic {U : Type*} [Group U] [Fintype U] [IsCyclic U] (heven : Even (Fintype.card U))
    (t : ℕ) : 2 * #(univ.filter fun x : U => (orderOf x).factorization 2 = t) ≤ Fintype.card U := by
  classical
  obtain ⟨w, hw⟩ := IsCyclic.exists_generator (α := U)
  set M := Fintype.card U with hM
  have hord : orderOf w = M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hw, Nat.card_eq_fintype_card]
  have hM0 : 0 < M := Fintype.card_pos
  have hu : 1 ≤ M.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hM0.ne').mp heven.two_dvd
  -- every element is `w ^ j` with `j < M`, and `j ↦ w ^ j` is injective there
  have himage : univ.filter (fun x : U => (orderOf x).factorization 2 = t) =
      ((range M).filter fun j => (orderOf (w ^ j)).factorization 2 = t).image (w ^ ·) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hx
      have := (mem_zpowers_iff_mem_range_orderOf (x := w) (y := x)).mp (hw x)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp this
      exact ⟨j, ⟨by simpa [hord] using hj, hx⟩, rfl⟩
    · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj
  have hcard : #(univ.filter fun x : U => (orderOf x).factorization 2 = t) =
      #((range M).filter fun j => (orderOf (w ^ j)).factorization 2 = t) := by
    rw [himage, card_image_of_injOn]
    intro i hi j hj hij
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
    exact pow_injOn_Iio_orderOf (by simpa [hord] using hi.1) (by simpa [hord] using hj.1) hij
  -- the exponent of `2` in the order of `w ^ j`
  have hexp : ∀ j, (orderOf (w ^ j)).factorization 2 = M.factorization 2 ↔ ¬ 2 ∣ j := by
    intro j
    rw [orderOf_pow, hord, Nat.factorization_div (Nat.gcd_dvd_left M j)]
    simp only [Finsupp.coe_tsub, Pi.sub_apply]
    have hg0 : M.gcd j ≠ 0 := (Nat.gcd_pos_of_pos_left _ hM0).ne'
    constructor
    · intro h h2
      have : 1 ≤ (M.gcd j).factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hg0).mp
          (Nat.dvd_gcd heven.two_dvd h2)
      omega
    · intro h
      have : (M.gcd j).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h2 => h (h2.trans (Nat.gcd_dvd_right M j))
      omega
  have hodd : #((range M).filter fun j => 2 ∣ j + 1) = M / 2 := Nat.card_multiples M 2
  have hevn : #((range M).filter fun j => 2 ∣ j) = M / 2 := by
    have := card_filter_add_card_filter_not (s := range M) (fun j => 2 ∣ j + 1)
    rw [hodd, card_range] at this
    have hc : (range M).filter (fun j => ¬ 2 ∣ j + 1) = (range M).filter (fun j => 2 ∣ j) := by
      ext j; simp only [mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hc] at this; obtain ⟨k, hk⟩ := heven; omega
  rw [hcard]
  by_cases ht : t = M.factorization 2
  · -- only odd `j`
    have : (range M).filter (fun j => (orderOf (w ^ j)).factorization 2 = t) ⊆
        (range M).filter fun j => 2 ∣ j + 1 := by
      intro j hj; simp only [mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have := (hexp j).mp (ht ▸ hj.2); omega
    have := card_le_card this; rw [hodd] at this; omega
  · -- only even `j`
    have : (range M).filter (fun j => (orderOf (w ^ j)).factorization 2 = t) ⊆
        (range M).filter fun j => 2 ∣ j := by
      intro j hj; simp only [mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      by_contra h2; exact ht (hj.2 ▸ (hexp j).mpr h2)
    have := card_le_card this; rw [hevn] at this; omega

/-- Step 3: for a power `q = p ^ e` of an odd prime, `e ≥ 1`, and each `t`, at most half of the
units modulo `q` have the exponent `t` of `2` in their order. -/
lemma step3 {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (t : ℕ) :
    2 * #(univ.filter fun x : (ZMod (p ^ e))ˣ => (orderOf x).factorization 2 = t) ≤
      Fintype.card (ZMod (p ^ e))ˣ := by
  have := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  refine step3_cyclic ?_ t
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]
  have : Even (p - 1) := Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one
  exact this.mul_left _


/-! ### The prime powers of `n` -/

section CRT

variable (n : ℕ)

/-- The prime power `q_p = p ^ (exponent of p in n)` for a prime divisor `p` of `n`. -/
def q (p : n.primeFactors) : ℕ := (p : ℕ) ^ n.factorization p

lemma prod_q (hn : n ≠ 0) : n = ∏ p : n.primeFactors, q n p :=
  Nat.prod_primeFactors_coe_pow_factorization hn

lemma q_coprime : Pairwise (Function.onFun Nat.Coprime (q n)) := by
  intro p p' hpp'
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors p.2)
    (Nat.prime_of_mem_primeFactors p'.2) (fun h => hpp' (Subtype.ext h))

instance (p : n.primeFactors) : NeZero (q n p) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩

/-- The units modulo `n` are the families of units modulo the prime powers `q_p`
(`ring.crt.family-product`). -/
noncomputable def φ (hn : n ≠ 0) : (ZMod n)ˣ ≃* ((p : n.primeFactors) → (ZMod (q n p))ˣ) :=
  (Units.mapEquiv ((ZMod.ringEquivCongr (prod_q n hn)).trans
    (ZMod.prodEquivPi (q n) (q_coprime n))).toMulEquiv).trans MulEquiv.piUnits

lemma φ_neg_one (hn : n ≠ 0) (p : n.primeFactors) : φ n hn (-1) p = -1 := by
  ext
  simp [φ, MulEquiv.piUnits, Units.mapEquiv]

lemma two_lt_q (hodd : Odd n) (p : n.primeFactors) : 2 < q n p := by
  have hp := Nat.prime_of_mem_primeFactors p.2
  have hp2 : (p : ℕ) ≠ 2 := by
    rintro h
    have := Nat.dvd_of_mem_primeFactors p.2
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  have he : 1 ≤ n.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization hp (Nat.ne_of_gt hodd.pos)).mp
      (Nat.dvd_of_mem_primeFactors p.2)
  have h3 : 3 ≤ (p : ℕ) := by have := hp.two_le; omega
  calc 2 < (p : ℕ) := by omega
    _ = (p : ℕ) ^ 1 := (pow_one _).symm
    _ ≤ q n p := Nat.pow_le_pow_right hp.pos he

end CRT

/-- The condition of part (a): the order `r` of `a` is even and `a ^ (r/2) ≠ -1`. -/
def Good {n : ℕ} (a : (ZMod n)ˣ) : Prop := Even (orderOf a) ∧ a ^ (orderOf a / 2) ≠ -1

noncomputable instance {n : ℕ} : DecidablePred (Good (n := n)) := fun a => by unfold Good; infer_instance

/-- Step 2: if `a` does not satisfy the condition of part (a), then the exponent of `2` in the
order `r_p` of `a` modulo each prime power `q_p` of `n` is that of the order `r` of `a` modulo
`n`; so all these exponents are equal. -/
lemma step2 {n : ℕ} (hodd : Odd n) (a : (ZMod n)ˣ) (hbad : ¬ Good a) (p : n.primeFactors) :
    (orderOf (φ n (Nat.ne_of_gt hodd.pos) a p)).factorization 2 = (orderOf a).factorization 2 := by
  have hn := Nat.ne_of_gt hodd.pos
  have : NeZero n := ⟨hn⟩
  set r := orderOf a
  have hr0 : r ≠ 0 := (orderOf_pos a).ne'
  -- `r_p` divides `r`
  have hdvd : orderOf (φ n hn a p) ∣ r := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← Pi.pow_apply, ← map_pow, pow_orderOf_eq_one, map_one, Pi.one_apply]
  by_cases hr : Even r
  · -- `a ^ (r/2) = -1`, which is not `1` modulo `q_p > 2`
    have hneg : a ^ (r / 2) = -1 := by
      by_contra h; exact hbad ⟨hr, h⟩
    have hnd : ¬ orderOf (φ n hn a p) ∣ r / 2 := by
      intro h
      have h1 := orderOf_dvd_iff_pow_eq_one.mp h
      rw [← Pi.pow_apply, ← map_pow, hneg, φ_neg_one] at h1
      have : Fact (2 < q n p) := ⟨two_lt_q n hodd p⟩
      exact ZMod.neg_one_ne_one (congrArg Units.val h1)
    exact two_exp_eq hr0 hr.two_dvd hdvd hnd
  · -- `r` is odd, and so is `r_p`
    have h2 : ¬ 2 ∣ r := fun h => hr (even_iff_two_dvd.mpr h)
    rw [Nat.factorization_eq_zero_of_not_dvd h2,
      Nat.factorization_eq_zero_of_not_dvd fun h => h2 (h.trans hdvd)]


/-! ### Step 4: the probability -/

/-- Step 4, the count: if `n` is odd with `k` prime divisors, at most a fraction `1 / 2 ^ (k - 1)`
of the units modulo `n` fail the condition of part (a). By the splitting into prime powers the
residues modulo the `q_p` are independent; given the exponent `t` for one prime `p₀`, each of the
others has the exponent `t` for at most half of its units (step 3). -/
lemma step4 {n : ℕ} [NeZero n] (hodd : Odd n) (hk : 1 ≤ n.primeFactors.card) :
    2 ^ (n.primeFactors.card - 1) * #(univ.filter fun a : (ZMod n)ˣ => ¬ Good a) ≤
      Fintype.card (ZMod n)ˣ := by
  classical
  have hn := Nat.ne_of_gt hodd.pos
  set k := n.primeFactors.card
  obtain ⟨p₀⟩ : Nonempty n.primeFactors :=
    ⟨⟨_, (Finset.card_pos.mp (by omega : 0 < n.primeFactors.card)).choose_spec⟩⟩
  let U := fun p : n.primeFactors => (ZMod (q n p))ˣ
  let T := fun (p : n.primeFactors) (y : U p) => (orderOf y).factorization 2
  let S := fun (p : n.primeFactors) (t : ℕ) => univ.filter fun y : U p => T p y = t
  let Q := fun x : (∀ p, U p) => ∀ p, T p (x p) = T p₀ (x p₀)
  -- step 2: a bad `a` has equal exponents
  have hsub : #(univ.filter fun a : (ZMod n)ˣ => ¬ Good a) ≤ #(univ.filter Q) := by
    calc _ ≤ #(univ.filter fun a : (ZMod n)ˣ => Q (φ n hn a)) := by
          apply card_le_card; intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          intro p; simp only [T]; rw [step2 hodd a ha p, step2 hodd a ha p₀]
      _ = #(univ.filter Q) := by
          refine card_bij (fun a _ => φ n hn a) (by simp) (fun a _ b _ h => (φ n hn).injective h) ?_
          intro x hx; exact ⟨(φ n hn).symm x, by simpa using hx, by simp⟩
  -- sort by the exponent `t` of `p₀`
  have hfib : #(univ.filter Q) = ∑ t ∈ univ.image (T p₀), #(Fintype.piFinset fun p => S p t) := by
    rw [card_eq_sum_card_fiberwise (f := fun x => T p₀ (x p₀)) (t := univ.image (T p₀))
      (fun x _ => mem_image_of_mem _ (mem_univ _))]
    refine sum_congr rfl fun t _ => congrArg card ?_
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S, Q]
    constructor
    · rintro ⟨h, rfl⟩; exact h
    · intro h; exact ⟨fun p => (h p).trans (h p₀).symm, h p₀⟩
  -- step 3 for the other primes
  have hhalf : ∀ t, 2 ^ (k - 1) * ∏ p ∈ univ.erase p₀, #(S p t) ≤
      ∏ p ∈ univ.erase p₀, Fintype.card (U p) := by
    intro t
    have hc : (univ.erase p₀).card = k - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
    rw [← hc, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod fun p _ => ?_
    have hp := Nat.prime_of_mem_primeFactors p.2
    have hp2 : (p : ℕ) ≠ 2 := by
      have := two_lt_q n hodd p
      intro h
      have hd := Nat.dvd_of_mem_primeFactors p.2
      rw [h] at hd
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
    have he : 1 ≤ n.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hp hn).mp (Nat.dvd_of_mem_primeFactors p.2)
    have : NeZero ((p : ℕ) ^ n.factorization p) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact step3 (p := p) (e := n.factorization p) hp hp2 he t
  have hU : Fintype.card (ZMod n)ˣ = ∏ p, Fintype.card (U p) := by
    rw [Fintype.card_congr (φ n hn).toEquiv, Fintype.card_pi]
  calc 2 ^ (k - 1) * #(univ.filter fun a : (ZMod n)ˣ => ¬ Good a)
      ≤ 2 ^ (k - 1) * #(univ.filter Q) := Nat.mul_le_mul_left _ hsub
    _ = ∑ t ∈ univ.image (T p₀), #(S p₀ t) * (2 ^ (k - 1) * ∏ p ∈ univ.erase p₀, #(S p t)) := by
        rw [hfib, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ p₀)]; ring
    _ ≤ ∑ t ∈ univ.image (T p₀), #(S p₀ t) * ∏ p ∈ univ.erase p₀, Fintype.card (U p) :=
        sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hhalf t)
    _ = Fintype.card (U p₀) * ∏ p ∈ univ.erase p₀, Fintype.card (U p) := by
        rw [← sum_mul]; congr 1
        exact (card_eq_sum_card_image (T p₀) univ).symm.trans card_univ
    _ = Fintype.card (ZMod n)ˣ := by rw [mul_prod_erase univ (fun p => Fintype.card (U p)) (mem_univ p₀), hU]

/-- `ana.quantum.factor-from-order.proof`: part (a) for every `n ≥ 1`, and part (b): for odd `n`
with exactly `k ≥ 2` prime divisors, the condition of part (a) holds for a fraction of at least
`1 - 1 / 2 ^ (k - 1) ≥ 1/2` of the units modulo `n`. -/
theorem certificate :
    (∀ (n : ℕ) [NeZero n] (a : ℤ), IsUnit (a : ZMod n) → Even (orderOf (a : ZMod n)) →
      (a : ZMod n) ^ (orderOf (a : ZMod n) / 2) ≠ -1 →
      let g := Int.gcd (a ^ (orderOf (a : ZMod n) / 2) - 1) n
      g ∣ n ∧ g ≠ 1 ∧ g ≠ n) ∧
    (∀ (n : ℕ) [NeZero n], Odd n → 2 ≤ n.primeFactors.card →
      let k := n.primeFactors.card
      1 - 1 / (2 : ℝ) ^ (k - 1) ≤
          (#(univ.filter fun a : (ZMod n)ˣ => Good a) : ℝ) / Fintype.card (ZMod n)ˣ ∧
        (1 / 2 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (k - 1)) := by
  refine ⟨fun n _ a ha he hn => part_a n a ha he hn, fun n _ hodd hk => ?_⟩
  intro k
  have h4 := step4 hodd (by omega)
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (ZMod n)ˣ)) Good
  rw [card_univ] at hsum
  set N := Fintype.card (ZMod n)ˣ
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hN]
    have hb : (2 : ℝ) ^ (k - 1) * #(univ.filter fun a : (ZMod n)ˣ => ¬ Good a) ≤ N := by
      exact_mod_cast h4
    have hs : (#(univ.filter fun a : (ZMod n)ˣ => Good a) : ℝ) +
        #(univ.filter fun a : (ZMod n)ˣ => ¬ Good a) = N := by exact_mod_cast hsum
    have : (#(univ.filter fun a : (ZMod n)ˣ => ¬ Good a) : ℝ) ≤ N / 2 ^ (k - 1) := by
      rw [le_div_iff₀ h2]; linarith
    calc (1 - 1 / (2 : ℝ) ^ (k - 1)) * N = N - N / 2 ^ (k - 1) := by ring
      _ ≤ _ := by linarith
  · have : (2 : ℝ) ≤ 2 ^ (k - 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith


end Arche.Lessons.Shor.FactorFromOrder
