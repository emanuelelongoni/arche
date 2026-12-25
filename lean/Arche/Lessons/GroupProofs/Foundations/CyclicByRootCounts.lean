import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Cyclic groups recognised by counting

The squeeze lemma: a finite group with at most `φ d` elements of each order `d` is cyclic. The counting
criterion for cyclic groups, by that lemma. The stronger criterion that uses only the exponents `n / p`
and the full prime powers, by assembling a generator from elements of prime power order.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CyclicByRootCounts

open Subgroup

/-- The number of elements of order `d`. -/
noncomputable def ordCount (G : Type*) [Group G] (d : ℕ) : ℕ := {x : G | orderOf x = d}.ncard

/-- The number of solutions of `x ^ d = 1`. -/
noncomputable def rootCount (G : Type*) [Group G] (d : ℕ) : ℕ := {x : G | x ^ d = 1}.ncard

/-- `grp.foundations.cyclic-by-order-counts.proof-compare-termwise-with-the-totient-sum`. The elements are
sorted by order, the sum of the class sizes and the sum of `φ d` are both `n`, and termwise inequality
forces termwise equality; at `d = n` this gives an element of order `n`. -/
theorem squeeze {G : Type*} [Group G] [Finite G]
    (h : ∀ d, d ∣ Nat.card G → ordCount G d ≤ d.totient) :
    (∀ d, d ∣ Nat.card G → ordCount G d = d.totient) ∧
      ordCount G (Nat.card G) = (Nat.card G).totient ∧ 1 ≤ (Nat.card G).totient ∧ IsCyclic G := by
  classical
  have := Fintype.ofFinite G
  have hn : 0 < Nat.card G := Nat.card_pos
  have hcount : ∀ d, ordCount G d = (Finset.univ.filter fun x : G => orderOf x = d).card := by
    intro d
    rw [ordCount, ← Set.ncard_coe_finset]
    simp
  -- sort the elements by their order
  have hsum : ∑ d ∈ (Nat.card G).divisors, ordCount G d = Nat.card G := by
    simp only [hcount]
    rw [← Finset.card_eq_sum_card_fiberwise, Finset.card_univ, Nat.card_eq_fintype_card]
    intro x _
    exact Nat.mem_divisors.2 ⟨orderOf_dvd_natCard x, hn.ne'⟩
  have hle : ∀ d ∈ (Nat.card G).divisors, ordCount G d ≤ d.totient := fun d hd =>
    h d (Nat.dvd_of_mem_divisors hd)
  have heq : ∀ d, d ∣ Nat.card G → ordCount G d = d.totient := by
    intro d₀ hd₀
    by_contra hne
    have hd : d₀ ∈ (Nat.card G).divisors := Nat.mem_divisors.2 ⟨hd₀, hn.ne'⟩
    have hlt := Finset.sum_lt_sum hle ⟨d₀, hd, lt_of_le_of_ne (hle d₀ hd) hne⟩
    rw [hsum, Nat.sum_totient] at hlt
    exact lt_irrefl _ hlt
  have hpos : 0 < (Nat.card G).totient := Nat.totient_pos.2 hn
  refine ⟨heq, heq _ dvd_rfl, hpos, ?_⟩
  have hne : {x : G | orderOf x = Nat.card G}.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    change ordCount G _ ≠ 0
    rw [heq _ dvd_rfl]
    exact hpos.ne'
  obtain ⟨x, hx⟩ := hne
  exact isCyclic_of_orderOf_eq_card x hx

/-- If `x ^ d = 1` has at most `d` solutions and `a` has order `d`, the solutions are the powers
of `a`. -/
theorem roots_eq_powers {G : Type*} [Group G] [Finite G] {d : ℕ} (h : rootCount G d ≤ d) {a : G}
    (ha : orderOf a = d) : {x : G | x ^ d = 1} = zpowers a := by
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · intro x hx
    exact orderOf_dvd_iff_pow_eq_one.1 (ha ▸ orderOf_dvd_of_mem_zpowers hx)
  · have : (zpowers a : Set G).ncard = d := by
      rw [← Nat.card_coe_set_eq]
      exact (Nat.card_zpowers a).trans ha
    rw [this]
    exact h

/-- If `x ^ d = 1` has at most `d` solutions, the number of elements of order `d` is `0` or `φ d`. -/
theorem ordCount_of_few_roots {G : Type*} [Group G] [Finite G] {d : ℕ} (h : rootCount G d ≤ d) :
    ordCount G d = 0 ∨ ordCount G d = d.totient := by
  classical
  rcases Set.eq_empty_or_nonempty {x : G | orderOf x = d} with h0 | ⟨a, ha⟩
  · left; rw [ordCount, h0, Set.ncard_empty]
  right
  have ha : orderOf a = d := ha
  have hd : 0 < d := ha ▸ orderOf_pos a
  -- the elements of order `d` are the `a ^ j` with `j < d` coprime to `d`
  have key : {x : G | orderOf x = d} =
      ((Finset.range d).filter d.Coprime).image (fun j => a ^ j) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_range, Set.mem_image]
    have hord : ∀ j, orderOf (a ^ j) = d ↔ d.Coprime j := by
      intro j
      rw [orderOf_pow, ha]
      constructor
      · intro hj
        have := Nat.div_mul_cancel (Nat.gcd_dvd_left d j)
        rw [hj] at this
        exact Nat.eq_of_mul_eq_mul_left hd (this.trans (mul_one d).symm)
      · intro hj
        rw [Nat.Coprime.gcd_eq_one hj, Nat.div_one]
    constructor
    · intro hx
      have hxa : x ∈ (zpowers a : Set G) := by
        rw [← roots_eq_powers h ha, Set.mem_ofPred_eq, ← hx, pow_orderOf_eq_one]
      obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers.2 hxa : x ∈ Submonoid.powers a)
      have hj : a ^ j = x := hj
      have hm : a ^ (j % d) = x := by rw [← ha, pow_mod_orderOf, hj]
      exact ⟨j % d, ⟨Nat.mod_lt _ hd, (hord _).1 (hm ▸ hx)⟩, hm⟩
    · rintro ⟨j, ⟨_, hj⟩, rfl⟩
      exact (hord j).2 hj
  rw [ordCount, key, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  · rfl
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact pow_injOn_Iio_orderOf (ha ▸ hi.1 : i < orderOf a) (ha ▸ hj.1 : j < orderOf a) hij

/-- In a cyclic group of order `n` exactly `gcd d n` elements satisfy `x ^ d = 1`. -/
theorem rootCount_of_generator {G : Type*} [Group G] [Finite G] {g : G} (hg : ∀ x, x ∈ zpowers g)
    (d : ℕ) : rootCount G d = d.gcd (Nat.card G) := by
  have hn : 0 < Nat.card G := Nat.card_pos
  have hgn : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  set n := Nat.card G with hndef
  obtain ⟨c, hc⟩ : d.gcd n ∣ n := Nat.gcd_dvd_right d n
  set e := d.gcd n with he
  have he0 : 0 < e := Nat.gcd_pos_of_pos_right _ hn
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hord : orderOf (g ^ c) = e := by
    rw [orderOf_pow, hgn, hc, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hc0]
  have hset : {x : G | x ^ d = 1} = (zpowers (g ^ c) : Set G) := by
    ext x
    constructor
    · intro (hx : x ^ d = 1)
      have hxe : x ^ e = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one] at hx ⊢
        exact Nat.dvd_gcd hx (orderOf_dvd_natCard x)
      obtain ⟨k, rfl⟩ := hg x
      have hxe : (g ^ k) ^ e = 1 := hxe
      rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hgn, hc] at hxe
      push_cast at hxe
      rw [mul_comm] at hxe
      obtain ⟨t, ht⟩ := Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast he0.ne') hxe
      exact ⟨t, by change (g ^ c) ^ t = g ^ k; rw [ht, zpow_mul, zpow_natCast]⟩
    · intro hx
      have : orderOf x ∣ e := hord ▸ orderOf_dvd_of_mem_zpowers hx
      exact orderOf_dvd_iff_pow_eq_one.1 (this.trans (Nat.gcd_dvd_left d n))
  rw [rootCount, hset, ← Nat.card_coe_set_eq]
  exact (Nat.card_zpowers _).trans hord

/-- `grp.foundations.cyclic-by-counting.proof-squeeze-against-the-totient-sum`. The cycle of implications
`1 → 2 → 3 → 4 → 1`; the last step bounds the number of elements of order `d` by `φ d` and applies the
squeeze lemma. -/
theorem countingCriterion {G : Type*} [Group G] [Finite G] :
    [IsCyclic G,
      ∀ d : ℕ, 1 ≤ d → rootCount G d = d.gcd (Nat.card G),
      ∀ d : ℕ, 1 ≤ d → rootCount G d ≤ d,
      ∀ d : ℕ, d ∣ Nat.card G → rootCount G d ≤ d].TFAE := by
  tfae_have 1 → 2 := fun ⟨g, hg⟩ d _ => rootCount_of_generator hg d
  tfae_have 2 → 3 := fun h d hd => (h d hd).trans_le (Nat.gcd_le_left _ hd)
  tfae_have 3 → 4 := fun h d hd => h d (Nat.pos_of_dvd_of_pos hd Nat.card_pos)
  tfae_have 4 → 1 := fun h => (squeeze fun d hd => by
    rcases ordCount_of_few_roots (h d hd) with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · exact h0.le).2.2.2
  tfae_finish

/-- `grp.foundations.cyclic-by-counting.proof-assemble-a-generator-from-prime-powers`. For each prime `p`
dividing `n` there is an element `y p` whose order `q p` is the full power of `p` in `n`; its powers are
all solutions of `x ^ q p = 1`, so they are stable under conjugation; a commutator of two of these elements
lies in two subgroups of coprime orders, so they commute, and their product has order `n`. -/
theorem assembleGenerator {G : Type*} [Group G] [Finite G]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
      rootCount G (Nat.card G / p) ≤ Nat.card G / p ∧
      rootCount G (p ^ (Nat.card G).factorization p) ≤ p ^ (Nat.card G).factorization p) :
    IsCyclic G := by
  classical
  have hn : 0 < Nat.card G := Nat.card_pos
  set n := Nat.card G with hndef
  set q : ℕ → ℕ := fun p => p ^ n.factorization p with hq
  -- Step 1
  have step1 : ∀ p ∈ n.primeFactors, ∃ y : G, orderOf y = q p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hlt : n / p < n := Nat.div_lt_self hn hpp.one_lt
    obtain ⟨x, hx⟩ : ∃ x : G, x ^ (n / p) ≠ 1 := by
      by_contra hall
      push Not at hall
      have huniv : {x : G | x ^ (n / p) = 1} = Set.univ := Set.eq_univ_of_forall hall
      have := (h p hpp hpn).1
      rw [rootCount, huniv, Set.ncard_univ] at this
      omega
    obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a + 1 :=
      Nat.exists_eq_succ_of_ne_zero (hpp.factorization_pos_of_dvd hn.ne' hpn).ne'
    obtain ⟨c, hc⟩ : p ^ (a + 1) ∣ n := ha ▸ Nat.ordProj_dvd n p
    refine ⟨x ^ c, ?_⟩
    change _ = p ^ n.factorization p
    rw [ha]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [← pow_mul]
      have : n / p = c * p ^ a := by
        rw [hc]
        exact Nat.div_eq_of_eq_mul_left hpp.pos (by ring)
      rwa [← this]
    · rw [← pow_mul, mul_comm, ← hc]
      exact pow_card_eq_one'
  choose! y hy using step1
  -- Step 2
  have step2 : ∀ p ∈ n.primeFactors, ∀ g : G, ∀ z ∈ zpowers (y p), g * z * g⁻¹ ∈ zpowers (y p) := by
    intro p hp g z hz
    have hset := roots_eq_powers
      (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).2 (hy p hp)
    have hz' : z ^ q p = 1 := by
      have : z ∈ {x : G | x ^ q p = 1} := hset ▸ hz
      exact this
    have : g * z * g⁻¹ ∈ {x : G | x ^ q p = 1} := by
      change (g * z * g⁻¹) ^ q p = 1
      rw [conj_pow, hz', mul_one, mul_inv_cancel]
    rw [hset] at this
    exact this
  have hcop : ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r → (q p).Coprime (q r) :=
    fun p hp r hr hpr => Nat.Coprime.pow _ _ ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr)).2 hpr)
  -- Step 3
  have step3 : ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r → Commute (y p) (y r) := by
    intro p hp r hr hpr
    have c1 : y p * y r * (y p)⁻¹ * (y r)⁻¹ ∈ zpowers (y r) :=
      mul_mem (step2 r hr _ _ (mem_zpowers _)) (inv_mem (mem_zpowers _))
    have c2 : y p * y r * (y p)⁻¹ * (y r)⁻¹ ∈ zpowers (y p) := by
      have := mul_mem (mem_zpowers (y p)) (step2 p hp (y r) _ (inv_mem (mem_zpowers (y p))))
      simpa only [mul_assoc] using this
    have d1 := orderOf_dvd_of_mem_zpowers c1
    have d2 := orderOf_dvd_of_mem_zpowers c2
    rw [hy r hr] at d1
    rw [hy p hp] at d2
    have hc : y p * y r * (y p)⁻¹ * (y r)⁻¹ = 1 :=
      orderOf_eq_one_iff.1 (Nat.dvd_one.1 (hcop p hp r hr hpr ▸ Nat.dvd_gcd d2 d1))
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 hc)
  -- Step 4: the product over a set of primes has the product of the orders
  have step4 : ∀ s : Finset ℕ, s ⊆ n.primeFactors →
      ∀ comm, orderOf (s.noncommProd y comm) = ∏ p ∈ s, q p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; rw [Finset.noncommProd_empty, orderOf_one, Finset.prod_empty]
    | insert p s hps ih =>
      intro hs comm
      have hs' : s ⊆ n.primeFactors := fun r hr => hs (Finset.mem_insert_of_mem hr)
      have hp : p ∈ n.primeFactors := hs (Finset.mem_insert_self p s)
      have hne : ∀ r ∈ s, p ≠ r := fun r hr hpr => hps (hpr ▸ hr)
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hps, Finset.prod_insert hps,
        Commute.orderOf_mul_eq_mul_orderOf_of_coprime, hy p hp, ih hs']
      · exact Finset.noncommProd_commute _ _ _ _ fun r hr => step3 p hp r (hs' hr) (hne r hr)
      · rw [hy p hp, ih hs']
        exact Nat.Coprime.prod_right fun r hr => hcop p hp r (hs' hr) (hne r hr)
  have hprod : ∏ p ∈ n.primeFactors, q p = n := Nat.prod_factorization_pow_eq_self hn.ne'
  exact isCyclic_of_orderOf_eq_card _ ((step4 _ subset_rfl
    fun p hp r hr hpr => step3 p hp r hr hpr).trans hprod)

end Arche.Lessons.GroupProofs.Foundations.CyclicByRootCounts
