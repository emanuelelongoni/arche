import Arche.Lessons.CertFour.AbFinite.Cauchy
import Arche.Lessons.CertFour.AbFinite.InvariantFactors

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.ConverseLagrange

open Subgroup Shared InvariantFactors

universe u v

/-- First isomorphism theorem and Lagrange for a preimage: `|f⁻¹(Q)| = |ker f| |Q|` when `f` is
onto. -/
theorem card_preimage {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (Q : Subgroup H) :
    Nat.card (Q.comap f) = Nat.card f.ker * Nat.card Q := by
  have sur : Function.Surjective (f.subgroupComap Q) := f.subgroupComap_surjective Q hf
  rw [← card_ker_mul_card_of_surjective sur]
  congr 1
  have le : f.ker ≤ Q.comap f := fun x hx => by
    rw [mem_comap, MonoidHom.mem_ker.mp hx]; exact one_mem _
  have eq : (f.subgroupComap Q).ker = f.ker.subgroupOf (Q.comap f) := by
    ext x
    rw [MonoidHom.mem_ker, mem_subgroupOf, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [eq]
  exact Nat.card_congr (subgroupOfEquivOfLe le).toEquiv

/-- Subgroups of the factors of a direct product multiply to a subgroup whose order is the product
of theirs. -/
theorem multiply_factors {G : Type u} [Group G] {ι : Type} [Fintype ι] {K : ι → Type v}
    [∀ i, Group (K i)] (μ : (∀ i, K i) ≃* G) (Y : ∀ i, Subgroup (K i)) :
    ∃ H : Subgroup G, Nat.card H = ∏ i, Nat.card (Y i) := by
  let P : Subgroup (∀ i, K i) := Subgroup.pi Set.univ Y
  refine ⟨P.map μ.toMonoidHom, ?_⟩
  rw [← Nat.card_congr (P.equivMapOfInjective μ.toMonoidHom μ.injective).toEquiv, ← Nat.card_pi]
  exact Nat.card_congr
    ((Equiv.subtypeEquivRight fun x => by simp [P, mem_pi]).trans Equiv.subtypePiEquivPi)

/-! ### Proof A: quotient and pull back -/

/-- The induction on the order. -/
theorem quotient_induction (N : ℕ) : ∀ (G : Type u) [CommGroup G] [Finite G], Nat.card G = N →
    ∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G _ _ hN d hd
    by_cases d1 : d = 1
    · exact ⟨⊥, by rw [d1, card_bot]⟩
    · obtain ⟨p, hp, c, rfl⟩ := Nat.exists_prime_and_dvd d1
      obtain ⟨M, hM⟩ := (Cauchy.by_quotient G p hp ((Dvd.intro _ rfl).trans hd)).2
      have lagrange : p * Nat.card (G ⧸ M) = Nat.card G := by
        rw [← hM]; exact M.card_mul_index
      have dvd : c ∣ Nat.card (G ⧸ M) := by
        rw [← lagrange] at hd
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      have small : Nat.card (G ⧸ M) < N := by
        rw [← hN, ← lagrange]
        exact lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
      obtain ⟨Q, hQ⟩ := ih _ small (G ⧸ M) rfl c dvd
      refine ⟨Q.comap (QuotientGroup.mk' M), ?_⟩
      rw [card_preimage _ (QuotientGroup.mk'_surjective M), QuotientGroup.ker_mk', hM, hQ]

/-- grp.abelian.converse-of-lagrange.proof-quotient-and-pull-back. -/
theorem by_quotient (G : Type u) [CommGroup G] [Finite G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d :=
  quotient_induction _ G rfl d hd

/-! ### Third proof: cyclic factors -/

/-- Splitting `d` along `n 0 ⋯ n (k-1)`. -/
theorem split_divisor (k : ℕ) : ∀ (n : Fin k → ℕ) (d : ℕ), 0 < d → d ∣ ∏ i, n i →
    ∃ e : Fin k → ℕ, (∀ i, e i ∣ n i) ∧ ∏ i, e i = d := by
  induction k with
  | zero =>
    intro n d _ hd
    exact ⟨Fin.elim0, fun i => i.elim0, by
      rw [Finset.univ_eq_empty, Finset.prod_empty] at hd ⊢
      exact (Nat.dvd_one.mp hd).symm⟩
  | succ k ih =>
    intro n d dpos hd
    rw [Fin.prod_univ_succ] at hd
    have gpos : 0 < d.gcd (n 0) := Nat.gcd_pos_of_pos_left _ dpos
    have cop : Nat.Coprime (d / d.gcd (n 0)) (n 0 / d.gcd (n 0)) := Nat.coprime_div_gcd_div_gcd gpos
    have dvd : d / d.gcd (n 0) ∣ (n 0 / d.gcd (n 0)) * ∏ i : Fin k, n i.succ := by
      rw [← Nat.mul_div_right_comm (Nat.gcd_dvd_right _ _)]
      exact Nat.div_dvd_div (Nat.gcd_dvd_left _ _) hd
    obtain ⟨e, he, prod⟩ := ih (fun i => n i.succ) _
      (Nat.div_pos (Nat.le_of_dvd dpos (Nat.gcd_dvd_left _ _)) gpos) (cop.dvd_of_dvd_mul_left dvd)
    refine ⟨Fin.cons (d.gcd (n 0)) e, fun i => ?_, ?_⟩
    · refine Fin.cases (Nat.gcd_dvd_right _ _) (fun j => ?_) i
      exact he j
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [prod, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- A cyclic group of order `n` has a subgroup of each order `e ∣ n`. -/
theorem cyclic_subgroup {n e : ℕ} (hn : n ≠ 0) (he : e ∣ n) :
    ∃ Y : Subgroup (C n), Nat.card Y = e := by
  have o : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  refine ⟨zpowers (Multiplicative.ofAdd (1 : ZMod n) ^ (n / e)), card_zpowers_eq ?_⟩
  have := orderOf_pow_orderOf_div (x := Multiplicative.ofAdd (1 : ZMod n)) (n := e)
    (by rw [o]; exact hn) (by rw [o]; exact he)
  rwa [o] at this

/-- grp.abelian.converse-of-lagrange.proof-from-cyclic-factors. -/
theorem by_cyclic_factors (G : Type u) [CommGroup G] [Finite G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨k, n, n1, _, ⟨μ⟩⟩ := exists_chain G
  have size : Nat.card G = ∏ i, n i := by
    rw [Nat.card_congr μ.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => Nat.card_zmod _
  obtain ⟨e, he, prod⟩ := split_divisor k n d (Nat.pos_of_dvd_of_pos hd Nat.card_pos) (size ▸ hd)
  choose Y hY using fun i => cyclic_subgroup (n := n i) (by have := n1 i; omega) (he i)
  obtain ⟨H, hH⟩ := multiply_factors μ.symm Y
  exact ⟨H, by rw [hH, ← prod]; exact Finset.prod_congr rfl fun i _ => hY i⟩

/-! ### Proof B: one prime at a time -/

section
variable {G : Type u} [CommGroup G]

/-- `G_p`: the elements whose order is a power of `p`. -/
def primary (G : Type u) [CommGroup G] (p : ℕ) : Subgroup G where
  carrier := {x | ∃ k, x ^ p ^ k = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨j, hj⟩ ⟨k, hk⟩
    refine ⟨j + k, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hj, one_pow, one_mul, mul_comm, pow_mul, hk, one_pow]
  inv_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

theorem primary_order {p : ℕ} (hp : p.Prime) (x : primary G p) : ∃ k, orderOf x = p ^ k := by
  obtain ⟨k, hk⟩ := x.2
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp
    (orderOf_dvd_of_pow_eq_one (Subtype.ext hk : x ^ p ^ k = 1))
  exact ⟨j, hj⟩

theorem prod_zpow_sum {ι : Type} (a : G) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

variable [Finite G]

/-- By Cauchy's theorem `|G_p|` is a power of `p`. -/
theorem primary_card {p : ℕ} (hp : p.Prime) :
    ∃ k, Nat.card (primary G p) = p ^ k := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hd => ?_⟩
  obtain ⟨x, hx⟩ := (Cauchy.by_quotient (primary G p) q hq hd).1
  obtain ⟨k, hk⟩ := primary_order hp x
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hx.symm.trans hk).dvd)

/-- Step 1: `G` is the direct product of the `G_p`, for the primes `p` dividing `|G|`. -/
theorem primary_decomposition :
    Nonempty ((∀ p : (Nat.card G).primeFactors, primary G p) ≃* G) := by
  classical
  let I := (Nat.card G).primeFactors
  have prime (p : I) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  let f : (∀ p : I, primary G p) →* G :=
    { toFun := fun x => ∏ p, (x p : G)
      map_one' := by simp
      map_mul' := fun x y => by simp [Finset.prod_mul_distrib] }
  have f_eq (x : ∀ p : I, primary G p) : f x = ∏ p, (x p : G) := rfl
  have cop (p q : I) (h : p ≠ q) (j k : ℕ) : Nat.Coprime ((p : ℕ) ^ j) ((q : ℕ) ^ k) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (prime p) (prime q)).mpr fun e => h (Subtype.ext e))
  refine ⟨MulEquiv.ofBijective f ⟨?_, fun a => ?_⟩⟩
  · -- in exactly one way
    rw [injective_iff_map_eq_one]
    intro x hx
    funext p
    obtain ⟨k, hk⟩ := (x p).2
    -- the other factors are killed by a number prime to `p`
    choose e he using fun q : I => (x q).2
    let M := ∏ q ∈ Finset.univ.erase p, (q : ℕ) ^ e q
    have killM : (x p : G) ^ M = 1 := by
      have split : (x p : G) * ∏ q ∈ Finset.univ.erase p, (x q : G) = 1 := by
        exact (Finset.mul_prod_erase Finset.univ (fun q : I => (x q : G))
          (Finset.mem_univ p)).trans hx
      have rest : (∏ q ∈ Finset.univ.erase p, (x q : G)) ^ M = 1 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun q hq => ?_
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun q : I => (q : ℕ) ^ e q) hq
        change (x q : G) ^ M = 1
        rw [show M = _ from hc, pow_mul, he, one_pow]
      have := congrArg (· ^ M) split
      simpa only [mul_pow, rest, mul_one, one_pow] using this
    have coprime : Nat.Coprime ((p : ℕ) ^ k) M :=
      Nat.Coprime.prod_right fun q hq => cop p q (Finset.ne_of_mem_erase hq).symm _ _
    have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one killM)
    rw [coprime] at d
    exact Subtype.ext (orderOf_eq_one_iff.mp (Nat.dvd_one.mp d))
  · -- every element is a product: Bezout for the numbers `|G| / p ^ a`
    rcases isEmpty_or_nonempty I with emp | ne
    · have one : Nat.card G = 1 := by
        have : I = ∅ := Finset.isEmpty_coe_sort.mp emp
        rcases Nat.primeFactors_eq_empty.mp this with h | h
        · exact absurd h Nat.card_pos.ne'
        · exact h
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
      exact ⟨1, Subsingleton.elim _ _⟩
    · let s : I → ℤ := fun p => (((p : ℕ) ^ (Nat.card G).factorization p : ℕ) : ℤ)
      have full : ∏ p, s p = Nat.card G := by
        simp only [s]
        rw [← Nat.cast_prod, Finset.prod_coe_sort I fun p => p ^ (Nat.card G).factorization p]
        congr 1
        exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
      obtain ⟨c, hc⟩ := exists_sum_eq_one_iff_pairwise_coprime'.mpr
        (fun p q h => Nat.isCoprime_iff_coprime.mpr (cop p q h _ _) :
          Pairwise (Function.onFun IsCoprime s))
      have part (p : I) : a ^ (c p * ∏ j ∈ {p}ᶜ, s j) ∈ primary G p := by
        refine ⟨(Nat.card G).factorization p, ?_⟩
        rw [← zpow_natCast, ← zpow_mul, mul_assoc]
        have : (∏ j ∈ {p}ᶜ, s j) * (((p : ℕ) ^ (Nat.card G).factorization p : ℕ) : ℤ)
            = Nat.card G := by
          rw [← full, mul_comm]
          rw [← Finset.prod_mul_prod_compl {p} s, Finset.prod_singleton]
        rw [this, mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
      refine ⟨fun p => ⟨_, part p⟩, ?_⟩
      rw [f_eq]
      simp only
      rw [prod_zpow_sum a Finset.univ, hc, zpow_one]

end

/-- Step 2, small orders: inside `P[p]` a chain of subgroups of orders `1, p, p², …`. -/
theorem small_orders {P : Type u} [CommGroup P] [Finite P] {p s : ℕ} (hp : p.Prime)
    (hs : Nat.card (killed P p) = p ^ s) (k : ℕ) (hk : k ≤ s) :
    ∃ S : Subgroup P, S ≤ killed P p ∧ Nat.card S = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => exact ⟨⊥, bot_le, by rw [card_bot, pow_zero]⟩
  | succ i ih =>
    obtain ⟨S, le, size⟩ := ih (by omega)
    -- `x ∈ P[p]` outside `S`
    obtain ⟨x, hx, out⟩ : ∃ x ∈ killed P p, x ∉ S := by
      by_contra none
      push Not at none
      have := card_le_of_le (fun x hx => none x hx : killed P p ≤ S)
      rw [hs, size] at this
      exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).mp this) (by omega)
    -- the coset `x S` has order `p`, so `S ∪ x S ∪ ⋯ ∪ x ^ (p-1) S` has `p` cosets
    have ord : orderOf (x : P ⧸ S) = p := by
      refine orderOf_eq_prime ?_ fun h => out ((QuotientGroup.eq_one_iff x).mp h)
      rw [← QuotientGroup.mk_pow, mem_killed.mp hx, QuotientGroup.mk_one]
    refine ⟨(zpowers (x : P ⧸ S)).comap (QuotientGroup.mk' S), fun y hy => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (mem_comap.mp hy)
      have mem : (x ^ t)⁻¹ * y ∈ S := by
        rw [← QuotientGroup.eq, QuotientGroup.mk_zpow]; exact ht
      have := mul_mem (zpow_mem hx t) (le mem)
      rwa [mul_inv_cancel_left] at this
    · rw [card_preimage _ (QuotientGroup.mk'_surjective S), QuotientGroup.ker_mk', size,
        card_zpowers_eq ord, pow_succ]

/-- Step 2: an abelian group of order `p ^ n` has a subgroup of order `p ^ k` for `k ≤ n`. -/
theorem one_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ (P : Type u) [CommGroup P] [Finite P], Nat.card P = p ^ n → ∀ k ≤ n,
      ∃ H : Subgroup P, Nat.card H = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P _ _ hP k hk
    by_cases n0 : n = 0
    · exact ⟨⊥, by rw [card_bot, show k = 0 by omega, pow_zero]⟩
    -- `|P[p]| = p ^ s` with `s ≥ 1`, and `|P^p| = p ^ (n - s)`
    obtain ⟨s, sn, hs⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ card_subgroup_dvd_card (killed P p))
    have s1 : s ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hs
      have nt : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [hP]; exact Nat.one_lt_pow n0 hp.one_lt)
      obtain ⟨x, hx⟩ := exists_ne (1 : P)
      have ox := order_power_eq x (orderOf_pos x).ne' ((IsPGroup.of_card hP).dvd_orderOf hx)
      have mem : x ^ (orderOf x / p) ∈ killed P p :=
        mem_killed.mpr (orderOf_dvd_iff_pow_eq_one.mp ox.dvd)
      rw [card_eq_one.mp hs, mem_bot] at mem
      rw [mem, orderOf_one] at ox
      exact hp.one_lt.ne ox
    have image : Nat.card (powers P p) = p ^ (n - s) := by
      have := card_killed_mul_card_powers (A := P) p
      rw [hs, hP, ← Nat.add_sub_cancel' sn, pow_add] at this
      rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s) this]
    rcases le_total k s with small | large
    · obtain ⟨S, _, hS⟩ := small_orders hp hs k small
      exact ⟨S, hS⟩
    · -- pull a subgroup of `P^p` back along `x ↦ x ^ p`
      obtain ⟨Q, hQ⟩ := ih (n - s) (by omega) (powers P p) image (k - s) (by omega)
      let Q' : Subgroup (powMonoidHom p : P →* P).range := Q
      have hQ' : Nat.card Q' = p ^ (k - s) := hQ
      refine ⟨Q'.comap (powMonoidHom p : P →* P).rangeRestrict, ?_⟩
      rw [card_preimage _ (MonoidHom.rangeRestrict_surjective _), MonoidHom.ker_rangeRestrict]
      change Nat.card (killed P p) * _ = _
      rw [hs, hQ', ← pow_add, Nat.add_sub_cancel' large]

/-- `|G_p|` is the highest power of `p` dividing `|G|`, by unique factorisation. -/
theorem primary_card_eq (G : Type u) [CommGroup G] [Finite G]
    (p : (Nat.card G).primeFactors) :
    Nat.card (primary G p) = (p : ℕ) ^ (Nat.card G).factorization p := by
  classical
  let I := (Nat.card G).primeFactors
  have prime (p : I) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  obtain ⟨μ⟩ := primary_decomposition (G := G)
  choose n hn using fun p : I => primary_card (G := G) (prime p)
  have size : Nat.card G = ∏ p : I, (p : ℕ) ^ n p := by
    rw [← Nat.card_congr μ.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun p _ => hn p
  have exponent : (Nat.card G).factorization p = n p := by
    refine (congrArg (fun k : ℕ => k.factorization (p : ℕ)) size).trans ?_
    rw [Nat.factorization_prod fun q _ => pow_ne_zero _ (prime q).ne_zero,
      sum_apply, Finset.sum_eq_single p]
    · rw [(prime p).factorization_pow, Finsupp.single_eq_same]
    · intro q _ hq
      rw [(prime q).factorization_pow, Finsupp.single_eq_of_ne]
      exact fun h => hq (Subtype.ext h.symm)
    · simp
  rw [exponent, hn]

/-- grp.abelian.converse-of-lagrange.proof-one-prime-at-a-time. -/
theorem by_primes (G : Type u) [CommGroup G] [Finite G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  classical
  let I := (Nat.card G).primeFactors
  have prime (p : I) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  have cpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have d0 : d ≠ 0 := fun h => cpos (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  obtain ⟨μ⟩ := primary_decomposition (G := G)
  let n : I → ℕ := fun p => (Nat.card G).factorization p
  have hn (p : I) : Nat.card (primary G p) = (p : ℕ) ^ n p := primary_card_eq G p
  have le (p : I) : d.factorization p ≤ n p :=
    (Nat.factorization_le_iff_dvd d0 cpos).mpr hd p
  choose Y hY using fun p : I => one_prime (prime p) (n p) (primary G p) (hn p) _ (le p)
  obtain ⟨H, hH⟩ := multiply_factors μ Y
  refine ⟨H, ?_⟩
  rw [hH, Finset.prod_congr rfl fun p _ => hY p,
    Finset.prod_coe_sort I fun p => p ^ d.factorization p]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self d0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine (Finset.prod_subset (Nat.primeFactors_mono hd cpos) fun p _ h => ?_).symm
  rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]

end Arche.Lessons.CertFour.AbFinite.ConverseLagrange
