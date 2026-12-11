import Mathlib

namespace Arche.Lessons.Foundations.CyclicByCounting

open Finset Subgroup
open scoped BigOperators

noncomputable section

variable {G : Type*} [Group G]

def roots (G : Type*) [Group G] (d : ℕ) : Set G := {x | x ^ d = 1}

private theorem zpowersIsCyclic (a : G) : IsCyclic (zpowers a) := by
  refine ⟨⟨⟨a, mem_zpowers a⟩, ?_⟩⟩
  rintro ⟨x, ⟨k, hk⟩⟩
  exact ⟨k, Subtype.ext hk⟩

private theorem topOrderIsCoprimeExponent [Finite G] {g : G}
    (h : zpowers g = ⊤) (i : ℕ) :
    orderOf (g ^ i) = Nat.card G ↔ (Nat.card G).Coprime i := by
  have hn : 0 < Nat.card G := Nat.card_pos
  rw [orderOf_pow, orderOf_eq_card_of_zpowers_eq_top h]
  change Nat.card G / (Nat.card G).gcd i = Nat.card G ↔ (Nat.card G).gcd i = 1
  constructor
  · intro hdiv
    have mul := Nat.div_mul_cancel (Nat.gcd_dvd_left (Nat.card G) i)
    rw [hdiv] at mul
    exact Nat.eq_of_mul_eq_mul_left hn (mul.trans (Nat.mul_one _).symm)
  · intro hgcd
    simp [hgcd]

private theorem generatorsCountByExponents [Fintype G] (cyc : IsCyclic G) :
    (by classical exact #{x : G | orderOf x = Nat.card G}) = (Nat.card G).totient := by
  classical
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have hcard := orderOf_eq_card_of_zpowers_eq_top hg
  rw [Nat.totient_eq_card_coprime]
  symm
  apply Finset.card_bij (fun i _ => g ^ i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (topOrderIsCoprimeExponent hg i).mpr (Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj e
    have hmod := pow_eq_pow_iff_modEq.mp e
    rw [hcard] at hmod
    exact hmod.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  · intro x hx
    have full (y : G) : y ∈ zpowers g := by rw [hg]; trivial
    have image := IsCyclic.image_range_card full
    have member : x ∈ (range (Nat.card G)).image (fun i => g ^ i) := by rw [image]; simp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp member
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,
      (topOrderIsCoprimeExponent hg i).mp (Finset.mem_filter.mp hx).2⟩, rfl⟩

-- grp.foundations.at-most-phi-elements-of-order-d.proof-solutions-fill-one-cyclic-subgroup, Part 1
theorem rootsArePowers {a : G} {d : ℕ} (ha : orderOf a = d)
    (bound : (roots G d).ncard ≤ d) (finite : (roots G d).Finite := by toFinite_tac) : (zpowers a : Set G) = roots G d := by
  have count : (roots G d).ncard ≤ (zpowers a : Set G).ncard := by
    change (roots G d).ncard ≤ Nat.card (zpowers a)
    rwa [Nat.card_zpowers, ha]
  apply Set.eq_of_subset_of_ncard_le _ count finite
  intro x hx
  exact orderOf_dvd_iff_pow_eq_one.mp (ha ▸ orderOf_dvd_of_mem_zpowers hx)

-- grp.foundations.at-most-phi-elements-of-order-d.proof-solutions-fill-one-cyclic-subgroup, Part 3
theorem subgroupOfRootCount {H : Subgroup G} {d : ℕ} (hH : Nat.card H = d)
    (bound : (roots G d).ncard ≤ d) (finite : (roots G d).Finite := by toFinite_tac) : (H : Set G) = roots G d := by
  have count : (roots G d).ncard ≤ (H : Set G).ncard := by
    change (roots G d).ncard ≤ Nat.card H
    rwa [hH]
  apply Set.eq_of_subset_of_ncard_le _ count finite
  intro x hx
  let h : H := ⟨x, hx⟩
  have hp : h ^ d = 1 := hH ▸ pow_card_eq_one'
  exact congrArg Subtype.val hp

private theorem subgroupOrderCount [Fintype G] {H : Subgroup G} (hc : IsCyclic H) {d : ℕ}
    (cardH : Nat.card H = d) :
    (by classical exact #{x : G | x ∈ H ∧ orderOf x = d}) = d.totient := by
  classical
  let : Fintype H := Fintype.ofFinite H
  rw [← cardH, ← generatorsCountByExponents hc]
  symm
  apply Finset.card_bij (fun h _ => h.val)
  · intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.property,
      (Subgroup.orderOf_coe h).trans (Finset.mem_filter.mp hh).2⟩
  · intro x _ y _ heq
    exact Subtype.ext heq
  · intro x hx
    obtain ⟨hxH, hxord⟩ := (Finset.mem_filter.mp hx).2
    let xH : H := ⟨x, hxH⟩
    exact ⟨xH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Subgroup.orderOf_coe xH).symm.trans hxord⟩, rfl⟩

-- grp.foundations.at-most-phi-elements-of-order-d.proof-solutions-fill-one-cyclic-subgroup, Part 2
theorem orderCountZeroOrTotient [Fintype G] {d : ℕ} (bound : (roots G d).ncard ≤ d) :
    (by classical exact #{x : G | orderOf x = d}) = 0 ∨
      (by classical exact #{x : G | orderOf x = d}) = d.totient := by
  classical
  by_cases exist : ∃ a : G, orderOf a = d
  · obtain ⟨a, ha⟩ := exist
    right
    have equal : (univ.filter (fun x : G => orderOf x = d)) =
        univ.filter (fun x : G => x ∈ zpowers a ∧ orderOf x = d) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hx => ⟨?_, hx⟩, And.right⟩
      change x ∈ (zpowers a : Set G)
      rw [rootsArePowers ha bound]
      exact hx ▸ pow_orderOf_eq_one x
    rw [equal]
    exact subgroupOrderCount (zpowersIsCyclic a) ((Nat.card_zpowers a).trans ha)
  · left
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (by simpa using exist))

theorem atMostOneSubgroupOfOrder {d : ℕ} (h : (roots G d).ncard ≤ d)
    {H K : Subgroup G} (hH : Nat.card H = d) (hK : Nat.card K = d)
    (finite : (roots G d).Finite := by toFinite_tac) : H = K :=
  SetLike.coe_injective ((subgroupOfRootCount hH h finite).trans (subgroupOfRootCount hK h finite).symm)

-- grp.foundations.cyclic-by-order-counts.proof-compare-termwise-with-the-totient-sum
theorem orderCountSqueeze [Fintype G]
    (bound : ∀ d ∈ (Fintype.card G).divisors,
      (by classical exact #{x : G | orderOf x = d}) ≤ d.totient) :
    IsCyclic G ∧ ∀ d ∈ (Fintype.card G).divisors,
      (by classical exact #{x : G | orderOf x = d}) = d.totient := by
  classical
  let n := Fintype.card G
  let N (d : ℕ) := #{x : G | orderOf x = d}
  have hn : 0 < n := Fintype.card_pos
  have partition : n = ∑ d ∈ n.divisors, N d := by
    simpa [n, N] using
      Finset.card_eq_sum_card_fiberwise
        (f := orderOf) (s := (univ : Finset G)) (t := n.divisors)
        (fun _ _ => Nat.mem_divisors.mpr ⟨orderOf_dvd_card, hn.ne'⟩)
  have heq : ∀ d ∈ n.divisors, N d = d.totient := by
    intro d hd
    by_contra hne
    have hlt : N d < d.totient := lt_of_le_of_ne (bound d hd) hne
    have strict := Finset.sum_lt_sum (s := n.divisors) bound ⟨d, hd, hlt⟩
    rw [← partition, Nat.sum_totient] at strict
    exact Nat.lt_irrefl n strict
  have hpos : 0 < N n := by
    rw [heq n (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)]
    exact Nat.totient_pos.mpr hn
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  refine ⟨isCyclic_of_orderOf_eq_card a ?_, heq⟩
  rw [Nat.card_eq_fintype_card]
  exact (Finset.mem_filter.mp ha).2

theorem cyclicRootCount [Fintype G] (h : IsCyclic G) (d : ℕ) :
    (roots G d).ncard = d.gcd (Fintype.card G) := by
  let : IsCyclic G := h
  let := h.commGroup
  change Nat.card (powMonoidHom d : G →* G).ker = d.gcd (Fintype.card G)
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, Nat.gcd_comm]

-- grp.foundations.cyclic-by-counting.proof-squeeze-against-the-totient-sum
theorem cyclicCriteriaBySqueeze [Fintype G] :
    List.TFAE [IsCyclic G,
      ∀ d > 0, (roots G d).ncard = d.gcd (Fintype.card G),
      ∀ d > 0, (roots G d).ncard ≤ d,
      ∀ d ∈ (Fintype.card G).divisors, (roots G d).ncard ≤ d] := by
  tfae_have 1 → 2
  | hc, d, _ => cyclicRootCount hc d
  tfae_have 2 → 3
  | h, d, hd => (h d hd).trans_le (Nat.gcd_le_left _ hd)
  tfae_have 3 → 4
  | h, d, hd => h d (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) Fintype.card_pos)
  tfae_have 4 → 1
  | h => (orderCountSqueeze fun d hd => by
      rcases orderCountZeroOrTotient (h d hd) with zero | total
      · simp [zero]
      · simp [total]).1
  tfae_finish

-- grp.foundations.generator-test.proof-a-proper-divisor-divides-a-maximal-one
theorem maximalDivisorOrderTest {a : G} {m : ℕ} (hm : 0 < m) (ha : a ^ m = 1) :
    orderOf a = m ↔ ∀ p, p.Prime → p ∣ m → a ^ (m / p) ≠ 1 := by
  have hdiv := orderOf_dvd_of_pow_eq_one ha
  constructor
  · intro hord p hp hpd he
    have hdpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpd) hp.pos
    have hsmall := Nat.div_lt_self hm hp.one_lt
    have hle := orderOf_le_of_pow_eq_one hdpos he
    rw [hord] at hle
    exact (not_le_of_gt hsmall) hle
  · intro h
    by_contra hne
    obtain ⟨c, hc⟩ := hdiv
    have hcne : c ≠ 1 := by
      intro c1
      exact hne (by simp [hc, c1])
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcne
    have hpm := hpd.trans (hc ▸ dvd_mul_left c (orderOf a))
    have hpow : a ^ (m / p) = 1 := by
      rw [hc, Nat.mul_div_assoc _ hpd, pow_mul, pow_orderOf_eq_one, one_pow]
    exact h p hp hpm hpow

theorem maximalDivisorGeneratorTest [Finite G] (a : G) :
    zpowers a = ⊤ ↔ ∀ p, p.Prime → p ∣ Nat.card G → a ^ (Nat.card G / p) ≠ 1 := by
  rw [← maximalDivisorOrderTest Nat.card_pos pow_card_eq_one', ← Nat.card_zpowers,
    Subgroup.card_eq_iff_eq_top]

private theorem existsNotRoot [Fintype G] {d : ℕ} (h : (roots G d).ncard ≤ d)
    (lt : d < Fintype.card G) : ∃ x : G, x ^ d ≠ 1 := by
  by_contra! all
  have eq : roots G d = Set.univ := Set.eq_univ_of_forall all
  rw [eq, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  exact lt.not_ge h

private theorem primePowerOrderFromFewRoots [Fintype G] {p : ℕ}
    (hp : p.Prime) (hpd : p ∣ Fintype.card G)
    (bound : (roots G (Fintype.card G / p)).ncard ≤ Fintype.card G / p) :
    ∃ y : G, orderOf y = p ^ (Fintype.card G).factorization p := by
  let n := Fintype.card G
  let q := p ^ n.factorization p
  have hn : 0 < n := Fintype.card_pos
  have hq : q ∣ n := Nat.ordProj_dvd n p
  have hqp : p ∣ q := Nat.dvd_ordProj_of_dvd hn.ne' hp hpd
  obtain ⟨x, hx⟩ := existsNotRoot bound (Nat.div_lt_self hn hp.one_lt)
  let y := x ^ (n / q)
  have hy : y ^ q = 1 := by
    change (x ^ (n / q)) ^ q = 1
    rw [← pow_mul, Nat.div_mul_cancel hq]
    exact pow_card_eq_one
  have hyn : y ^ (q / p) ≠ 1 := by
    change (x ^ (n / q)) ^ (q / p) ≠ 1
    rw [← pow_mul, ← Nat.mul_div_assoc _ hqp, Nat.div_mul_cancel hq]
    exact hx
  refine ⟨y, (maximalDivisorOrderTest (Nat.ordProj_pos n p) hy).mpr ?_⟩
  intro r hr hrq
  have hrp : r ∣ p := hr.dvd_of_dvd_pow hrq
  have heq : r = p := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one
  rwa [heq]

private theorem conjugateInPowers [Finite G] {a z : G} {d : ℕ}
    (ha : orderOf a = d) (bound : (roots G d).ncard ≤ d) (g : G) (hz : z ∈ zpowers a) :
    g * z * g⁻¹ ∈ zpowers a := by
  have eq := rootsArePowers ha bound
  have zroot : z ∈ roots G d := eq ▸ hz
  change z ^ d = 1 at zroot
  change g * z * g⁻¹ ∈ (zpowers a : Set G)
  rw [eq]
  change (g * z * g⁻¹) ^ d = 1
  simpa only [MulAut.conj_apply, zroot, map_one] using (map_pow (MulAut.conj g) z d).symm

private theorem primePowerGeneratorsCommute [Finite G] {a b : G} {d e : ℕ}
    (ha : orderOf a = d) (hb : orderOf b = e) (hcop : d.Coprime e)
    (bounda : (roots G d).ncard ≤ d) (boundb : (roots G e).ncard ≤ e) : Commute a b := by
  let c := a * b * a⁻¹ * b⁻¹
  have cb : c ∈ zpowers b :=
    (zpowers b).mul_mem (conjugateInPowers hb boundb a (mem_zpowers b))
      ((zpowers b).inv_mem (mem_zpowers b))
  have ca : c ∈ zpowers a := by
    have mem : a * (b * a⁻¹ * b⁻¹) ∈ zpowers a :=
      (zpowers a).mul_mem (mem_zpowers a)
        (conjugateInPowers ha bounda b ((zpowers a).inv_mem (mem_zpowers a)))
    simpa only [c, mul_assoc] using mem
  have hc : orderOf c ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (ha ▸ orderOf_dvd_of_mem_zpowers ca) (hb ▸ orderOf_dvd_of_mem_zpowers cb)
  have he := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hc)
  show a * b = b * a
  calc
    a * b = c * (b * a) := by dsimp [c]; group
    _ = b * a := by rw [he, one_mul]

private theorem orderOfProductOfCoprime [DecidableEq G] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → G) (comm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (cop : (s : Set ι).Pairwise (Function.onFun Nat.Coprime (fun i => orderOf (f i)))) :
    orderOf (s.noncommProd f comm) = ∏ i ∈ s, orderOf (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let sub : (s : Set ι).Pairwise (Function.onFun Commute f) :=
      comm.mono (Finset.coe_subset.mpr (Finset.subset_insert i s))
    let small : (s : Set ι).Pairwise (Function.onFun Nat.Coprime (fun j => orderOf (f j))) :=
      cop.mono (Finset.coe_subset.mpr (Finset.subset_insert i s))
    have pair (j : ι) (hj : j ∈ s) : i ≠ j := by
      intro he
      exact hi (he ▸ hj)
    have hcomm : Commute (f i) (s.noncommProd f sub) :=
      s.noncommProd_commute f sub (f i) (fun j hj => comm (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hj) (pair j hj))
    have hcop : (orderOf (f i)).Coprime (orderOf (s.noncommProd f sub)) := by
      rw [ih sub small, Nat.coprime_prod_right_iff]
      exact fun j hj => cop (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (pair j hj)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, ih sub small, Finset.prod_insert hi]

-- grp.foundations.cyclic-by-counting.proof-assemble-a-generator-from-prime-powers
theorem cyclicByAssemblingPrimePowers [Fintype G]
    (small : ∀ p ∈ (Fintype.card G).primeFactors,
      (roots G (Fintype.card G / p)).ncard ≤ Fintype.card G / p)
    (primary : ∀ p ∈ (Fintype.card G).primeFactors,
      (roots G (p ^ (Fintype.card G).factorization p)).ncard ≤ p ^ (Fintype.card G).factorization p) :
    IsCyclic G := by
  classical
  let n := Fintype.card G
  let q (p : ℕ) := p ^ n.factorization p
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have each (p : ℕ) (hp : p ∈ n.primeFactors) : ∃ y : G, orderOf y = q p :=
    primePowerOrderFromFewRoots (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) (small p hp)
  let f (p : ℕ) : G := if hp : p ∈ n.primeFactors then (each p hp).choose else 1
  have ord (p : ℕ) (hp : p ∈ n.primeFactors) : orderOf (f p) = q p := by
    change orderOf (if h : p ∈ n.primeFactors then (each p h).choose else 1) = q p
    rw [dite_eq_left hp]
    exact (each p hp).choose_spec
  have cop (p : ℕ) (hp : p ∈ n.primeFactors) (r : ℕ) (hr : r ∈ n.primeFactors) (hne : p ≠ r) :
      (q p).Coprime (q r) := by
    have hsub : (⟨p, hp⟩ : n.primeFactors) ≠ ⟨r, hr⟩ :=
      fun h => hne (congrArg Subtype.val h)
    exact Nat.pairwise_coprime_pow_primeFactors_factorization (n := n) hsub
  have comm : (n.primeFactors : Set ℕ).Pairwise (Function.onFun Commute f) :=
    fun p hp r hr hne =>
      primePowerGeneratorsCommute (ord p hp) (ord r hr) (cop p hp r hr hne) (primary p hp) (primary r hr)
  have cop' : (n.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun i => orderOf (f i))) := by
    intro p hp r hr hne
    change (orderOf (f p)).Coprime (orderOf (f r))
    rw [ord p hp, ord r hr]
    exact cop p hp r hr hne
  refine isCyclic_of_orderOf_eq_card (n.primeFactors.noncommProd f comm) ?_
  rw [orderOfProductOfCoprime _ _ comm cop', Nat.card_eq_fintype_card]
  calc
    ∏ p ∈ n.primeFactors, orderOf (f p) = ∏ p ∈ n.primeFactors, q p := Finset.prod_congr rfl ord
    _ = n := Nat.prod_factorization_pow_eq_self hn

private def cyclicSubgroups [Fintype G] [Fintype (Subgroup G)] (d : ℕ) : Finset (Subgroup G) :=
  by classical exact univ.filter (fun H => Nat.card H = d ∧ IsCyclic H)

private theorem fiberByCyclicSubgroup [Fintype G] {d : ℕ} {H : Subgroup G}
    (hc : IsCyclic H) (hH : Nat.card H = d) :
    (by classical exact #{x : G | orderOf x = d ∧ zpowers x = H}) = d.totient := by
  classical
  have same : (univ.filter (fun x : G => orderOf x = d ∧ zpowers x = H)) =
      univ.filter (fun x : G => x ∈ H ∧ orderOf x = d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨dx, eq⟩
      exact ⟨eq ▸ mem_zpowers x, dx⟩
    · rintro ⟨xh, dx⟩
      exact ⟨dx, Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr xh)
        (by rw [Nat.card_zpowers, dx, hH])⟩
  rw [same]
  exact subgroupOrderCount hc hH

theorem orderCountPartitionBySubgroup [Fintype G] [Fintype (Subgroup G)] (d : ℕ) :
    (by classical exact #{x : G | orderOf x = d}) = d.totient * (cyclicSubgroups d : Finset (Subgroup G)).card := by
  classical
  have maps : Set.MapsTo zpowers (↑(univ.filter fun x : G => orderOf x = d))
      ((cyclicSubgroups d : Finset (Subgroup G)) : Set (Subgroup G)) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    simpa only [Finset.mem_coe, cyclicSubgroups, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.card_zpowers] using And.intro hx' (zpowersIsCyclic x)
  rw [Finset.card_eq_sum_card_fiberwise maps]
  simp only [Finset.filter_filter]
  calc
    _ = ∑ _H ∈ (cyclicSubgroups d : Finset (Subgroup G)), d.totient := by
      refine Finset.sum_congr rfl fun H hH => ?_
      obtain ⟨hcard, hcyc⟩ : Nat.card H = d ∧ IsCyclic H := by simpa [cyclicSubgroups] using hH
      exact fiberByCyclicSubgroup hcyc hcard
    _ = _ := by simp [Nat.mul_comm]

private theorem orderCountFromUniqueCyclic [Fintype G] (d : ℕ)
    (unique : ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d →
      IsCyclic H → IsCyclic K → H = K) :
    (by classical exact #{x : G | orderOf x = d}) ≤ d.totient := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  have small : (cyclicSubgroups d : Finset (Subgroup G)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro H hH K hK
    obtain ⟨hHd, hHc⟩ : Nat.card H = d ∧ IsCyclic H := by simpa [cyclicSubgroups] using hH
    obtain ⟨hKd, hKc⟩ : Nat.card K = d ∧ IsCyclic K := by simpa [cyclicSubgroups] using hK
    exact unique H K hHd hKd hHc hKc
  rw [orderCountPartitionBySubgroup]
  exact (Nat.mul_le_mul_left d.totient small).trans_eq (Nat.mul_one _)

-- grp.foundations.cyclic-iff-unique-subgroups.proof-count-elements-by-cyclic-subgroup
theorem cyclicCriteriaBySubgroupCounting [Fintype G] :
    List.TFAE [IsCyclic G,
      ∀ d, ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d → H = K,
      ∀ d ∈ (Fintype.card G).divisors,
        ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d → IsCyclic H → IsCyclic K → H = K] := by
  tfae_have 1 → 2
  | hc, _, H, K, hH, hK => by
    let : IsCyclic G := hc
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr (hH.trans hK.symm)
  tfae_have 2 → 3
  | h, d, _, H, K, hH, hK, _, _ => h d H K hH hK
  tfae_have 3 → 1
  | h => (orderCountSqueeze (fun d hd => orderCountFromUniqueCyclic d (h d hd))).1
  tfae_finish

theorem uniqueSubgroupsInCyclicByDivisors [Fintype G] (hc : IsCyclic G) (d : ℕ) :
    d ∣ Fintype.card G ↔ ∃! H : Subgroup G, Nat.card H = d := by
  let : IsCyclic G := hc
  constructor
  · intro hd
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
    have hgen : orderOf g = Fintype.card G := by
      rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card]
    let H := zpowers (g ^ (Fintype.card G / d))
    have hcard : Nat.card H = d := by
      rw [Nat.card_zpowers, ← hgen, orderOf_pow_orderOf_div (hgen ▸ Fintype.card_ne_zero) (hgen ▸ hd)]
    exact ⟨H, hcard, fun _ hK => IsCyclic.subgroup_eq_iff_card_eq.mpr (hK.trans hcard.symm)⟩
  · rintro ⟨H, hH, _⟩
    rw [← hH, ← Nat.card_eq_fintype_card]
    exact H.card_subgroup_dvd_card

open Polynomial

-- grp.foundations.root-bound-mod-p.proof-split-off-one-root
theorem polynomialRootBoundByDegree {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) (hp : p ≠ 0) :
    let S : Set R := {x | p.eval x = 0}
    S.Finite ∧ S.ncard ≤ p.natDegree := by
  classical
  let rootSet (f : R[X]) : Set R := {x : R | f.eval x = 0}
  have result (k : ℕ) : ∀ f : R[X], f ≠ 0 → f.natDegree = k →
      (rootSet f).Finite ∧ (rootSet f).ncard ≤ k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f hf deg
      by_cases zero : k = 0
      · have const := eq_C_of_natDegree_eq_zero (deg.trans zero)
        have coeff : f.coeff 0 ≠ 0 := by
          intro he
          exact hf (const.trans (he ▸ C_0))
        have empty : rootSet f = ∅ := by
          ext t
          change f.eval t = 0 ↔ False
          rw [const, eval_C]
          simp [coeff]
        simp [empty]
      · by_cases existsRoot : ∃ c : R, f.eval c = 0
        · obtain ⟨c, hc⟩ := existsRoot
          obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := f) (a := c)
          have fac : f = (X - C c) * q := by simpa [hc] using hq
          have hq0 : q ≠ 0 := by
            intro h
            exact hf (by simp [fac, h])
          have degree : k = 1 + q.natDegree := by
            rw [← deg, fac, natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C]
          have subset : rootSet f ⊆ insert c (rootSet q) := by
            intro x hx
            change f.eval x = 0 at hx
            rw [fac, eval_mul, eval_sub, eval_X, eval_C] at hx
            rcases mul_eq_zero.mp hx with equal | root'
            · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp equal))
            · exact Set.mem_insert_iff.mpr (Or.inr root')
          obtain ⟨hfinite, hbound⟩ := ih q.natDegree (by omega) q hq0 rfl
          refine ⟨(hfinite.insert c).subset subset, ?_⟩
          calc
            (rootSet f).ncard ≤ (insert c (rootSet q)).ncard :=
              Set.ncard_le_ncard subset (hfinite.insert c)
            _ ≤ (rootSet q).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ k := by omega
        · have empty : rootSet f = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro x hx
            exact existsRoot ⟨x, hx⟩
          simp [empty]
  exact result p.natDegree p hp rfl

theorem rootBoundModPrimeBySplitting {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (hf : f ≠ 0) :
    ({x : ZMod p | f.eval x = 0} : Set (ZMod p)).ncard ≤ f.natDegree :=
  (polynomialRootBoundByDegree f hf).2

private theorem unitsRootBound {R : Type*} [Field R] {d : ℕ} (hd : 0 < d) :
    (roots Rˣ d).Finite ∧ (roots Rˣ d).ncard ≤ d := by
  classical
  let f : R[X] := X ^ d - C 1
  have deg : f.natDegree = d := Polynomial.natDegree_X_pow_sub_C 1
  have hf : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at deg
    exact hd.ne' deg.symm
  let S : Set R := {x | f.eval x = 0}
  obtain ⟨finite, count⟩ : S.Finite ∧ S.ncard ≤ f.natDegree := polynomialRootBoundByDegree f hf
  let cast (x : roots Rˣ d) : S :=
    ⟨x.val.val, by
      change f.eval x.val.val = 0
      have poweq := congrArg Units.val x.property
      simpa only [f, eval_sub, eval_pow, eval_X, eval_C, Units.val_pow_eq_pow_val, Units.val_one,
        sub_eq_zero] using poweq⟩
  have inj : Function.Injective cast := fun x y h =>
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  have : Finite S := finite
  exact ⟨Finite.of_injective cast inj, (Nat.card_le_card_of_injective cast inj).trans (deg ▸ count)⟩

-- grp.foundations.primitive-root-mod-p.proof-root-bound-then-count
theorem primeUnitsCyclicByRootBound {p : ℕ} [Fact p.Prime] :
    IsCyclic (ZMod p)ˣ ∧ Fintype.card (ZMod p)ˣ = p - 1 := by
  classical
  have h : ∀ d ∈ (Fintype.card (ZMod p)ˣ).divisors, (roots (ZMod p)ˣ d).ncard ≤ d :=
    fun d hd => (unitsRootBound (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) Fintype.card_pos)).2
  exact ⟨((cyclicCriteriaBySqueeze (G := (ZMod p)ˣ)).out 4 1).mp h,
    (ZMod.card_units_eq_totient p).trans (Nat.totient_prime (Fact.out : p.Prime))⟩

-- grp.foundations.primitive-root-mod-p.proof-element-of-maximal-order
theorem primeUnitsCyclicByLargestOrder {p : ℕ} [Fact p.Prime] :
    IsCyclic (ZMod p)ˣ ∧ Fintype.card (ZMod p)ˣ = p - 1 := by
  classical
  let U := (ZMod p)ˣ
  obtain ⟨a, max⟩ := Finite.exists_max (fun x : U => orderOf x)
  let m := orderOf a
  have hm : 0 < m := orderOf_pos a
  have divides (b : U) : orderOf b ∣ m := by
    obtain ⟨c, _, hc⟩ := (Commute.all a b).exists_orderOf_eq_lcm U
    have largest := max c
    rw [hc] at largest
    have eq : m.lcm (orderOf b) = m := Nat.le_antisymm largest
      (Nat.le_of_dvd (Nat.lcm_pos hm (orderOf_pos b)) (Nat.dvd_lcm_left _ _))
    exact eq ▸ Nat.dvd_lcm_right m (orderOf b)
  have every : roots U m = Set.univ :=
    Set.eq_univ_of_forall (fun b => orderOf_dvd_iff_pow_eq_one.mp (divides b))
  have le : (roots U m).ncard ≤ m := (unitsRootBound hm).2
  rw [every, Set.ncard_univ] at le
  have reverse : m ≤ Nat.card U :=
    Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard a)
  have equal := Nat.le_antisymm reverse le
  exact ⟨isCyclic_of_orderOf_eq_card a equal,
    (ZMod.card_units_eq_totient p).trans (Nat.totient_prime (Fact.out : p.Prime))⟩

private def residuesSolving (n d b : ℕ) : Finset ℕ :=
  (range n).filter (fun x => x ^ d % n = b % n)

-- grp.foundations.pair-square-roots-of-one-mod-7-and-mod-8
-- grp.foundations.eg-solution-counts-mod-7-8-15
theorem modularRootLists :
    ([1, 2, 3, 6].map fun d => residuesSolving 7 d 1) =
      [{1}, {1, 6}, {1, 2, 4}, {1, 2, 3, 4, 5, 6}] ∧
    ([1, 2, 4].map fun d => residuesSolving 8 d 1) = [{1}, {1, 3, 5, 7}, {1, 3, 5, 7}] ∧
    ([1, 2, 4, 8].map fun d => residuesSolving 15 d 1) =
      [{1}, {1, 4, 11, 14}, {1, 2, 4, 7, 8, 11, 13, 14}, {1, 2, 4, 7, 8, 11, 13, 14}] := by
  decide

private def vectorMul (a b : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def vectorPowers (a : ZMod 3 × ZMod 3) : ℕ → ZMod 3 × ZMod 3
  | 0 => (1, 0)
  | k + 1 => vectorMul (vectorPowers a k) a

-- grp.foundations.eg-units-of-the-field-with-nine-elements
theorem nineElementFieldNorm (a b : ZMod 3) :
    vectorMul (a, b) (a, -b) = (a ^ 2 + b ^ 2, 0) := by
  ext <;> simp only [vectorMul, mul_neg, sub_neg_eq_add] <;> ring

theorem nineElementFieldNonzeroNorm :
    ∀ a b : ZMod 3, a ≠ 0 ∨ b ≠ 0 → a ^ 2 + b ^ 2 ≠ 0 := by decide

theorem nineElementFieldGeneratorPowers :
    (List.range 8).map (fun i => vectorPowers (1, 1) (i + 1)) =
      [(1, 1), (0, 2), (1, 2), (2, 0), (2, 2), (0, 1), (2, 1), (1, 0)] := by
  decide

private def unitHasFullOrder (n g : ℕ) : Bool :=
    let m := n.totient
  (List.range m).all fun k => k == 0 || g ^ k % n != 1 % n

private def generatorsByOrder (n : ℕ) : List ℕ :=
  (List.range n).filter fun g => decide (n.Coprime g) && unitHasFullOrder n g

-- grp.foundations.eg-generators-mod-small-primes
theorem smallPrimeGenerators :
    [7, 11, 13, 17, 19, 23].map generatorsByOrder =
      [[3, 5], [2, 6, 7, 8], [2, 6, 7, 11], [3, 5, 6, 7, 10, 11, 12, 14],
       [2, 3, 10, 13, 14, 15], [5, 7, 10, 11, 14, 15, 17, 19, 20, 21]] := by
  decide

theorem leastPrimitiveRootTests :
    (2 ^ 3 : ℕ) % 7 = 1 ∧ (3 ^ 3 : ℕ) % 7 = 6 ∧ (3 ^ 2 : ℕ) % 7 = 2 ∧
    (2 ^ 5 : ℕ) % 11 = 10 ∧ (2 ^ 2 : ℕ) % 11 = 4 ∧
    (2 ^ 6 : ℕ) % 13 = 12 ∧ (2 ^ 4 : ℕ) % 13 = 3 ∧
    (2 ^ 8 : ℕ) % 17 = 1 ∧ (3 ^ 8 : ℕ) % 17 = 16 ∧
    (2 ^ 9 : ℕ) % 19 = 18 ∧ (2 ^ 6 : ℕ) % 19 = 7 ∧
    (2 ^ 11 : ℕ) % 23 = 1 ∧ (3 ^ 11 : ℕ) % 23 = 1 ∧ (4 ^ 11 : ℕ) % 23 = 1 ∧
    (5 ^ 11 : ℕ) % 23 = 22 ∧ (5 ^ 2 : ℕ) % 23 = 2 := by decide

-- grp.foundations.false-units-mod-n-cyclic
theorem factorStepFailsModEight : (8 : ℤ) ∣ (3 - 1) * (3 + 1) ∧
    ¬ ((8 : ℤ) ∣ 3 - 1) ∧ ¬ ((8 : ℤ) ∣ 3 + 1) := by decide

theorem earlyCompositeUnitGroups :
    ((List.range 40).map (· + 1)).filter (fun n => (generatorsByOrder n).isEmpty) =
      [8, 12, 15, 16, 20, 21, 24, 28, 30, 32, 33, 35, 36, 39, 40] := by
  decide

-- grp.foundations.eg-square-roots-of-minus-one-in-q8
theorem quaternionEightRoots :
    let minusOne : QuaternionGroup 2 := .a 2
    ((univ : Finset (QuaternionGroup 2)).filter (fun x => x ^ 2 = minusOne)) =
      {.a 1, .a 3, .xa 0, .xa 1, .xa 2, .xa 3} ∧
    ((univ : Finset (QuaternionGroup 2)).filter (fun x => x ^ 2 = 1)) = {1, minusOne} ∧
    (∀ x : QuaternionGroup 2, x ^ 4 = 1) := by decide

theorem imaginaryQuaternionSquares (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (⟨0, a, b, c⟩ : Quaternion ℝ) ^ 2 = -1 := by
  ext
  · rw [pow_two, Quaternion.re_mul, QuaternionAlgebra.re_neg, Quaternion.re_one]
    dsimp only
    nlinarith
  · simp [pow_two, mul_comm b c]
  · simp [pow_two, add_comm, mul_comm a c]
  · simp [pow_two, mul_comm a b]

-- grp.foundations.false-prime-exponents-suffice
theorem quaternionEightNotCyclic : ¬ IsCyclic (QuaternionGroup 2) := by
  intro hc
  have count := cyclicRootCount hc 4
  have all : roots (QuaternionGroup 2) 4 = Set.univ :=
    Set.eq_univ_of_forall quaternionEightRoots.2.2
  rw [all, Set.ncard_univ, Nat.card_eq_fintype_card, QuaternionGroup.card] at count
  norm_num at count

-- grp.foundations.false-finite-subgroup-of-division-ring
theorem quaternionRootDoesNotSplit :
    let i : Quaternion ℚ := ⟨0, 1, 0, 0⟩
    let j : Quaternion ℚ := ⟨0, 0, 1, 0⟩
    let k : Quaternion ℚ := ⟨0, 0, 0, 1⟩
    j ^ 2 + 1 = 0 ∧ (j - i) * (j + i) = (-2 : ℚ) • k ∧ (-2 : ℚ) • k ≠ 0 := by
  dsimp only
  constructor
  · ext <;> norm_num [pow_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  constructor
  · ext <;> norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · intro h
    have := congrArg QuaternionAlgebra.imK h
    norm_num at this

-- grp.foundations.false-counting-criterion-infinite, the rational witness
theorem rationalAdditiveFewRoots (d : ℕ) (hd : 0 < d) :
    ({x : ℚ | d • x = 0} : Set ℚ) = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, nsmul_eq_mul, Set.mem_singleton_iff]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hd.ne'),
    fun h => by rw [h, mul_zero]⟩

theorem rationalAdditiveNotCyclic : ¬ IsAddCyclic ℚ := by
  intro h
  obtain ⟨a, ha⟩ := h.exists_generator
  have nonzero : a ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha 1)
    rw [hz, zsmul_zero] at hk
    norm_num at hk
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha (a / 2))
  rw [zsmul_eq_mul] at hk
  have eq : (k : ℚ) = 1 / 2 := by
    apply mul_right_cancel₀ nonzero
    rw [hk]
    ring
  have double : ((2 * k : ℤ) : ℚ) = 1 := by push_cast; linarith
  have impossible : 2 * k = 1 := by exact_mod_cast double
  omega

-- grp.foundations.false-few-solutions-give-an-element
theorem kleinFourCounterexample :
    let V := Multiplicative (ZMod 2 × ZMod 2)
    Fintype.card V = 4 ∧ (∀ x : V, x ^ 4 = 1) ∧ (∀ x : V, x ^ 2 = 1) := by decide


-- grp.foundations.at-most-phi-elements-of-order-d.proof-solutions-fill-one-cyclic-subgroup, Part 2
theorem orderCountZeroOrTotientOfFiniteRoots {d : ℕ} (bound : (roots G d).ncard ≤ d)
    (hfinite : (roots G d).Finite) :
    let E : Set G := {x | orderOf x = d}
    E.ncard = 0 ∨ E.ncard = d.totient := by
  classical
  by_cases exist : ∃ a : G, orderOf a = d
  · obtain ⟨a, ha⟩ := exist
    have rootEq := rootsArePowers ha bound hfinite
    have hfin : (zpowers a : Set G).Finite := by rwa [rootEq]
    let : Finite (zpowers a) := hfin
    let : Fintype (zpowers a) := Fintype.ofFinite _
    have cardH := (Nat.card_zpowers a).trans ha
    let E : Set G := {x | orderOf x = d}
    let P : Set (zpowers a) := {x | orderOf x = Nat.card (zpowers a)}
    have subset (x : G) (hx : x ∈ E) : x ∈ zpowers a := by
      change x ∈ (zpowers a : Set G)
      rw [rootEq]
      exact hx ▸ pow_orderOf_eq_one x
    let equiv : E ≃ P :=
      { toFun := fun x => ⟨⟨x.val, subset x.val x.property⟩,
          (Subgroup.orderOf_mk x.val _).trans (x.property.trans cardH.symm)⟩
        invFun := fun x => ⟨x.val.val,
          (Subgroup.orderOf_coe x.val).trans (x.property.trans cardH)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    right
    change E.ncard = d.totient
    rw [Set.ncard_congr' equiv]
    let : Fintype P := Fintype.ofFinite P
    have count : P.ncard = #{x : zpowers a | orderOf x = Nat.card (zpowers a)} := by
      rw [Set.ncard_eq_toFinset_card']
      congr
      ext x
      simp [P]
    rw [count, generatorsCountByExponents (zpowersIsCyclic a), cardH]
  · have empty : {x : G | orderOf x = d} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => exist ⟨x, hx⟩)
    simp [empty]

theorem rootBoundOfIntegerPolynomial {p : ℕ} [Fact p.Prime] (f : ℤ[X])
    (hlead : ¬ (p : ℤ) ∣ f.leadingCoeff) :
    let fbar := f.map (Int.castRingHom (ZMod p))
    ({x : ZMod p | fbar.eval x = 0} : Set (ZMod p)).ncard ≤ f.natDegree := by
  let fbar := f.map (Int.castRingHom (ZMod p))
  have hlead' : (f.leadingCoeff : ZMod p) ≠ 0 :=
    fun h => hlead ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have heq : fbar.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hlead')
  have hfbar : fbar ≠ 0 := by
    intro hz
    have h := congrArg (fun q : (ZMod p)[X] => q.coeff f.natDegree) hz
    rw [Polynomial.coeff_zero] at h
    exact hlead' (by simpa [fbar, Polynomial.coeff_map, Polynomial.coeff_natDegree] using h)
  exact (rootBoundModPrimeBySplitting fbar hfbar).trans_eq heq

-- grp.foundations.false-prime-exponents-suffice
theorem quaternionEightPrimeRootBound (p : ℕ) (hp : p.Prime) :
    (roots (QuaternionGroup 2) p).ncard ≤ p := by
  rcases eq_or_ne p 2 with rfl | hne
  · let pairs : Finset (QuaternionGroup 2) := {1, QuaternionGroup.a 2}
    have eq : roots (QuaternionGroup 2) 2 = (pairs : Set (QuaternionGroup 2)) := by
      change roots (QuaternionGroup 2) 2 =
        (({1, QuaternionGroup.a 2} : Finset (QuaternionGroup 2)) : Set (QuaternionGroup 2))
      rw [← quaternionEightRoots.2.1]
      ext x
      simp [roots]
    rw [eq, Set.ncard_coe_finset]
    exact Finset.card_le_two
  · have hcop : p.Coprime 4 := (hp.coprime_iff_not_dvd).mpr (by
      intro h
      have hd : p ∣ 2 ^ 2 := h
      exact hne (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one))
    have eq : roots (QuaternionGroup 2) p = {1} := by
      ext x
      change x ^ p = 1 ↔ x = 1
      refine ⟨fun h => orderOf_eq_one_iff.mp ?_, fun h => by simp [h]⟩
      have hdiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
        (orderOf_dvd_of_pow_eq_one (quaternionEightRoots.2.2 x))
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ hdiv)
    rw [eq, Set.ncard_singleton]
    exact hp.one_lt.le

private def powerResidues (n k : ℕ) : Finset ℕ :=
  ((range n).filter (n.Coprime ·)).image (fun x => x ^ k % n)

-- x.grp.foundations.cyclic-by-counting.11, Part (d)
theorem squaresModThirteen :
    powerResidues 13 2 = {1, 3, 4, 9, 10, 12} ∧ residuesSolving 13 2 12 = {5, 8} := by decide

-- x.grp.foundations.cyclic-by-counting.12, Part (b)
def translatePowerRootFiber {A : Type*} [CommGroup A] (k : ℕ) (x₀ : A) :
    {x : A // x ^ k = x₀ ^ k} ≃ roots A k :=
  { toFun := fun x => ⟨x.val * x₀⁻¹, by
      change (x.val * x₀⁻¹) ^ k = 1
      rw [mul_pow, inv_pow, x.property, mul_inv_cancel]⟩
    invFun := fun y => ⟨x₀ * y.val, by
      rw [mul_pow]
      change x₀ ^ k * y.val ^ k = x₀ ^ k
      rw [show y.val ^ k = 1 from y.property, mul_one]⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp) }

theorem translatePowerRootFiberCount {A : Type*} [CommGroup A] [Fintype A]
    (hcyc : IsCyclic A) (k : ℕ) (x₀ : A) :
    ({x : A | x ^ k = x₀ ^ k} : Set A).ncard = k.gcd (Fintype.card A) :=
  (Set.ncard_congr' (translatePowerRootFiber k x₀)).trans (cyclicRootCount hcyc k)

-- x.grp.foundations.cyclic-by-counting.12, Part (d)
theorem cubesAndFourthPowers :
    powerResidues 13 3 = {1, 5, 8, 12} ∧
    powerResidues 11 3 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} ∧
    powerResidues 13 4 = {1, 3, 9} := by decide

-- x.grp.foundations.cyclic-by-counting.14, Part (a)
theorem finiteComplexSubgroupIsAllRoots (H : Subgroup ℂˣ) [Fintype H] :
    IsCyclic H ∧ (Set.range (fun x : H => x.val.val)) =
      {z : ℂ | z ^ Fintype.card H = 1} := by
  classical
  have rootsInSubgroup (d : ℕ) (hd : 0 < d) : (roots H d).ncard ≤ d := by
    let cast (x : roots H d) : roots ℂˣ d :=
      ⟨x.val.val, by exact congrArg Subtype.val x.property⟩
    have inj : Function.Injective cast := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : roots ℂˣ d => z.val) h))
    obtain ⟨hf, hle⟩ := unitsRootBound (R := ℂ) hd
    let : Finite (roots ℂˣ d) := hf
    exact (Nat.card_le_card_of_injective cast inj).trans hle
  have cyclic : IsCyclic H :=
    ((cyclicCriteriaBySqueeze (G := H)).out 3 1).mp rootsInSubgroup
  refine ⟨cyclic, ?_⟩
  let n := Fintype.card H
  let P : ℂ[X] := X ^ n - C 1
  let S : Set ℂ := {z | P.eval z = 0}
  have eq : S = {z : ℂ | z ^ n = 1} := by ext z; simp [S, P, sub_eq_zero]
  have deg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C 1
  have nonzero : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at deg
    exact Fintype.card_ne_zero deg.symm
  obtain ⟨hfinite, hle⟩ : S.Finite ∧ S.ncard ≤ P.natDegree := polynomialRootBoundByDegree P nonzero
  rw [deg] at hle
  rw [← eq]
  have injective : Function.Injective (fun x : H => x.val.val) := fun _ _ h =>
    Subtype.ext (Units.ext h)
  apply Set.eq_of_subset_of_ncard_le _ (by rwa [Set.ncard_range_of_injective injective,
    Nat.card_eq_fintype_card]) hfinite
  rintro _ ⟨x, rfl⟩
  rw [eq]
  have h := congrArg (fun y : H => y.val.val) (pow_card_eq_one (x := x))
  exact h

-- x.grp.foundations.cyclic-by-counting.15
theorem quaternionFactorizationHoldsExactlyInComplexPlane (s a b c : ℝ) :
    let x : Quaternion ℝ := ⟨s, a, b, c⟩
    let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    (x - i) * (x + i) = x ^ 2 + 1 ↔ b = 0 ∧ c = 0 := by
  dsimp only
  constructor
  · intro h
    have hb := congrArg QuaternionAlgebra.imK h
    have hc := congrArg QuaternionAlgebra.imJ h
    simp [pow_two] at hb hc
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    ext <;> simp [pow_two] <;> ring

-- x.grp.foundations.cyclic-by-counting.18, Part (a)
theorem squareRootsCompositeExamples :
    [8, 12, 15, 24].map (fun n => residuesSolving n 2 1) =
      [{1, 3, 5, 7}, {1, 5, 7, 11}, {1, 4, 11, 14}, {1, 5, 7, 11, 13, 17, 19, 23}] := by decide

end
section ExerciseChecks

open Finset Subgroup

private theorem exercisesOrderFromDivisors {M : Type*} [Monoid M] (x : M) (n : ℕ)
    (period : x ^ n = 1) (positive : 0 < n)
    (reject : ∀ i : Fin n, 0 < i.val → i.val ∣ n → x ^ i.val ≠ 1) : orderOf x = n := by
  have divides := orderOf_dvd_of_pow_eq_one period
  have pos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, period⟩)
  have bound := Nat.le_of_dvd positive divides
  by_contra neq
  exact reject ⟨orderOf x, lt_of_le_of_ne bound neq⟩ pos divides (pow_orderOf_eq_one x)

private def exerciseUnitRoots (n d : ℕ) : List ℕ :=
  (List.range n).filter (fun a => n.Coprime a ∧ a ^ d % n = 1)

-- x.grp.foundations.cyclic-by-counting.01
theorem exerciseModularRootTables :
    ([1, 2, 3, 6] : List ℕ).map (exerciseUnitRoots 9) =
      [[1], [1, 8], [1, 4, 7], [1, 2, 4, 5, 7, 8]] ∧
    ([1, 2, 4] : List ℕ).map (exerciseUnitRoots 12) =
      [[1], [1, 5, 7, 11], [1, 5, 7, 11]] ∧
    ([1, 2, 4, 8] : List ℕ).map (exerciseUnitRoots 16) =
      [[1], [1, 7, 9, 15], [1, 3, 5, 7, 9, 11, 13, 15], [1, 3, 5, 7, 9, 11, 13, 15]] := by
  decide

theorem exerciseUnitPowersModuloNine :
    (List.range 6).map (fun k => (2 : ZMod 9) ^ (k + 1)) = [2, 4, 8, 7, 5, 1] ∧
    (List.range 6).map (fun k => (5 : ZMod 9) ^ (k + 1)) = [5, 7, 8, 4, 2, 1] := by
  decide

private def exercisePassesPrimeTests (p : ℕ) (q : List ℕ) (g : ℕ) : Bool :=
  q.all (fun r => g ^ ((p - 1) / r) % p != 1)

-- x.grp.foundations.cyclic-by-counting.02
theorem exercisePrimeTestsForLeastPrimitiveRoots :
    (List.range' 2 1).filter (exercisePassesPrimeTests 29 [2, 7]) = [2] ∧
    (List.range' 2 2).filter (exercisePassesPrimeTests 31 [2, 3, 5]) = [3] ∧
    (List.range' 2 1).filter (exercisePassesPrimeTests 37 [2, 3]) = [2] ∧
    (List.range' 2 5).filter (exercisePassesPrimeTests 41 [2, 5]) = [6] ∧
    ([28, 30, 36, 40] : List ℕ).map Nat.totient = [12, 8, 12, 16] := by decide

theorem exercisePrimitiveRootsModuloThirtyOne :
    (List.range' 1 30).filter (fun k => Nat.Coprime 30 k) = [1, 7, 11, 13, 17, 19, 23, 29] ∧
    ([1, 7, 11, 13, 17, 19, 23, 29] : List ℕ).map (fun k => (3 : ZMod 31) ^ k) =
      [3, 17, 13, 24, 22, 12, 11, 21] := by decide

-- x.grp.foundations.cyclic-by-counting.03(a)
theorem exerciseQuaternionPrimeRootCounts :
    (#{x : QuaternionGroup 2 | x ^ 2 = 1} = 2) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ x : QuaternionGroup 2, x ^ p = 1 ↔ x = 1) ∧
    (∀ x : QuaternionGroup 2, orderOf x ≠ 8) := by
  have fourth : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
  refine ⟨by decide, ?_, ?_⟩
  · intro p hp notTwo x
    refine ⟨fun root => orderOf_eq_one_iff.mp ?_, fun h => by simp [h]⟩
    have d4 := orderOf_dvd_of_pow_eq_one (fourth x)
    have dp := orderOf_dvd_of_pow_eq_one root
    have c : p.Coprime 4 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro divides
      have d2 : p ∣ 2 := (hp.dvd_mul.mp (show p ∣ 2 * 2 from divides)).elim id id
      exact notTwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d2)
    exact Nat.dvd_one.mp (c.gcd_eq_one ▸ Nat.dvd_gcd dp d4)
  · intro x ho
    have divides := orderOf_dvd_of_pow_eq_one (fourth x)
    rw [ho] at divides
    exact (by decide : ¬ (8 : ℕ) ∣ 4) divides

-- x.grp.foundations.cyclic-by-counting.03(d)
theorem exerciseGeneratorFromTopOrderCount {G : Type*} [Group G] [Finite G]
    (h : Nat.card {x : G // orderOf x = Nat.card G} = (Nat.card G).totient) : IsCyclic G := by
  have positive : 0 < Nat.card {x : G // orderOf x = Nat.card G} := by
    rw [h]
    exact Nat.totient_pos.mpr Nat.card_pos
  obtain ⟨x⟩ := Nat.card_pos_iff.mp positive |>.1
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  exact ⟨x.val, Subgroup.eq_top_of_card_eq (zpowers x.val) (by rw [Nat.card_zpowers, x.property])⟩

-- x.grp.foundations.cyclic-by-counting.03(e,f)
theorem exerciseSquareRootsInS3AndV4 :
    (#{x : Equiv.Perm (Fin 3) | x ^ 2 = 1} = 4) ∧
    orderOf (Equiv.swap (0 : Fin 3) 1) = 2 ∧
    (#{x : Multiplicative (ZMod 2 × ZMod 2) | x ^ 2 = 1} = 4) := by
  refine ⟨by decide, ?_, by decide⟩
  exact exercisesOrderFromDivisors _ _ (by decide) (by decide) (by decide)

-- x.grp.foundations.cyclic-by-counting.04(a,b)
theorem exerciseOrderOfTwoModuloPrimes :
    orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 5) = 4 ∧ orderOf (2 : ZMod 7) = 3 ∧
    orderOf (2 : ZMod 11) = 10 ∧ orderOf (2 : ZMod 13) = 12 ∧ orderOf (2 : ZMod 17) = 8 ∧
    orderOf (2 : ZMod 19) = 18 ∧ orderOf (2 : ZMod 23) = 11 ∧
    orderOf (2 : ZMod 29) = 28 ∧ orderOf (2 : ZMod 31) = 5 := by
  repeat' apply And.intro
  all_goals exact exercisesOrderFromDivisors _ _ (by decide) (by decide) (by decide)

theorem exerciseOrdersOfDisplayedPowers :
    orderOf ((2 : ZMod 19) ^ (18 / 6)) = 6 ∧
    orderOf ((2 : ZMod 13) ^ (12 / 4)) = 4 ∧
    orderOf ((3 : ZMod 31) ^ (30 / 10)) = 10 ∧
    (2 : ZMod 19) ^ 3 = 8 ∧ (2 : ZMod 13) ^ 3 = 8 ∧ (3 : ZMod 31) ^ 3 = 27 := by
  repeat' apply And.intro
  · rw [orderOf_pow' _ (by decide), exerciseOrderOfTwoModuloPrimes.2.2.2.2.2.2.1]
    decide
  · rw [orderOf_pow' _ (by decide), exerciseOrderOfTwoModuloPrimes.2.2.2.2.1]
    decide
  · have three : orderOf (3 : ZMod 31) = 30 :=
      exercisesOrderFromDivisors _ _ (by decide) (by decide) (by decide)
    rw [orderOf_pow' _ (by decide), three]
    decide
  all_goals decide

-- x.grp.foundations.cyclic-by-counting.04(c), compute the indicated order by the power formula.
theorem exerciseOrderByPowerOfGenerator {G : Type*} [Group G] (g : G) (finite : IsOfFinOrder g)
    {d : ℕ} (hd : d ∣ orderOf g) : orderOf (g ^ (orderOf g / d)) = d := by
  have pos := orderOf_pos_iff.mpr finite
  rw [IsOfFinOrder.orderOf_pow _ _ finite, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd pos.ne']

-- x.grp.foundations.cyclic-by-counting.03(b,c)
theorem exerciseCountingCriterionDirections {G : Type*} [Group G] [Fintype G] :
    ((∀ d ∈ (Fintype.card G).divisors, (roots G d).ncard ≤ d) → IsCyclic G) ∧
    (IsCyclic G → ∀ d : ℕ, (roots G d).ncard = d.gcd (Fintype.card G)) := by
  refine ⟨?_, fun hc d => cyclicRootCount hc d⟩
  intro h
  exact ((cyclicCriteriaBySqueeze (G := G)).out 4 1).mp h

-- x.grp.foundations.cyclic-by-counting.04(c)
theorem exerciseNumberOfOrdersInPrimeUnits {p d : ℕ} [Fact p.Prime] (hd : d ∣ p - 1) :
    (by classical exact #{a : (ZMod p)ˣ | orderOf a = d}) = d.totient := by
  classical
  let : IsCyclic (ZMod p)ˣ := primeUnitsCyclicByRootBound.1
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  exact IsCyclic.card_orderOf_eq_totient (hcard.symm ▸ hd)

-- x.grp.foundations.cyclic-by-counting.05, the proof's ordered implications.
theorem exerciseArrangeTheSqueeze {G : Type*} [Group G] [Fintype G]
    (h : ∀ d ∈ (Fintype.card G).divisors, (roots G d).ncard ≤ d) : IsCyclic G := by
  apply (orderCountSqueeze (G := G) ?_).1
  intro d hd
  rcases orderCountZeroOrTotient (h d hd) with zero | exactCount
  · rw [zero]
    exact Nat.zero_le _
  · rw [exactCount]

-- x.grp.foundations.cyclic-by-counting.06, Euclid's rule and the fact that the factors differ by two.
theorem exerciseIntegerProductRule {m : ℕ} (hm : 1 < m) :
    (∀ a b : ℤ, (m : ℤ) ∣ a * b → (m : ℤ) ∣ a ∨ (m : ℤ) ∣ b) ↔ m.Prime := by
  refine ⟨?_, fun hp a b h => (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h⟩
  intro rule
  apply Nat.prime_def_lt.mpr
  refine ⟨hm, fun u hu huv => ?_⟩
  obtain ⟨v, eq⟩ := huv
  have pos : 0 < v := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at eq
    omega
  have divides : (m : ℤ) ∣ (u : ℤ) * (v : ℤ) := by
    exact_mod_cast (show m ∣ u * v from eq ▸ dvd_rfl)
  rcases rule u v divides with h | h
  · have hd : m ∣ u := by exact_mod_cast h
    have upos : 0 < u := by
      by_contra! hu'
      simp [Nat.eq_zero_of_le_zero hu'] at eq
      omega
    exact False.elim ((not_le_of_gt hu) (Nat.le_of_dvd upos hd))
  · have hd : m ∣ v := by exact_mod_cast h
    have hmv := Nat.le_of_dvd pos hd
    by_contra! hne
    have hu₂ : 2 ≤ u := by
      by_contra! small
      have zero : u = 0 := by omega
      simp [zero] at eq
      omega
    have hmul := Nat.mul_le_mul_right v hu₂
    omega

private theorem exerciseGcdNine {z : ℤ} (notThree : ¬ (3 : ℤ) ∣ z) : Int.gcd 9 z = 1 := by
  rw [Int.gcd_def]
  change Nat.Coprime (3 ^ 2) z.natAbs
  apply (Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ)) _ _).mpr
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro d
  exact notThree (Int.natCast_dvd.mpr d)

theorem exerciseNineProductOfConsecutiveOddOffsets (x : ℤ)
    (divides : (9 : ℤ) ∣ (x - 1) * (x + 1)) :
    (9 : ℤ) ∣ x - 1 ∨ (9 : ℤ) ∣ x + 1 := by
  have h3 := (by decide : (3 : ℤ) ∣ 9).trans divides
  have prime3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  rcases prime3.dvd_mul.mp h3 with left | right
  · left
    apply Int.dvd_of_dvd_mul_left_of_gcd_one divides
    apply exerciseGcdNine
    intro both
    have d := dvd_sub both left
    have eq : x + 1 - (x - 1) = 2 := by ring
    rw [eq] at d
    exact (by decide : ¬ (3 : ℤ) ∣ 2) d
  · right
    apply Int.dvd_of_dvd_mul_right_of_gcd_one divides
    apply exerciseGcdNine
    intro both
    have d := dvd_sub right both
    have eq : x + 1 - (x - 1) = 2 := by ring
    rw [eq] at d
    exact (by decide : ¬ (3 : ℤ) ∣ 2) d

theorem exerciseEightFactorCounterexamples :
    ((8 : ℤ) ∣ (3 - 1) * (3 + 1) ∧ ¬ (8 : ℤ) ∣ 3 - 1 ∧ ¬ (8 : ℤ) ∣ 3 + 1) ∧
    ((8 : ℤ) ∣ (5 - 1) * (5 + 1) ∧ ¬ (8 : ℤ) ∣ 5 - 1 ∧ ¬ (8 : ℤ) ∣ 5 + 1) ∧
    ((9 : ℤ) ∣ 3 * 3 ∧ ¬ (9 : ℤ) ∣ 3) := by decide

-- x.grp.foundations.cyclic-by-counting.07
theorem exerciseFewRootsFromUniqueCyclicSubgroups {G : Type*} [Group G] [Fintype G]
    (unique : ∀ k, ∀ H K : Subgroup G, Nat.card H = k → Nat.card K = k →
      IsCyclic H → IsCyclic K → H = K) (d : ℕ) (hd : 0 < d) : (roots G d).ncard ≤ d := by
  classical
  let R := (univ : Finset G).filter (fun x => x ^ d = 1)
  have rootsEq : roots G d = (R : Set G) := by ext x; simp [R, roots]
  have partition := Finset.card_eq_sum_card_fiberwise
    (f := orderOf) (s := R) (t := d.divisors) (by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨orderOf_dvd_iff_pow_eq_one.mpr (Finset.mem_filter.mp hx).2, hd.ne'⟩)
  rw [rootsEq, Set.ncard_coe_finset, partition]
  conv_rhs => rw [← Nat.sum_totient d]
  apply Finset.sum_le_sum
  intro k hk
  apply le_trans _ (orderCountFromUniqueCyclic k (unique k))
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

-- x.grp.foundations.cyclic-by-counting.08, reduce to linear congruences in the exponent.
theorem exerciseExponentEquationThirteen (a t b : ℕ) :
    ((2 : ZMod 13) ^ t) ^ a = (2 : ZMod 13) ^ b ↔ t * a ≡ b [MOD 12] := by
  have n : orderOf (2 : ZMod 13) = 12 := exerciseOrderOfTwoModuloPrimes.2.2.2.2.1
  have finite : IsOfFinOrder (2 : ZMod 13) := orderOf_pos_iff.mp (by omega)
  rw [← pow_mul, finite.pow_eq_pow_iff_modEq, n]

theorem exercisePowersAndCongruencesThirteen :
    (List.range 12).map (fun k => (2 : ZMod 13) ^ k) = [1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7] ∧
    (List.range 12).filter (fun t => 5 * t % 12 = 11) = [7] ∧
    (List.range 12).filter (fun t => 4 * t % 12 = 4) = [1, 4, 7, 10] ∧
    (List.range 12).filter (fun t => 3 * t % 12 = 1) = [] ∧
    (List.range 12).filter (fun t => 2 * t % 12 = 10) = [5, 11] ∧
    ([7] : List ℕ).map (fun t => (2 : ZMod 13) ^ t) = [11] ∧
    ([1, 4, 7, 10] : List ℕ).map (fun t => (2 : ZMod 13) ^ t) = [2, 3, 11, 10] ∧
    ([5, 11] : List ℕ).map (fun t => (2 : ZMod 13) ^ t) = [6, 7] := by decide

-- x.grp.foundations.cyclic-by-counting.09(a), keep the generators of the second subgroup.
theorem exerciseRootCountFromTwoCyclicSubgroups {G : Type*} [Group G] {a b : G}
    {d : ℕ} (hd : 0 < d) (ha : orderOf a = d) (hb : orderOf b = d)
    (different : zpowers a ≠ zpowers b) : ((d + d.totient : ℕ) : ℕ∞) ≤ (roots G d).encard := by
  classical
  let A := zpowers a
  let B := zpowers b
  let S : Set G := {x | x ∈ B ∧ orderOf x = d}
  have ca : Nat.card A = d := (Nat.card_zpowers a).trans ha
  have cb : Nat.card B = d := (Nat.card_zpowers b).trans hb
  have fa : (A : Set G).Finite := by
    let : Finite A := Nat.finite_of_card_ne_zero (ca.symm ▸ hd.ne')
    exact Set.toFinite _
  have fb : (B : Set G).Finite := by
    let : Finite B := Nat.finite_of_card_ne_zero (cb.symm ▸ hd.ne')
    exact Set.toFinite _
  have fS := fb.subset (show S ⊆ (B : Set G) from fun _ hx => hx.1)
  have genCount : S.ncard = d.totient := by
    let : Fintype B := fb.fintype
    let identify : S ≃ {x : B // orderOf x = Nat.card B} :=
      ⟨fun x => ⟨⟨x.val, x.property.1⟩, by
        rw [cb]; exact (Subgroup.orderOf_coe _).symm.trans x.property.2⟩,
       fun x => ⟨x.val.val, x.val.property, (Subgroup.orderOf_coe _).trans (x.property.trans cb)⟩,
       fun _ => rfl, fun _ => rfl⟩
    change Nat.card S = d.totient
    rw [Nat.card_congr identify, Nat.card_eq_fintype_card, Fintype.card_subtype,
      generatorsCountByExponents (isCyclic_zpowers b), cb]
  have disjoint : Disjoint (A : Set G) S := by
    refine Set.disjoint_left.mpr ?_
    intro x hxa hxs
    have subA : (zpowers x : Set G) ⊆ (A : Set G) := zpowers_le.mpr hxa
    have subB : (zpowers x : Set G) ⊆ (B : Set G) := zpowers_le.mpr hxs.1
    have eqA : (zpowers x : Set G) = (A : Set G) := Set.eq_of_subset_of_ncard_le subA
      (by change Nat.card A ≤ Nat.card (zpowers x); rw [ca, Nat.card_zpowers, hxs.2]) fa
    have eqB : (zpowers x : Set G) = (B : Set G) := Set.eq_of_subset_of_ncard_le subB
      (by change Nat.card B ≤ Nat.card (zpowers x); rw [cb, Nat.card_zpowers, hxs.2]) fb
    exact different (SetLike.coe_injective (eqA.symm.trans eqB))
  have unionIn : (A : Set G) ∪ S ⊆ roots G d := by
    rintro x (inA | inS)
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers inA).trans ha.dvd)
    · exact orderOf_dvd_iff_pow_eq_one.mp inS.2.dvd
  have eA : (A : Set G).encard = (d : ℕ∞) := by
    rw [← fa.cast_ncard_eq]
    exact congrArg (fun n : ℕ => (n : ℕ∞)) ca
  have counts := Set.encard_le_encard unionIn
  rw [Set.encard_union_eq disjoint, eA, ← fS.cast_ncard_eq, genCount] at counts
  simpa only [Nat.cast_add] using counts

-- x.grp.foundations.cyclic-by-counting.09(b), count the union using the overlap.
theorem exerciseRootCountFromIntersection {G : Type*} [Group G] {a b : G}
    {d p : ℕ} (hd : 0 < d) (ha : orderOf a = d) (hb : orderOf b = d)
    (different : zpowers a ≠ zpowers b) (hp : p.Prime)
    (least : ∀ q : ℕ, q.Prime → q ∣ d → p ≤ q) :
    ((2 * d - d / p : ℕ) : ℕ∞) ≤ (roots G d).encard := by
  let A := zpowers a
  let B := zpowers b
  let D := A ⊓ B
  let k := Nat.card D
  have ca : Nat.card A = d := (Nat.card_zpowers a).trans ha
  have cb : Nat.card B = d := (Nat.card_zpowers b).trans hb
  have fa : (A : Set G).Finite := by
    let : Finite A := Nat.finite_of_card_ne_zero (ca.symm ▸ hd.ne')
    exact Set.toFinite _
  have fb : (B : Set G).Finite := by
    let : Finite B := Nat.finite_of_card_ne_zero (cb.symm ▸ hd.ne')
    exact Set.toFinite _
  have kd : k ∣ d := ca ▸ Subgroup.card_dvd_of_le (show D ≤ A from inf_le_left)
  have differentSize : k ≠ d := by
    intro heq
    have left : (D : Set G) = (A : Set G) := Set.eq_of_subset_of_ncard_le inf_le_left
      (by change Nat.card A ≤ k; rw [ca, heq]) fa
    have right : (D : Set G) = (B : Set G) := Set.eq_of_subset_of_ncard_le inf_le_right
      (by change Nat.card B ≤ k; rw [cb, heq]) fb
    exact different (SetLike.coe_injective (left.symm.trans right))
  obtain ⟨q, hq, qd, kq⟩ := Nat.exists_prime_and_dvd_and_dvd_div kd differentSize
  have kBound : k ≤ d / p := by
    have qp := least q hq qd
    have dqpos := Nat.div_pos (Nat.le_of_dvd hd qd) hq.pos
    exact (Nat.le_of_dvd dqpos kq).trans (Nat.div_le_div_left qp hp.pos)
  have counts := Set.ncard_union_add_ncard_inter (A : Set G) (B : Set G) fa fb
  have unionCount : 2 * d - d / p ≤ ((A : Set G) ∪ (B : Set G)).ncard := by
    change ((A : Set G) ∪ (B : Set G)).ncard + k = Nat.card A + Nat.card B at counts
    rw [ca, cb] at counts
    omega
  have unionIn : (A : Set G) ∪ (B : Set G) ⊆ roots G d := by
    rintro x (inA | inB)
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers inA).trans ha.dvd)
    · exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers inB).trans hb.dvd)
  have castBound := ENat.natCast_le_natCast.mpr unionCount
  rw [(fa.union fb).cast_ncard_eq] at castBound
  exact castBound.trans (Set.encard_le_encard unionIn)

open Finset

-- x.grp.foundations.cyclic-by-counting.09(b), compare the bounds by counting multiples.
theorem exerciseTotientBoundFromPrimeMultiples {d p : ℕ} (hp : p.Prime) (pd : p ∣ d) :
    d + d.totient ≤ 2 * d - d / p := by
  let R := Finset.range d
  let P := R.filter (fun k => p ∣ k)
  let C := R.filter (d.Coprime ·)
  have sizeP : P.card = d / p := by
    symm
    rw [← Finset.card_range (d / p)]
    apply Finset.card_bij (fun k _ => p * k)
    · intro k hk
      have eq := Nat.mul_div_cancel' pd
      have lt := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hp.pos
      rw [eq] at lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, dvd_mul_right _ _⟩
    · intro a _ b _ eq
      exact Nat.eq_of_mul_eq_mul_left hp.pos eq
    · intro k hk
      obtain ⟨rng, ⟨u, rfl⟩⟩ := Finset.mem_filter.mp hk
      have le := Finset.mem_range.mp rng
      rw [← Nat.mul_div_cancel' pd] at le
      exact ⟨u, Finset.mem_range.mpr ((Nat.mul_lt_mul_left hp.pos).mp le), rfl⟩
  have disjoint : Disjoint C P := by
    apply Finset.disjoint_left.mpr
    intro k hc hP
    have div := Nat.dvd_gcd pd (Finset.mem_filter.mp hP).2
    have one : d.gcd k = 1 := (Finset.mem_filter.mp hc).2
    exact hp.not_dvd_one (one ▸ div)
  have inside : C ∪ P ⊆ R := by
    apply Finset.union_subset
    · exact Finset.filter_subset _ _
    · exact Finset.filter_subset _ _
  have bound := Finset.card_le_card inside
  rw [Finset.card_union_of_disjoint disjoint, sizeP, show R.card = d from Finset.card_range d] at bound
  change d.totient + d / p ≤ d at bound
  omega

-- x.grp.foundations.cyclic-by-counting.19(b)
theorem quaternionSquareMapFailure :
    let i : QuaternionGroup 2 := QuaternionGroup.a 1
    let j : QuaternionGroup 2 := QuaternionGroup.xa 0
    let k : QuaternionGroup 2 := i * j
    let negOne : QuaternionGroup 2 := QuaternionGroup.a 2
    k ^ 2 = negOne ∧ i ^ 2 = j ^ 2 ∧ i ^ 2 * j ^ 2 = 1 ∧
      (i * j⁻¹) ^ 2 ≠ 1 ∧ negOne ≠ 1 ∧
      (#{x : QuaternionGroup 2 | x ^ 2 = 1} = 2) ∧
      (#{x : QuaternionGroup 2 | x ^ 2 = negOne} = 6) ∧
      ({x ^ 2 | x ∈ (univ : Finset (QuaternionGroup 2))} : Finset _) = {1, negOne} := by
  decide

private theorem advancedOrderFromDivisors {M : Type*} [Monoid M] (x : M) (n : ℕ)
    (period : x ^ n = 1) (positive : 0 < n)
    (reject : ∀ i : Fin n, 0 < i.val → i.val ∣ n → x ^ i.val ≠ 1) : orderOf x = n := by
  have divides := orderOf_dvd_of_pow_eq_one period
  have pos := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, period⟩)
  have bound := Nat.le_of_dvd positive divides
  by_contra neq
  exact reject ⟨orderOf x, lt_of_le_of_ne bound neq⟩ pos divides (pow_orderOf_eq_one x)

-- x.grp.foundations.cyclic-by-counting.20(a)
theorem primitiveLiftOrdersModuloPrimeSquares :
    (orderOf (2 : ZMod 25) = 20 ∧ orderOf (7 : ZMod 25) = 4 ∧ orderOf (12 : ZMod 25) = 20 ∧
      orderOf (17 : ZMod 25) = 20 ∧ orderOf (22 : ZMod 25) = 20) ∧
    (orderOf (2 : ZMod 9) = 6 ∧ orderOf (5 : ZMod 9) = 6 ∧ orderOf (8 : ZMod 9) = 2) ∧
    (orderOf (3 : ZMod 49) = 42 ∧ orderOf (10 : ZMod 49) = 42 ∧ orderOf (17 : ZMod 49) = 42 ∧
      orderOf (24 : ZMod 49) = 42 ∧ orderOf (31 : ZMod 49) = 6 ∧
      orderOf (38 : ZMod 49) = 42 ∧ orderOf (45 : ZMod 49) = 42) := by
  repeat' apply And.intro
  all_goals exact advancedOrderFromDivisors _ _ (by decide) (by decide) (by decide)

-- x.grp.foundations.cyclic-by-counting.21(b)
theorem primitiveLiftingFailsAtTheFirstSquareForTwo :
    ((3 : ℤ) ^ 2 ≡ 1 [ZMOD 8]) ∧ (¬ (3 : ℤ) ^ 2 ≡ 1 + 4 [ZMOD 8]) ∧
    ((3 : ℤ) ^ 2 - (1 + 2 * 2) = 4) ∧ ¬ (8 : ℤ) ∣ 4 := by
  decide

open Finset

private theorem advancedLinearBinomial {R : Type*} [CommRing R] (x y : R) {n : ℕ}
    (hn : 0 < n) (vanish : ∀ i, 2 ≤ i → i ≤ n → y ^ i * (n.choose i : R) = 0) :
    (x + y) ^ n = x ^ n + (n : R) * x ^ (n - 1) * y := by
  let term (i : ℕ) := y ^ i * x ^ (n - i) * (n.choose i : R)
  have incl : ({0, 1} : Finset ℕ) ⊆ range (n + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_range.mpr (by omega)
  rw [add_comm x y, add_pow]
  change ∑ i ∈ range (n + 1), term i = _
  rw [← Finset.sum_subset incl (fun i hi hnot => ?_), sum_insert (by decide : 0 ∉ ({1} : Finset ℕ)),
    sum_singleton]
  · simp [term, Nat.choose_one_right]
    ring
  · have hi' := mem_range.mp hi
    simp only [mem_insert, mem_singleton, not_or] at hnot
    calc term i = y ^ i * (n.choose i : R) * x ^ (n - i) := by dsimp [term]; ring
         _ = 0 := by rw [vanish i (by omega) (by omega), zero_mul]

-- x.grp.foundations.cyclic-by-counting.20(c), expand the lift and discard p² terms.
theorem primeSquareLiftLinearCongruence (p : ℕ) (hp : 2 ≤ p) (g j a : ℤ)
    (base : g ^ (p - 1) = 1 + a * p) :
    (g + j * p) ^ (p - 1) ≡ 1 + (p : ℤ) * (a - j * g ^ (p - 2)) [ZMOD (p : ℤ) ^ 2] := by
  rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
  let R := ZMod (p ^ 2)
  change (((g + j * p) ^ (p - 1) : ℤ) : R) =
    ((1 + (p : ℤ) * (a - j * g ^ (p - 2)) : ℤ) : R)
  push_cast
  have square : (p : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have jSquare : ((j : R) * (p : R)) ^ 2 = 0 := by rw [mul_pow, square, mul_zero]
  have base' : (g : R) ^ (p - 1) = 1 + (a : R) * (p : R) := by
    rw [← Int.cast_pow, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_one, ← Int.cast_add, base]
  rw [advancedLinearBinomial (hn := by omega) (vanish := fun i hi _ => by
    rw [show i = 2 + (i - 2) by omega, pow_add, jSquare, zero_mul, zero_mul])]
  rw [base', show p - 1 - 1 = p - 2 by omega, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  linear_combination ((j : R) * (g : R) ^ (p - 2)) * square

-- x.grp.foundations.cyclic-by-counting.20(c), cancel p and solve for the exceptional residue.
theorem primeSquareLiftExceptionalClass (p : ℕ) (hp : 2 ≤ p) (g j a : ℤ)
    (base : g ^ (p - 1) = 1 + a * p) :
    ((g + j * p) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2]) ↔ j ≡ a * g [ZMOD (p : ℤ)] := by
  have eq := primeSquareLiftLinearCongruence p hp g j a base
  have pNe : (p : ℤ) ≠ 0 := by positivity
  have cancel :
      (1 + (p : ℤ) * (a - j * g ^ (p - 2)) ≡ 1 [ZMOD (p : ℤ) ^ 2]) ↔
        j * g ^ (p - 2) ≡ a [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    have rearrange : 1 - (1 + (p : ℤ) * (a - j * g ^ (p - 2))) =
        (p : ℤ) * (-(a - j * g ^ (p - 2))) := by ring
    rw [rearrange, pow_two, mul_dvd_mul_iff_left pNe, dvd_neg]
  have solve : (j * g ^ (p - 2) ≡ a [ZMOD (p : ℤ)]) ↔ j ≡ a * g [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    have hc : ((g : ZMod p) ^ (p - 2)) * (g : ZMod p) = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ← Int.cast_pow, base, Int.cast_add,
        Int.cast_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
    constructor
    · intro h
      simpa only [mul_assoc, hc, mul_one] using congrArg (· * (g : ZMod p)) h
    · intro h
      have hc' : (g : ZMod p) * (g : ZMod p) ^ (p - 2) = 1 := by rwa [mul_comm]
      rw [h, mul_assoc, hc', mul_one]
  exact ⟨fun h => solve.mp (cancel.mp (eq.symm.trans h)),
    fun h => eq.trans (cancel.mpr (solve.mpr h))⟩

-- x.grp.foundations.cyclic-by-counting.20(c), there is one exceptional index in [0,p).
theorem primeSquareLiftUniqueExceptionalIndex (p : ℕ) (hp : 2 ≤ p) (g a : ℤ)
    (base : g ^ (p - 1) = 1 + a * p) :
    ∃! j : ℤ, (0 ≤ j ∧ j < p) ∧
      (g + j * p) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
  have pPos : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨(a * g) % p, ⟨⟨Int.emod_nonneg _ pPos.ne', Int.emod_lt_of_pos _ pPos⟩, ?_⟩, ?_⟩
  · apply (primeSquareLiftExceptionalClass p hp g _ a base).mpr
    change (a * g) % (p : ℤ) % (p : ℤ) = (a * g) % (p : ℤ)
    exact Int.emod_emod _ _
  · intro j hj
    have eq := (primeSquareLiftExceptionalClass p hp g j a base).mp hj.2
    change j % (p : ℤ) = (a * g) % (p : ℤ) at eq
    simpa only [Int.emod_eq_of_lt hj.1.1 hj.1.2] using eq

-- x.grp.foundations.cyclic-by-counting.20(c), the order reduces to p-1 and divides p(p-1).
theorem primeSquareLiftTwoOrders (p : ℕ) (hp : p.Prime) (x : (ZMod (p ^ 2))ˣ)
    (reducedOrder : orderOf (Units.map
      (ZMod.castHom (show p ∣ p ^ 2 by simp [pow_two]) (ZMod p)).toMonoidHom x) = p - 1) :
    (orderOf x = p - 1 ∨ orderOf x = p * (p - 1)) ∧
      (orderOf x = p - 1 ↔ x ^ (p - 1) = 1) := by
  let reduction : (ZMod (p ^ 2))ˣ →* (ZMod p)ˣ := Units.map
    (ZMod.castHom (show p ∣ p ^ 2 by simp [pow_two]) (ZMod p)).toMonoidHom
  have hd := orderOf_map_dvd reduction x
  change orderOf (reduction x) = p - 1 at reducedOrder
  rw [reducedOrder] at hd
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have card : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [ZMod.card_units_eq_totient]
    simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1
  have hg : orderOf x ∣ p * (p - 1) := card ▸ orderOf_dvd_card
  have two : orderOf x = p - 1 ∨ orderOf x = p * (p - 1) := by
    obtain ⟨s, hs⟩ := hd
    rw [hs, mul_comm p (p - 1)] at hg
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left hpos hg) with hs' | hs'
    · left; simp [hs, hs']
    · right; rw [hs, hs', mul_comm]
  exact ⟨two, fun h => orderOf_dvd_iff_pow_eq_one.mp (h ▸ dvd_rfl),
    fun h => Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h) hd⟩

-- x.grp.foundations.cyclic-by-counting.21(a), the binomial step raises the modulus by one power.
theorem primePowerLiftOneStep (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (j : ℕ) (hj : 1 ≤ j)
    (u a : ℤ) (hu : u ≡ 1 + a * (p : ℤ) ^ j [ZMOD (p : ℤ) ^ (j + 1)]) :
    u ^ p ≡ 1 + a * (p : ℤ) ^ (j + 1) [ZMOD (p : ℤ) ^ (j + 2)] := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hu
  let b := a - (p : ℤ) * q
  have ub : u = 1 + b * (p : ℤ) ^ j := by
    dsimp [b]
    rw [pow_succ] at hq
    linear_combination -hq
  rw [ub, ← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
  let R := ZMod (p ^ (j + 2))
  change (((1 + b * (p : ℤ) ^ j) ^ p : ℤ) : R) =
    ((1 + a * (p : ℤ) ^ (j + 1) : ℤ) : R)
  push_cast
  have nilpotent : (p : R) ^ (j + 2) = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have vanishes (n : ℕ) (hle : j + 2 ≤ n) : (p : R) ^ n = 0 := by
    rw [show n = j + 2 + (n - (j + 2)) by omega, pow_add, nilpotent, zero_mul]
  have terms (i : ℕ) (hi : 2 ≤ i) (hiP : i ≤ p) :
      ((b : R) * (p : R) ^ j) ^ i * (p.choose i : R) = 0 := by
    rw [mul_pow, ← pow_mul]
    rcases eq_or_lt_of_le hiP with same | strict
    · subst i
      have hprod := Nat.mul_le_mul_left j hp3
      rw [vanishes (j * p) (by omega), mul_zero, zero_mul]
    · obtain ⟨k, hk⟩ := hp.dvd_choose_self (by omega) strict
      have hprod := Nat.mul_le_mul_left j hi
      rw [hk, Nat.cast_mul]
      calc
        (b : R) ^ i * (p : R) ^ (j * i) * ((p : R) * (k : R)) =
          (b : R) ^ i * (k : R) * (p : R) ^ (j * i + 1) := by rw [pow_succ (p : R) (j * i)]; ring
        _ = 0 := by rw [vanishes (j * i + 1) (by omega), mul_zero]
  rw [advancedLinearBinomial (1 : R) ((b : R) * (p : R) ^ j) hp.pos terms, one_pow, one_pow, mul_one]
  show 1 + (p : R) * ((b : R) * (p : R) ^ j) = 1 + (a : R) * (p : R) ^ (j + 1)
  simp only [b, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [pow_succ (p : R) j]
  have nilpotentExpanded : (p : R) ^ j * (p : R) * (p : R) = 0 := by
    simpa only [pow_succ] using nilpotent
  linear_combination -((q : R)) * nilpotentExpanded

-- x.grp.foundations.cyclic-by-counting.21(a), iterate the sharper congruence.
theorem primePowerLiftByInduction (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (g a : ℤ)
    (base : g ^ (p - 1) = 1 + a * (p : ℤ)) (m : ℕ) :
    g ^ ((p - 1) * p ^ m) ≡ 1 + a * (p : ℤ) ^ (m + 1) [ZMOD (p : ℤ) ^ (m + 2)] := by
  induction m with
  | zero => simp [base]
  | succ m ih =>
    rw [pow_succ p m, ← mul_assoc, pow_mul]
    exact primePowerLiftOneStep p hp hp3 (m + 1) (by omega) _ a ih

-- x.grp.foundations.cyclic-by-counting.21(a), the good lift is g or g+p.
theorem chooseNonexceptionalPrimeLift (p : ℕ) (hp : 2 ≤ p) (g : ℤ)
    (base : g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]) :
    ∃ (g' a : ℤ), (g' = g ∨ g' = g + p) ∧
      g' ^ (p - 1) = 1 + a * p ∧ ¬ (p : ℤ) ∣ a := by
  have coeff (x : ℤ) (hx : x ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]) :
      ∃ c : ℤ, x ^ (p - 1) = 1 + c * p := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hx
    refine ⟨-q, ?_⟩
    linear_combination -hq
  have exceptional {x c : ℤ} (hx : x ^ (p - 1) = 1 + c * p) (hd : (p : ℤ) ∣ c) :
      x ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    obtain ⟨q, hq⟩ := hd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-q, ?_⟩
    rw [hx, hq]
    ring
  obtain ⟨a, ha⟩ := coeff g base
  by_cases h : (p : ℤ) ∣ a
  · have oneLift : g + (p : ℤ) ≡ g [ZMOD (p : ℤ)] := by
      exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
    obtain ⟨b, hb⟩ := coeff (g + p) ((oneLift.pow _).trans base)
    refine ⟨g + p, b, Or.inr rfl, hb, ?_⟩
    intro hd
    have e0 := (primeSquareLiftExceptionalClass p hp g 0 a ha).mp (by simpa using exceptional ha h)
    have e1 := (primeSquareLiftExceptionalClass p hp g 1 a ha).mp (by simpa using exceptional hb hd)
    have eq := (e0.trans e1.symm).eq
    have hlt : (1 : ℤ) < p := by exact_mod_cast (show 1 < p by omega)
    rw [Int.zero_emod, Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) hlt] at eq
    exact (by decide : (0 : ℤ) ≠ 1) eq
  · exact ⟨g, a, Or.inl rfl, ha, h⟩

-- x.grp.foundations.cyclic-by-counting.21(a), Step 4 uses the sharper congruence to force full order.
theorem orderOfNonexceptionalPrimePowerLift (p k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k)
    (g a : ℤ) (base : g ^ (p - 1) = 1 + a * p) (good : ¬ (p : ℤ) ∣ a)
    (x : (ZMod (p ^ k))ˣ) (hx : (x : ZMod (p ^ k)) = (g : ZMod (p ^ k)))
    (reducedOrder : orderOf (Units.map
      (ZMod.castHom (show p ∣ p ^ k from dvd_pow_self p hk.ne') (ZMod p)).toMonoidHom x) = p - 1) :
    orderOf x = p ^ (k - 1) * (p - 1) := by
  let reduction : (ZMod (p ^ k))ˣ →* (ZMod p)ˣ := Units.map
    (ZMod.castHom (show p ∣ p ^ k from dvd_pow_self p hk.ne') (ZMod p)).toMonoidHom
  have hd := orderOf_map_dvd reduction x
  change orderOf (reduction x) = p - 1 at reducedOrder
  rw [reducedOrder] at hd
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have card : Fintype.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) := by
    rw [ZMod.card_units_eq_totient]
    have h := Nat.totient_prime_pow_succ hp (k - 1)
    rw [Nat.sub_add_cancel hk] at h
    exact h
  have ht : orderOf x ∣ p ^ (k - 1) * (p - 1) := card ▸ orderOf_dvd_card
  obtain ⟨s, hs⟩ := hd
  rw [hs, mul_comm (p ^ (k - 1)) (p - 1)] at ht
  have p' : 0 < p - 1 := by omega
  obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left p' ht)
  suffices same : m = k - 1 by rw [hs, same, mul_comm]
  by_contra diff
  have hmk : m + 2 ≤ k := by omega
  have eq := congrArg (fun y : (ZMod (p ^ k))ˣ => (y : ZMod (p ^ k))) (pow_orderOf_eq_one x)
  simp only [Units.val_pow_eq_pow_val, Units.val_one, hx, hs] at eq
  have congr : g ^ ((p - 1) * p ^ m) ≡ 1 [ZMOD (p : ℤ) ^ k] := by
    rw [← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]
    exact eq
  have small : g ^ ((p - 1) * p ^ m) ≡ 1 [ZMOD (p : ℤ) ^ (m + 2)] :=
    congr.of_dvd (pow_dvd_pow _ hmk)
  have impossible := (primePowerLiftByInduction p hp hp3 g a base m).symm.trans small
  have productDvd := Int.modEq_iff_dvd.mp impossible
  have diffEq : 1 - (1 + a * (p : ℤ) ^ (m + 1)) = -(a * (p : ℤ) ^ (m + 1)) := by ring
  rw [diffEq, dvd_neg, show m + 2 = m + 1 + 1 by omega, pow_succ, mul_comm a] at productDvd
  have nonzero : (p : ℤ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  exact good (Int.dvd_of_mul_dvd_mul_left nonzero productDvd)

-- x.grp.foundations.cyclic-by-counting.21(a), the same chosen integer gives a generator for all k.
theorem oneGeneratorForAllOddPrimePowers (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (primeUnitsCyclic : IsCyclic (ZMod p)ˣ) :
    ∃ g : ℤ, ∀ k : ℕ, 0 < k → ∃ x : (ZMod (p ^ k))ˣ,
      (x : ZMod (p ^ k)) = (g : ZMod (p ^ k)) ∧ orderOf x = Nat.card (ZMod (p ^ k))ˣ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : IsCyclic (ZMod p)ˣ := primeUnitsCyclic
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have rOrder : orderOf r = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hr, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let g : ℤ := (r : ZMod p).val
  have gRed : (g : ZMod p) = r := by simp [g]
  have base : g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, gRed]
    have eq := congrArg (fun y : (ZMod p)ˣ => (y : ZMod p)) (pow_orderOf_eq_one r)
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, rOrder] using eq
  obtain ⟨g', a, either, exactBase, good⟩ := chooseNonexceptionalPrimeLift p (by omega) g base
  have same : (g' : ZMod p) = r := by
    rcases either with h | h
    · rw [h]
      exact gRed
    · have vanish : ((p : ℤ) : ZMod p) = 0 := by simp
      rw [h, Int.cast_add, gRed, vanish, add_zero]
  have coprime : IsCoprime (p : ℤ) g' := (ZMod.isUnit_intCast_iff_isCoprime g' p).mp
    (by rw [same]; exact r.isUnit)
  refine ⟨g', fun k hk => ?_⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have unit : IsUnit (g' : ZMod (p ^ k)) := by
    apply (ZMod.isUnit_intCast_iff_isCoprime g' (p ^ k)).mpr
    rw [Nat.cast_pow]
    exact coprime.pow_left
  obtain ⟨x, hx⟩ := unit
  let reduction : (ZMod (p ^ k))ˣ →* (ZMod p)ˣ := Units.map
    (ZMod.castHom (show p ∣ p ^ k from dvd_pow_self p hk.ne') (ZMod p)).toMonoidHom
  have red : reduction x = r := by
    apply Units.ext
    change ZMod.castHom (show p ∣ p ^ k from dvd_pow_self p hk.ne') (ZMod p) (x : ZMod (p ^ k)) = _
    rw [hx, map_intCast, same]
  have lifted := orderOfNonexceptionalPrimePowerLift p k hp hp3 hk g' a exactBase good x hx
    (show orderOf (reduction x) = p - 1 by rw [red, rOrder])
  refine ⟨x, hx, ?_⟩
  rw [lifted, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have h := Nat.totient_prime_pow_succ hp (k - 1)
  rw [Nat.sub_add_cancel hk] at h
  exact h.symm

theorem oddPrimePowerUnitsCyclicByLifting (p k : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 0 < k)
    (primeUnitsCyclic : IsCyclic (ZMod p)ˣ) : IsCyclic (ZMod (p ^ k))ˣ := by
  obtain ⟨g, lifts⟩ := oneGeneratorForAllOddPrimePowers p hp hp3 primeUnitsCyclic
  obtain ⟨x, _, cardinal⟩ := lifts k hk
  exact isCyclic_of_orderOf_eq_card x cardinal

end ExerciseChecks

end Arche.Lessons.Foundations.CyclicByCounting
