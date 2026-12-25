import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic

/-!
# Finite groups whose subgroups form a chain, and groups with few solutions of `x^d = e`

Two proofs that a finite group whose subgroups form a chain is cyclic of prime-power order, with the
converse, and the theorem that a group with at most `d` solutions of `x^d = e` has no element of
order `d` or exactly `φ(d)`.
-/

namespace Arche.Lessons.GroupProofs.Foundations.ChainsAndFewSolutions

open Subgroup

variable {G : Type*} [Group G]

/-- In a subgroup `H` of finite order each element satisfies `x ^ |H| = e`. -/
theorem pow_card_of_mem {H : Subgroup G} {x : G} (hx : x ∈ H) : x ^ Nat.card H = 1 :=
  congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))

/-- A finite cyclic group has a subgroup of each order dividing its order. -/
theorem exists_subgroup_of_dvd [Finite G] (hG : IsCyclic G) {d : ℕ} (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  refine ⟨zpowers (g ^ (orderOf g / d)), ?_⟩
  rw [Nat.card_zpowers]
  exact orderOf_pow_orderOf_div (hg ▸ Nat.card_pos.ne') (hg ▸ hd)

/-- If the subgroups of a finite cyclic group are comparable, its order is a prime power: subgroups
of two different prime orders would be incomparable, since neither prime divides the other. -/
theorem prime_power_of_chain [Finite G] (chain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H)
    (hG : IsCyclic G) : ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
  have same : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ Nat.card G → q ∣ Nat.card G → p = q := by
    intro p q hp hq hpG hqG
    obtain ⟨A, hA⟩ := exists_subgroup_of_dvd hG hpG
    obtain ⟨B, hB⟩ := exists_subgroup_of_dvd hG hqG
    rcases chain A B with h | h
    · have := card_dvd_of_le h
      rw [hA, hB] at this
      exact (Nat.prime_dvd_prime_iff_eq hp hq).1 this
    · have := card_dvd_of_le h
      rw [hA, hB] at this
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).1 this).symm
  by_cases one : Nat.card G = 1
  · exact ⟨2, 0, Nat.prime_two, by rw [one, pow_zero]⟩
  · have hp := Nat.minFac_prime one
    exact ⟨_, _, hp, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
      fun hq hqG => same _ _ hq hp hqG (Nat.minFac_dvd _)⟩

/-- In a finite cyclic group two subgroups of the same order are equal: both consist of all the
solutions of `x^d = e`, of which there are at most `d`. -/
theorem eq_of_card_eq [Finite G] (hG : IsCyclic G) {H K : Subgroup G}
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  have all : ∀ L : Subgroup G,
      (L : Set G) = {x : G | x ^ Nat.card L = 1} := by
    intro L
    apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
    · intro x hx
      exact pow_card_of_mem hx
    · have bound := IsCyclic.card_pow_eq_one_le (α := G) (n := Nat.card L) Nat.card_pos
      have e : ({x : G | x ^ Nat.card L = 1}).ncard =
          (Finset.univ.filter fun x : G => x ^ Nat.card L = 1).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
      rw [e]
      exact bound
  apply SetLike.coe_injective
  rw [all H, all K, h]

/-- `grp.foundations.chain-of-subgroups-cyclic.proof-maximal-cyclic-subgroup`: a cyclic subgroup
`⟨x₀⟩` of largest order contains every `⟨y⟩`, so it is `G`; two primes dividing the order would give
incomparable subgroups. Conversely the subgroups of a cyclic group of order `p^k` are the
`⟨g^(p^(k-i))⟩`, `0 ≤ i ≤ k`, and these are nested. -/
theorem chain_iff_cyclic_prime_power (G : Type*) [Group G] [Finite G] :
    (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ↔
      IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
  constructor
  · intro chain
    obtain ⟨x₀, largest⟩ := Finite.exists_max fun x : G => Nat.card (zpowers x)
    have all : ∀ y : G, y ∈ zpowers x₀ := by
      intro y
      rcases chain (zpowers y) (zpowers x₀) with h | h
      · exact h (mem_zpowers y)
      · have e : zpowers x₀ = zpowers y := by
          apply SetLike.coe_injective
          exact Set.eq_of_subset_of_ncard_le h (largest y) (Set.toFinite _)
        rw [e]
        exact mem_zpowers y
    have hG : IsCyclic G := ⟨x₀, all⟩
    exact ⟨hG, prime_power_of_chain chain hG⟩
  · rintro ⟨hG, p, k, hp, hcard⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    rw [hcard] at hg
    -- the subgroup of order `p^i`
    let S : ℕ → Subgroup G := fun i => zpowers (g ^ p ^ (k - i))
    have cardS : ∀ i ≤ k, Nat.card (S i) = p ^ i := by
      intro i hi
      have e : p ^ (k - i) = orderOf g / p ^ i := by rw [hg, Nat.pow_div hi hp.pos]
      change Nat.card (zpowers (g ^ p ^ (k - i))) = p ^ i
      rw [Nat.card_zpowers, e]
      exact orderOf_pow_orderOf_div (by rw [hg]; exact (pow_pos hp.pos k).ne')
        (by rw [hg]; exact pow_dvd_pow p hi)
    have nested : ∀ i j, i ≤ j → j ≤ k → S i ≤ S j := by
      intro i j hij hj
      change zpowers _ ≤ zpowers _
      rw [zpowers_le]
      have e : g ^ p ^ (k - i) = (g ^ p ^ (k - j)) ^ p ^ (j - i) := by
        rw [← pow_mul, ← pow_add]; congr 2; omega
      rw [e]
      exact npow_mem_zpowers _ _
    have list : ∀ H : Subgroup G, ∃ i ≤ k, H = S i := by
      intro H
      obtain ⟨i, hi, hH⟩ := (Nat.dvd_prime_pow hp).1 (hcard ▸ card_subgroup_dvd_card H)
      exact ⟨i, hi, eq_of_card_eq hG (by rw [hH, cardS i hi])⟩
    intro H K
    obtain ⟨i, hi, rfl⟩ := list H
    obtain ⟨j, hj, rfl⟩ := list K
    rcases le_total i j with h | h
    · exact Or.inl (nested i j h hj)
    · exact Or.inr (nested j i h hi)

/-- In a finite group with exactly one maximal subgroup `M` each element outside `M` generates the
group: otherwise the subgroup it generates lies in a maximal subgroup, which is `M`. -/
theorem generates_of_unique_maximal [Finite G] {M : Subgroup G}
    (unique : ∀ K : Subgroup G, IsCoatom K → K = M) {g : G} (hg : g ∉ M) : zpowers g = ⊤ := by
  rcases eq_top_or_exists_le_coatom (zpowers g) with h | ⟨K, hK, hle⟩
  · exact h
  · exact absurd (unique K hK ▸ hle (mem_zpowers g)) hg

/-- `grp.foundations.chain-of-subgroups-cyclic.proof-largest-proper-subgroup`: a nontrivial finite
group whose subgroups form a chain has a largest proper subgroup `M`; it is the only maximal
subgroup, so an element outside it generates the group. The order is a prime power by comparing
subgroups of two prime orders. -/
theorem chain_cyclic_by_largest_proper (G : Type*) [Group G] [Finite G]
    (chain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) :
    IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
  have hG : IsCyclic G := by
    rcases subsingleton_or_nontrivial G with triv | nontriv
    · exact ⟨1, fun x => by rw [Subsingleton.elim x 1]; exact (zpowers (1 : G)).one_mem⟩
    -- a proper subgroup `M` that is maximal among the proper ones contains all the others
    obtain ⟨M, hM, hmax⟩ := (Set.toFinite {H : Subgroup G | H ≠ ⊤}).exists_maximal
      ⟨⊥, bot_ne_top⟩
    have largest : ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M := by
      intro H hH
      rcases chain H M with h | h
      · exact h
      · exact hmax hH h
    have maximal : IsCoatom M := by
      refine ⟨hM, fun K hK => ?_⟩
      by_contra hne
      exact absurd (largest K hne) (not_le_of_gt hK)
    have unique : ∀ K : Subgroup G, IsCoatom K → K = M := by
      intro K hK
      by_contra hne
      exact maximal.1 (hK.2 M (lt_of_le_of_ne (largest K hK.1) hne))
    obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
      by_contra hall
      push Not at hall
      exact hM ((eq_top_iff' M).2 hall)
    have gen := generates_of_unique_maximal unique hg
    exact ⟨g, fun x => by
      have hx : x ∈ zpowers g := by rw [gen]; exact mem_top x
      exact hx⟩
  exact ⟨hG, prime_power_of_chain chain hG⟩

/-- `R_d(G)`, the set of solutions of `x^d = e`. -/
def roots (G : Type*) [Group G] (d : ℕ) : Set G := {x | x ^ d = 1}

/-- A subset with `d` elements of a set with at most `d` elements is the whole set. -/
theorem eq_of_subset_of_count {X : Type*} {A R : Set X} {d : ℕ} (hAR : A ⊆ R) (hA : A.encard = d)
    (hR : R.encard ≤ d) : R = A := by
  have fin : A.Finite := (Set.finite_of_encard_le_coe hR).subset hAR
  exact (fin.eq_of_subset_of_encard_le hAR (hR.trans hA.ge)).symm

/-- The number of elements of a subgroup of finite order `d`. -/
theorem encard_of_card {H : Subgroup G} {d : ℕ} (hd : 1 ≤ d) (hH : Nat.card H = d) :
    (H : Set G).encard = d := by
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  rw [← (Set.toFinite (H : Set G)).cast_ncard_eq, ← hH]
  rfl

/-- The elements of order `d` in a cyclic group `⟨a⟩` of order `d` number `φ(d)`. -/
theorem count_order_in_zpowers {a : G} {d : ℕ} (hd : 1 ≤ d) (ha : orderOf a = d) :
    {x : G | x ∈ zpowers a ∧ orderOf x = d}.encard = Nat.totient d := by
  classical
  have card : Nat.card (zpowers a) = d := by rw [Nat.card_zpowers, ha]
  have : Finite (zpowers a) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (zpowers a)
  have e : {x : G | x ∈ zpowers a ∧ orderOf x = d} =
      Subtype.val '' ((Finset.univ.filter fun x : zpowers a => orderOf x = d : Finset _) :
        Set (zpowers a)) := by
    ext x
    constructor
    · rintro ⟨hx, ho⟩
      exact ⟨⟨x, hx⟩, by simpa [Subgroup.orderOf_mk] using ho, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa using hy⟩
  rw [e, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard,
    IsCyclic.card_orderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, card])]

/-- `grp.foundations.at-most-phi-elements-of-order-d.proof-solutions-fill-one-cyclic-subgroup`: the
`d` powers of an element of order `d` are solutions of `x^d = e`, so they are all the solutions; then
every element of order `d` generates that one cyclic subgroup, and a subgroup of order `d` is the
set of solutions by the same count. Cardinalities of sets are `encard`, which is `⊤` for an infinite
set, so the hypothesis does say that there are at most `d` solutions. -/
theorem few_solutions (G : Type*) [Group G] (d : ℕ) (hd : 1 ≤ d) (few : (roots G d).encard ≤ d) :
    (∀ a : G, orderOf a = d →
      roots G d = zpowers a ∧ (zpowers a : Set G) = (fun i : ℕ => a ^ i) '' Set.Iio d ∧
        (roots G d).encard = d) ∧
    ({x : G | orderOf x = d} = ∅ ∨
      {x : G | orderOf x = d}.encard = Nat.totient d ∧
      ∃ C : Subgroup G, IsCyclic C ∧ Nat.card C = d ∧
        {x : G | orderOf x = d} = {x : G | zpowers x = C} ∧
        ∀ C' : Subgroup G, IsCyclic C' → Nat.card C' = d → C' = C) ∧
    (∀ H : Subgroup G, Nat.card H = d → (H : Set G) = roots G d) ∧
    ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d → H = K := by
  -- Part 1
  have one : ∀ a : G, orderOf a = d → roots G d = zpowers a := by
    intro a ha
    refine eq_of_subset_of_count ?_ (encard_of_card hd (by rw [Nat.card_zpowers, ha])) few
    rintro _ ⟨i, rfl⟩
    change (a ^ i) ^ d = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha, pow_orderOf_eq_one,
      one_zpow]
  -- Part 3
  have three : ∀ H : Subgroup G, Nat.card H = d → (H : Set G) = roots G d := by
    intro H hH
    refine (eq_of_subset_of_count ?_ (encard_of_card hd hH) few).symm
    intro x hx
    change x ^ d = 1
    rw [← hH]
    exact pow_card_of_mem hx
  refine ⟨fun a ha => ⟨one a ha, ?_, ?_⟩, ?_, three, fun H K hH hK => ?_⟩
  · classical
    have fin : IsOfFinOrder a := orderOf_pos_iff.1 (by omega)
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hix⟩ := (fin.mem_zpowers_iff_mem_range_orderOf).1 hx |> Finset.mem_image.1
      exact ⟨i, by rw [← ha]; exact Finset.mem_range.1 hi, hix⟩
    · rintro ⟨i, -, rfl⟩
      exact npow_mem_zpowers a i
  · rw [one a ha]
    exact encard_of_card hd (by rw [Nat.card_zpowers, ha])
  · -- Part 2
    rcases Set.eq_empty_or_nonempty {x : G | orderOf x = d} with h | ⟨a, ha⟩
    · exact Or.inl h
    right
    have ha : orderOf a = d := ha
    have mem : ∀ b : G, orderOf b = d → b ∈ zpowers a := by
      intro b hb
      have hr : b ∈ roots G d := by
        change b ^ d = 1
        rw [← hb, pow_orderOf_eq_one]
      rw [one a ha] at hr
      exact hr
    have cardA : Nat.card (zpowers a) = d := by rw [Nat.card_zpowers, ha]
    have finA : Finite (zpowers a) := Nat.finite_of_card_ne_zero (by omega)
    -- an element of order `d` generates `⟨a⟩`
    have generates : ∀ b : G, orderOf b = d → zpowers b = zpowers a := by
      intro b hb
      exact Subgroup.eq_of_le_of_card_ge ((zpowers_le).2 (mem b hb))
        (by rw [cardA, Nat.card_zpowers, hb])
    have sets : {x : G | orderOf x = d} = {x : G | zpowers x = zpowers a} := by
      ext b
      refine ⟨generates b, fun hb => ?_⟩
      have hb : zpowers b = zpowers a := hb
      change orderOf b = d
      rw [← Nat.card_zpowers, hb, cardA]
    refine ⟨?_, zpowers a, inferInstance, cardA, sets, ?_⟩
    · rw [← count_order_in_zpowers hd ha]
      congr 1
      ext x
      exact ⟨fun hx => ⟨mem x hx, hx⟩, fun hx => hx.2⟩
    · intro C' hC' hcard
      obtain ⟨b, hb⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C').1 hC'
      rw [← hb, generates b (by rw [← Nat.card_zpowers, hb, hcard])]
  · exact SetLike.coe_injective ((three H hH).trans (three K hK).symm)

end Arche.Lessons.GroupProofs.Foundations.ChainsAndFewSolutions
