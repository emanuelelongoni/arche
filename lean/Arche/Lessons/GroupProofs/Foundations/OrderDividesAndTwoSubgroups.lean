import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The order of an element divides the order of the group; groups with exactly two subgroups

Two proofs of the divisibility, by the cycles of a left multiplication and, for abelian groups, by
the product of all elements; and two proofs that the groups with exactly two subgroups are the
cyclic groups of prime order.
-/

namespace Arche.Lessons.GroupProofs.Foundations.OrderDividesAndTwoSubgroups

open Subgroup Finset

/-! ### Cycles of a left multiplication -/

section Cycles

variable {G : Type*} [Group G]

/-- The cycle `{g ^ i * x : i ∈ ℤ}` of `x`. -/
def cycle (g x : G) : Set G := {y | ∃ i : ℤ, y = g ^ i * x}

theorem self_mem_cycle (g x : G) : x ∈ cycle g x := ⟨0, by rw [zpow_zero, one_mul]⟩

/-- `g ^ i * x = g ^ j * x` exactly when the order of `g` divides `i - j`. -/
theorem zpow_mul_eq_iff (g x : G) (i j : ℤ) :
    g ^ i * x = g ^ j * x ↔ (orderOf g : ℤ) ∣ i - j := by
  rw [mul_left_inj, orderOf_dvd_sub_iff_zpow_eq_zpow]

/-- For `g` of finite order `n` the cycle of `x` is `{x, g * x, …, g ^ (n - 1) * x}` and has
exactly `n` elements. -/
theorem ncard_cycle {g : G} (hg : 0 < orderOf g) (x : G) :
    cycle g x = (fun r : ℕ => g ^ (r : ℤ) * x) '' Set.Iio (orderOf g) ∧
      (cycle g x).ncard = orderOf g := by
  have hn : (0 : ℤ) < orderOf g := by exact_mod_cast hg
  have himage : cycle g x = (fun r : ℕ => g ^ (r : ℤ) * x) '' Set.Iio (orderOf g) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      have h0 := Int.emod_nonneg i hn.ne'
      have h1 := Int.emod_lt_of_pos i hn
      refine ⟨(i % orderOf g).toNat, ?_, ?_⟩
      · change (i % orderOf g).toNat < orderOf g
        omega
      · change g ^ (((i % orderOf g).toNat : ℕ) : ℤ) * x = g ^ i * x
        rw [Int.toNat_of_nonneg h0, zpow_mul_eq_iff]
        exact ⟨-(i / orderOf g), by linear_combination (Int.emod_add_mul_ediv i (orderOf g))⟩
    · rintro ⟨r, -, rfl⟩
      exact ⟨r, rfl⟩
  refine ⟨himage, ?_⟩
  have hinj : Set.InjOn (fun r : ℕ => g ^ (r : ℤ) * x) (Set.Iio (orderOf g)) := by
    intro r hr s hs h
    have h' := (zpow_mul_eq_iff g x r s).mp h
    have hr' : r < orderOf g := hr
    have hs' : s < orderOf g := hs
    have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; omega)
    omega
  rw [himage, hinj.ncard_image, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- A cycle that contains an element of `cycle g x` lies in `cycle g x`. -/
theorem cycle_subset {g x y z : G} (hx : z ∈ cycle g x) (hy : z ∈ cycle g y) :
    cycle g y ⊆ cycle g x := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hyx : y = g ^ (i - j) * x := by
    rw [sub_eq_neg_add, zpow_add, mul_assoc, ← hi, hj, ← mul_assoc, ← zpow_add, neg_add_cancel,
      zpow_zero, one_mul]
  rintro _ ⟨l, rfl⟩
  exact ⟨l + (i - j), by rw [zpow_add, mul_assoc, ← hyx]⟩

/-- Two cycles that meet are equal. -/
theorem cycle_eq {g x y z : G} (hx : z ∈ cycle g x) (hy : z ∈ cycle g y) :
    cycle g x = cycle g y :=
  Set.Subset.antisymm (cycle_subset hy hx) (cycle_subset hx hy)

/-- Atom `grp.foundations.order-divides-group-order.proof-cycles-of-translation`.
The different cycles of `x ↦ g * x` split the group into disjoint pieces of `|g|` elements. The
second clause is the equivalence of the two conclusions, the third the remark on monoids. -/
theorem orderDividesGroupOrder_cycles :
    (∀ (G : Type*) [Group G] [Finite G] (g : G),
      IsOfFinOrder g ∧ orderOf g ∣ Nat.card G ∧ g ^ Nat.card G = 1) ∧
    (∀ (G : Type*) [Group G] [Finite G] (g : G),
      orderOf g ∣ Nat.card G ↔ g ^ Nat.card G = 1) ∧
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (a : M), a ^ Nat.card M ≠ 1 := by
  refine ⟨fun G _ _ g => ?_, fun G _ _ g => orderOf_dvd_iff_pow_eq_one, ZMod 2, inferInstance,
    inferInstance, 0, ?_⟩
  · classical
    have := Fintype.ofFinite G
    have hg : IsOfFinOrder g := isOfFinOrder_of_finite g
    -- the set of different cycles
    let P : Finset (Set G) := univ.image (cycle g)
    let piece : Set G → Finset G := fun C => univ.filter (· ∈ C)
    have hdisj : (P : Set (Set G)).PairwiseDisjoint piece := by
      intro C hC D hD hne
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC)
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hD)
      refine Finset.disjoint_left.mpr fun z hzx hzy => hne ?_
      exact cycle_eq (Finset.mem_filter.mp hzx).2 (Finset.mem_filter.mp hzy).2
    have hcover : P.biUnion piece = univ := by
      refine Finset.eq_univ_of_forall fun x => ?_
      exact Finset.mem_biUnion.mpr ⟨cycle g x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, self_mem_cycle g x⟩⟩
    have hsize : ∀ C ∈ P, (piece C).card = orderOf g := by
      intro C hC
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
      rw [← (ncard_cycle hg.orderOf_pos x).2, ← Set.ncard_coe_finset]
      congr 1
      ext y
      simp [piece]
    have hcount : Nat.card G = P.card * orderOf g := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hcover, Finset.card_biUnion hdisj,
        Finset.sum_congr rfl hsize, Finset.sum_const, smul_eq_mul]
    refine ⟨hg, ⟨P.card, hcount.trans (mul_comm _ _)⟩, ?_⟩
    rw [hcount, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  · rw [Nat.card_zmod]
    decide

end Cycles

/-- In a commutative group the common factor `g` can be moved to the front of a product. -/
theorem list_prod_map_mul {G : Type*} [CommGroup G] (g : G) (l : List G) :
    (l.map (g * ·)).prod = g ^ l.length * l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, List.prod_cons, pow_succ']
    exact mul_mul_mul_comm g x _ _

/-- Atom `grp.foundations.order-divides-group-order.proof-product-of-all-elements`.
Left multiplication by `g` reorders the list of all elements, so the product `P` of the list
satisfies `P = g ^ |G| * P`. -/
theorem orderDividesAbelianGroupOrder {G : Type*} [CommGroup G] [Finite G] (g : G) :
    g ^ Nat.card G = 1 ∧ orderOf g ∣ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  -- the elements of the group, each once
  let l : List G := (univ : Finset G).toList
  have hnodup : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ x, x ∈ l := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  have hlen : l.length = Nat.card G := by
    rw [Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card]
  -- the translated list has the same elements, each once
  have hperm : (l.map (g * ·)).Perm l := by
    refine (List.perm_ext_iff_of_nodup (hnodup.map (mul_right_injective g)) hnodup).mpr ?_
    refine fun y => ⟨fun _ => hmem y, fun _ => ?_⟩
    exact List.mem_map.mpr ⟨g⁻¹ * y, hmem _, mul_inv_cancel_left g y⟩
  have hprod : g ^ Nat.card G * l.prod = 1 * l.prod := by
    rw [← hlen, ← list_prod_map_mul, hperm.prod_eq, one_mul]
  have hpow : g ^ Nat.card G = 1 := mul_right_cancel hprod
  exact ⟨hpow, orderOf_dvd_of_pow_eq_one hpow⟩

/-! ### Groups with exactly two subgroups -/

/-- (a) The group is not trivial and its only subgroups are the trivial one and the whole group. -/
def OnlyObviousSubgroups (G : Type*) [Group G] : Prop :=
  (∃ x : G, x ≠ 1) ∧ ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤

/-- (c) The group is cyclic and its order is a prime number. -/
def CyclicOfPrimeOrder (G : Type*) [Group G] : Prop :=
  (∃ g : G, ∀ x : G, ∃ k : ℤ, g ^ k = x) ∧ (Nat.card G).Prime

/-- The whole statement: (a), (b) and (c) are equivalent, and the condition that the group is not
trivial cannot be dropped in (a). -/
def TwoSubgroupsClaim.{u} : Prop :=
  (∀ (G : Type u) [Group G],
    (OnlyObviousSubgroups G ↔ Nat.card (Subgroup G) = 2) ∧
    (Nat.card (Subgroup G) = 2 ↔ CyclicOfPrimeOrder G) ∧
    (OnlyObviousSubgroups G ↔ CyclicOfPrimeOrder G)) ∧
  ((∀ H : Subgroup Unit, H = ⊥ ∨ H = ⊤) ∧ Nat.card Unit = 1 ∧ ¬ CyclicOfPrimeOrder Unit)

theorem trivialGroup :
    (∀ H : Subgroup Unit, H = ⊥ ∨ H = ⊤) ∧ Nat.card Unit = 1 ∧ ¬ CyclicOfPrimeOrder Unit := by
  have h1 : Nat.card Unit = 1 := Nat.card_unique
  refine ⟨fun H => Or.inl (Subsingleton.elim _ _), h1, fun h => ?_⟩
  exact Nat.not_prime_one (h1 ▸ h.2)

section TwoSubgroups

variable {G : Type*} [Group G]

theorem bot_ne_top_of {x : G} (hx : x ≠ 1) : (⊥ : Subgroup G) ≠ ⊤ := by
  intro h
  exact hx (mem_bot.mp (h ▸ mem_top x))

/-- (b) implies (a): the trivial subgroup and the whole group are the two subgroups. -/
theorem onlyObvious_of_card (h : Nat.card (Subgroup G) = 2) : OnlyObviousSubgroups G := by
  have hne : (⊥ : Subgroup G) ≠ ⊤ := by
    intro e
    have : Subsingleton (Subgroup G) := subsingleton_of_bot_eq_top e
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  refine ⟨?_, fun H => ?_⟩
  · by_contra hall
    push Not at hall
    exact hne (le_antisymm bot_le fun x _ => mem_bot.mpr (hall x))
  · obtain ⟨K, -, hK⟩ := (Nat.card_eq_two_iff' (⊥ : Subgroup G)).mp h
    by_cases hH : H = ⊥
    · exact Or.inl hH
    · exact Or.inr ((hK H hH).trans (hK ⊤ hne.symm).symm)

/-- Under (a) every element other than `1` generates the group. -/
theorem generates_of_ne_one (h : OnlyObviousSubgroups G) {g : G} (hg : g ≠ 1) : zpowers g = ⊤ :=
  (h.2 (zpowers g)).resolve_left fun e => hg (zpowers_eq_bot.mp e)

theorem cyclicOfPrimeOrder_of {g : G} (hg : zpowers g = ⊤) (hp : (orderOf g).Prime) :
    CyclicOfPrimeOrder G := by
  refine ⟨⟨g, fun x => mem_zpowers_iff.mp (hg ▸ mem_top x)⟩, ?_⟩
  rwa [← card_top, ← hg, Nat.card_zpowers]

/-- An infinite cyclic group has a different subgroup `⟨g ^ m⟩` for each `m ≥ 0`. -/
theorem zpowers_pow_injective {g : G} (hg : orderOf g = 0) :
    Function.Injective fun m : ℕ => zpowers (g ^ m) := by
  have hdvd : ∀ m n : ℕ, zpowers (g ^ m) = zpowers (g ^ n) → m ∣ n := by
    intro m n h
    have hmem : g ^ n ∈ zpowers (g ^ m) := h ▸ mem_zpowers (g ^ n)
    obtain ⟨t, ht⟩ := mem_zpowers_iff.mp hmem
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_sub_iff_zpow_eq_zpow, hg,
      Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at ht
    exact Int.natCast_dvd_natCast.mp ⟨t, ht.symm⟩
  exact fun m n h => Nat.dvd_antisymm (hdvd m n h) (hdvd n m h.symm)

/-- A finite cyclic group of order `n` has exactly one subgroup of order `d` for each divisor `d`
of `n`, and no others: sending a subgroup to its order is a bijection onto the divisors. -/
theorem card_bijOn_divisors [Finite G] {g : G} (hg : zpowers g = ⊤) :
    Set.BijOn (fun H : Subgroup G => Nat.card H) Set.univ ((orderOf g).divisors : Set ℕ) := by
  have hcard : Nat.card G = orderOf g := by rw [← card_top, ← hg, Nat.card_zpowers]
  have hpos : 0 < orderOf g := orderOf_pos g
  have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hg⟩
  refine ⟨fun H _ => ?_, fun H _ K _ h => IsCyclic.subgroup_eq_iff_card_eq.mpr h, fun d hd => ?_⟩
  · exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hcard ▸ H.card_subgroup_dvd_card, hpos.ne'⟩)
  · obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp (Finset.mem_coe.mp hd)).1
    have hk0 : k ≠ 0 := by rintro rfl; omega
    refine ⟨zpowers (g ^ k), Set.mem_univ _, ?_⟩
    change Nat.card (zpowers (g ^ k)) = d
    rw [Nat.card_zpowers, orderOf_pow, hk, Nat.gcd_eq_right (dvd_mul_left k d),
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]

/-- Proof A, (a) implies (c). -/
theorem prime_of_onlyObvious (h : OnlyObviousSubgroups G) : CyclicOfPrimeOrder G := by
  obtain ⟨g, hg⟩ := h.1
  have hgen := generates_of_ne_one h hg
  have hfinSub : (Set.univ : Set (Subgroup G)).Finite :=
    Set.Finite.subset (Set.toFinite {⊥, ⊤}) fun H _ => h.2 H
  have hord : orderOf g ≠ 0 := by
    intro h0
    have : Finite (Subgroup G) := Set.finite_univ_iff.mp hfinSub
    exact not_injective_infinite_finite _ (zpowers_pow_injective h0)
  have : Finite G := by
    apply Nat.finite_of_card_ne_zero
    rwa [← card_top, ← hgen, Nat.card_zpowers]
  refine cyclicOfPrimeOrder_of hgen (Nat.prime_def.mpr ⟨?_, fun d hd => ?_⟩)
  · have : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg
    omega
  · obtain ⟨H, -, rfl⟩ := (card_bijOn_divisors hgen).surjOn
      (Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hd, hord⟩))
    rcases h.2 H with rfl | rfl
    · exact Or.inl card_bot
    · right
      change Nat.card (⊤ : Subgroup G) = orderOf g
      rw [← hgen, Nat.card_zpowers]

/-- Proof A, (c) implies (b): the subgroups correspond to the divisors `1` and `p`. -/
theorem card_of_prime (h : CyclicOfPrimeOrder G) : Nat.card (Subgroup G) = 2 := by
  obtain ⟨⟨g, hg⟩, hp⟩ := h
  have hgen : zpowers g = ⊤ := eq_top_iff.mpr fun x _ => mem_zpowers_iff.mpr (hg x)
  have : Finite G := Nat.finite_of_card_ne_zero hp.ne_zero
  have hcard : Nat.card G = orderOf g := by rw [← card_top, ← hgen, Nat.card_zpowers]
  rw [hcard] at hp
  have h := Nat.card_congr (card_bijOn_divisors hgen).equiv
  rw [Nat.card_univ] at h
  rw [h, Nat.card_eq_card_toFinset, Finset.toFinset_coe, hp.divisors,
    Finset.card_pair hp.one_lt.ne]

end TwoSubgroups

/-- Atom `grp.foundations.no-proper-subgroups.proof-any-element-generates`.
A cycle of implications (a), (c), (b), (a), with the list of subgroups of a cyclic group. -/
theorem noProperSubgroups_listOfSubgroups.{u} : TwoSubgroupsClaim.{u} := by
  refine ⟨fun G _ => ?_, trivialGroup⟩
  have ac : OnlyObviousSubgroups G → CyclicOfPrimeOrder G := prime_of_onlyObvious
  have cb : CyclicOfPrimeOrder G → Nat.card (Subgroup G) = 2 := card_of_prime
  have ba : Nat.card (Subgroup G) = 2 → OnlyObviousSubgroups G := onlyObvious_of_card
  exact ⟨⟨cb ∘ ac, ba⟩, ⟨ac ∘ ba, cb⟩, ⟨ac, ba ∘ cb⟩⟩

section PowersGenerate

variable {G : Type*} [Group G]

/-- Proof B, (a) implies (c): every power of `g` other than `1` generates, so every exponent
between `1` and `n - 1` is coprime to `n`. -/
theorem prime_of_powers_generate (h : OnlyObviousSubgroups G) : CyclicOfPrimeOrder G := by
  obtain ⟨g, hg⟩ := h.1
  have hgen := generates_of_ne_one h hg
  have hord : orderOf g ≠ 0 := by
    intro h0
    have h2 : g ^ 2 ≠ 1 := fun e => by
      have := orderOf_dvd_of_pow_eq_one e
      rw [h0] at this
      omega
    have hmem : g ∈ zpowers (g ^ 2) := generates_of_ne_one h h2 ▸ mem_top g
    obtain ⟨t, ht⟩ := mem_zpowers_iff.mp hmem
    have ht' : g ^ (2 * t) = g ^ (1 : ℤ) := by
      rw [zpow_mul, zpow_one]; exact_mod_cast ht
    rw [← orderOf_dvd_sub_iff_zpow_eq_zpow, h0, Nat.cast_zero, zero_dvd_iff] at ht'
    omega
  have hcop : ∀ k : ℕ, 1 ≤ k → k < orderOf g → Nat.gcd (orderOf g) k = 1 := by
    intro k hk1 hkn
    have hne : g ^ k ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) hkn
    have hk : orderOf (g ^ k) = orderOf g := by
      rw [← Nat.card_zpowers, generates_of_ne_one h hne, ← hgen, Nat.card_zpowers]
    rw [orderOf_pow' g (by omega)] at hk
    have hdvd := Nat.gcd_dvd_left (orderOf g) k
    have hmul := Nat.div_mul_cancel hdvd
    rw [hk] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hord) (hmul.trans (mul_one _).symm)
  refine cyclicOfPrimeOrder_of hgen (Nat.prime_def.mpr ⟨?_, fun a ha => ?_⟩)
  · have : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hg
    omega
  · by_contra hcon
    push Not at hcon
    have hpos := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hord)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hord) ha
    have h1 := hcop a hpos (lt_of_le_of_ne hle hcon.2)
    rw [Nat.gcd_eq_right ha] at h1
    exact hcon.1 h1

/-- Proof B, (c) implies (a): a subgroup with an element `g ^ k ≠ 1` contains `p` elements. -/
theorem onlyObvious_of_prime (h : CyclicOfPrimeOrder G) : OnlyObviousSubgroups G := by
  obtain ⟨⟨g, hg⟩, hp⟩ := h
  have : Finite G := Nat.finite_of_card_ne_zero hp.ne_zero
  have hgen : zpowers g = ⊤ := eq_top_iff.mpr fun x _ => mem_zpowers_iff.mpr (hg x)
  have hcard : Nat.card G = orderOf g := by rw [← card_top, ← hgen, Nat.card_zpowers]
  constructor
  · refine ⟨g, fun e => ?_⟩
    rw [hcard, e, orderOf_one] at hp
    exact Nat.not_prime_one hp
  · intro H
    by_cases hH : H = ⊥
    · exact Or.inl hH
    · right
      obtain ⟨x, hxH, hx1⟩ := ne_bot_iff_exists_ne_one.mp hH |>.elim fun x hx =>
        (⟨x, x.2, fun e => hx (Subtype.ext e)⟩ : ∃ x : G, x ∈ H ∧ x ≠ 1)
      have hxpow : x ∈ zpowers g := hgen ▸ mem_top x
      -- `x = g ^ k` with `0 ≤ k < p`
      obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr hxpow
      obtain ⟨k, hkp, rfl⟩ : ∃ k, k < orderOf g ∧ g ^ k = x :=
        ⟨n % orderOf g, Nat.mod_lt _ (orderOf_pos g), (pow_mod_orderOf g n).trans hn⟩
      have hk0 : k ≠ 0 := fun e => hx1 (by rw [e, pow_zero])
      have hcop : Nat.gcd (orderOf g) k = 1 :=
        (Nat.Prime.coprime_iff_not_dvd (hcard ▸ hp)).mpr fun hd =>
          absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd) (by omega)
      have hsize : Nat.card (zpowers (g ^ k)) = Nat.card G := by
        rw [Nat.card_zpowers, orderOf_pow' g hk0, hcop, Nat.div_one, hcard]
      have hle : zpowers (g ^ k) ≤ H := zpowers_le.mpr hxH
      have htop : zpowers (g ^ k) = ⊤ := eq_top_of_card_eq _ hsize
      exact top_le_iff.mp (htop ▸ hle)

/-- Proof B, (a) implies (b). -/
theorem card_of_onlyObvious (h : OnlyObviousSubgroups G) : Nat.card (Subgroup G) = 2 := by
  obtain ⟨⟨x, hx⟩, hall⟩ := h
  refine (Nat.card_eq_two_iff' (⊥ : Subgroup G)).mpr ⟨⊤, (bot_ne_top_of hx).symm, fun H hH => ?_⟩
  exact (hall H).resolve_left hH

end PowersGenerate

/-- Atom `grp.foundations.no-proper-subgroups.proof-every-power-generates`.
Every power `g ^ k` other than `1` generates, which forces `gcd(n, k) = 1`; no list of the
subgroups of a cyclic group is used. -/
theorem noProperSubgroups_powersGenerate.{u} : TwoSubgroupsClaim.{u} := by
  refine ⟨fun G _ => ?_, trivialGroup⟩
  have ac : OnlyObviousSubgroups G ↔ CyclicOfPrimeOrder G :=
    ⟨prime_of_powers_generate, onlyObvious_of_prime⟩
  have ab : OnlyObviousSubgroups G ↔ Nat.card (Subgroup G) = 2 :=
    ⟨card_of_onlyObvious, onlyObvious_of_card⟩
  exact ⟨ab, ab.symm.trans ac, ac⟩

end Arche.Lessons.GroupProofs.Foundations.OrderDividesAndTwoSubgroups
