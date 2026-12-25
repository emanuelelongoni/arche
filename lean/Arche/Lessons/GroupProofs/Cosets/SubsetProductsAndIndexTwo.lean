import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Order.Setoid.Partition
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic

/-!
# Products of subsets, right cosets, and two subgroups of index two

The five laws for products of subsets, by unwinding the definitions element by element; the partition of a
group into right cosets; and the third subgroup of index two given by two of them, by recording for each
element the pair of its signs.
-/

namespace Arche.Lessons.GroupProofs.Cosets.SubsetProductsAndIndexTwo

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-! ## Right cosets -/

/-- The coset equality criterion in the form used below: a right coset is the coset of each of its elements. -/
theorem rightCoset_eq_of_mem (H : Subgroup G) {a t : G} (ht : t ∈ op a • (H : Set G)) :
    op a • (H : Set G) = op t • (H : Set G) := by
  rw [rightCoset_eq_iff]
  exact (mem_rightCoset_iff a).mp ht

/-- `grp.cosets.right-cosets-partition.proof`. Every element is in its own coset because the identity is in
`H`; two cosets with a common element `t` are both the coset of `t`. -/
theorem right_cosets_partition (H : Subgroup G) :
    (∀ g : G, op g • (H : Set G) = {x | ∃ h ∈ H, x = h * g}) ∧
    Setoid.IsPartition (Set.range fun g : G => op g • (H : Set G)) ∧
    (∀ a b : G, op a • (H : Set G) = op b • (H : Set G) ∨
      Disjoint (op a • (H : Set G)) (op b • (H : Set G))) := by
  have own (a : G) : a ∈ op a • (H : Set G) := ⟨1, H.one_mem, one_mul a⟩
  have same {a b t : G} (ha : t ∈ op a • (H : Set G)) (hb : t ∈ op b • (H : Set G)) :
      op a • (H : Set G) = op b • (H : Set G) :=
    (rightCoset_eq_of_mem H ha).trans (rightCoset_eq_of_mem H hb).symm
  refine ⟨fun g => ?_, ⟨?_, fun a => ⟨_, ⟨⟨a, rfl⟩, own a⟩, ?_⟩⟩, fun a b => ?_⟩
  · ext x
    exact ⟨fun ⟨h, hh, e⟩ => ⟨h, hh, e.symm⟩, fun ⟨h, hh, e⟩ => ⟨h, hh, e.symm⟩⟩
  · rintro ⟨a, ha⟩
    exact (Set.ext_iff.mp ha a).mp (own a)
  · rintro _ ⟨⟨b, rfl⟩, hb⟩
    exact same hb (own a)
  · by_cases h : Disjoint (op a • (H : Set G)) (op b • (H : Set G))
    · exact Or.inr h
    · obtain ⟨t, ha, hb⟩ := Set.not_disjoint_iff.mp h
      exact Or.inl (same ha hb)

/-! ## Products of subsets -/

/-- The left translate `aS` is the product of the sets `{a}` and `S`. -/
theorem left_translate (a : G) (S : Set G) : a • S = {a} * S := by
  ext x
  exact ⟨fun ⟨s, hs, e⟩ => ⟨a, rfl, s, hs, e⟩, fun ⟨_, h, s, hs, e⟩ => ⟨s, hs, by rw [← e, h]; rfl⟩⟩

/-- The right translate `Sa` is the product of the sets `S` and `{a}`. -/
theorem right_translate (a : G) (S : Set G) : op a • S = S * {a} := by
  ext x
  exact ⟨fun ⟨s, hs, e⟩ => ⟨s, hs, a, rfl, e⟩, fun ⟨s, hs, _, h, e⟩ => ⟨s, hs, by rw [← e, h]; rfl⟩⟩

/-- Both bracketings are the set of all triple products. -/
theorem triple_products (S T U : Set G) :
    (S * T) * U = {x | ∃ s ∈ S, ∃ t ∈ T, ∃ u ∈ U, x = s * t * u} ∧
    S * (T * U) = {x | ∃ s ∈ S, ∃ t ∈ T, ∃ u ∈ U, x = s * t * u} := by
  constructor <;> ext x <;> constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, u, hu, rfl⟩
    exact ⟨s, hs, t, ht, u, hu, rfl⟩
  · rintro ⟨s, hs, t, ht, u, hu, rfl⟩
    exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, u, hu, rfl⟩
  · rintro ⟨s, hs, _, ⟨t, ht, u, hu, rfl⟩, rfl⟩
    exact ⟨s, hs, t, ht, u, hu, (mul_assoc s t u).symm⟩
  · rintro ⟨s, hs, t, ht, u, hu, rfl⟩
    exact ⟨s, hs, t * u, ⟨t, ht, u, hu, rfl⟩, (mul_assoc s t u).symm⟩

/-- `grp.cosets.set-product-laws.proof-unwind-the-definitions`. Each law for sets is the law for elements
applied to all elements at once; the translation laws are the case of a one-element set. -/
theorem set_product_laws :
    (∀ S T U : Set G, (S * T) * U = S * (T * U) ∧
      (S * T) * U = {x | ∃ s ∈ S, ∃ t ∈ T, ∃ u ∈ U, x = s * t * u}) ∧
    (∀ (S : Set G) (a b : G), (a * b) • S = a • (b • S) ∧ op b • (op a • S) = op (a * b) • S ∧
      op b • (a • S) = a • (op b • S)) ∧
    (∀ S : Set G, (1 : G) • S = S ∧ op (1 : G) • S = S) ∧
    (∀ S T : Set G, (S * T)⁻¹ = T⁻¹ * S⁻¹ ∧ S⁻¹⁻¹ = S) ∧
    (∀ (S T : Set G) (a : G),
      (a⁻¹ • (a • S) = S ∧ (a • S = a • T ↔ S = T) ∧ (a • S ⊆ a • T ↔ S ⊆ T)) ∧
      (op a⁻¹ • (op a • S) = S ∧ (op a • S = op a • T ↔ S = T) ∧ (op a • S ⊆ op a • T ↔ S ⊆ T))) ∧
    (∀ H : Subgroup G,
      (∀ h ∈ H, h • (H : Set G) = H ∧ op h • (H : Set G) = H) ∧
      (H : Set G) * H = H ∧ (H : Set G)⁻¹ = H) := by
  have assoc (S T U : Set G) : (S * T) * U = S * (T * U) :=
    (triple_products S T U).1.trans (triple_products S T U).2.symm
  have single (a b : G) : ({a * b} : Set G) = {a} * {b} := by
    ext x
    simp
  have translate (S : Set G) (a b : G) : (a * b) • S = a • (b • S) ∧
      op b • (op a • S) = op (a * b) • S ∧ op b • (a • S) = a • (op b • S) := by
    simp only [left_translate, right_translate, single]
    exact ⟨assoc _ _ _, assoc _ _ _, assoc _ _ _⟩
  have unit (S : Set G) : (1 : G) • S = S ∧ op (1 : G) • S = S := by
    constructor <;> ext x <;> constructor
    · rintro ⟨s, hs, rfl⟩
      change 1 * s ∈ S
      rwa [one_mul]
    · exact fun hx => ⟨x, hx, one_mul x⟩
    · rintro ⟨s, hs, rfl⟩
      change s * 1 ∈ S
      rwa [mul_one]
    · exact fun hx => ⟨x, hx, mul_one x⟩
  have undoLeft (S : Set G) (a : G) : a⁻¹ • (a • S) = S := by
    rw [← (translate S a⁻¹ a).1, inv_mul_cancel, (unit S).1]
  have undoRight (S : Set G) (a : G) : op a⁻¹ • (op a • S) = S := by
    rw [(translate S a a⁻¹).2.1, mul_inv_cancel, (unit S).2]
  have monoLeft {S T : Set G} (a : G) (h : S ⊆ T) : a • S ⊆ a • T := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, h hs, rfl⟩
  have monoRight {S T : Set G} (a : G) (h : S ⊆ T) : op a • S ⊆ op a • T := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, h hs, rfl⟩
  refine ⟨fun S T U => ⟨assoc S T U, (triple_products S T U).1⟩, translate, unit, ?_, ?_, ?_⟩
  · intro S T
    constructor
    · ext x
      rw [Set.mem_inv]
      constructor
      · rintro ⟨s, hs, t, ht, e⟩
        refine ⟨t⁻¹, Set.inv_mem_inv.mpr ht, s⁻¹, Set.inv_mem_inv.mpr hs, ?_⟩
        change s * t = x⁻¹ at e
        change t⁻¹ * s⁻¹ = x
        rw [← mul_inv_rev, e, inv_inv]
      · rintro ⟨t, ht, s, hs, rfl⟩
        exact ⟨s⁻¹, hs, t⁻¹, ht, (mul_inv_rev t s).symm⟩
    · ext x
      rw [Set.mem_inv, Set.mem_inv, inv_inv]
  · intro S T a
    refine ⟨⟨undoLeft S a, ⟨fun h => ?_, fun h => h ▸ rfl⟩, fun h => ?_, monoLeft a⟩,
      ⟨undoRight S a, ⟨fun h => ?_, fun h => h ▸ rfl⟩, fun h => ?_, monoRight a⟩⟩
    · rw [← undoLeft S a, h, undoLeft T a]
    · simpa only [undoLeft] using monoLeft a⁻¹ h
    · rw [← undoRight S a, h, undoRight T a]
    · simpa only [undoRight] using monoRight a⁻¹ h
  · intro H
    refine ⟨fun h hh => ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩,
      Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact H.mul_mem hh hk
    · exact fun k hk => ⟨h⁻¹ * k, H.mul_mem (H.inv_mem hh) hk, mul_inv_cancel_left h k⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact H.mul_mem hk hh
    · exact fun k hk => ⟨k * h⁻¹, H.mul_mem hk (H.inv_mem hh), inv_mul_cancel_right k h⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact H.mul_mem ha hb
    · exact fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩
    · exact fun k hk => inv_inv k ▸ H.inv_mem hk
    · exact fun k hk => H.inv_mem hk

/-! ## Two subgroups of index two -/

open Classical in
/-- The parity map of a subgroup: `1` on the subgroup and `-1` outside it. -/
noncomputable def parity (H : Subgroup G) (g : G) : ℤˣ := if g ∈ H then 1 else -1

theorem parity_eq_one {H : Subgroup G} {g : G} : parity H g = 1 ↔ g ∈ H := by
  by_cases h : g ∈ H <;> simp [parity, h]

theorem parity_of_notMem {H : Subgroup G} {g : G} (h : g ∉ H) : parity H g = -1 := by
  simp [parity, h]

/-- The parity rule for a subgroup of index two. -/
noncomputable def parityHom (H : Subgroup G) (hH : H.index = 2) : G →* ℤˣ :=
  MonoidHom.mk' (parity H) fun a b => by
    have := mul_mem_iff_of_index_two hH (a := a) (b := b)
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp_all [parity]

/-- A subgroup not contained in `H`, of index two, is cut by `H` in half. -/
theorem relIndex_of_index_two {H K : Subgroup G} (hH : H.index = 2) (h : ¬ K ≤ H) :
    H.relIndex K = 2 := by
  obtain ⟨x, hxK, hxH⟩ := not_le_iff_exists_mem_notMem.mp h
  refine index_eq_two_iff.mpr ⟨⟨x, hxK⟩, fun b => ?_⟩
  have := mul_mem_iff_of_index_two hH (a := (b : G)) (b := x)
  simp only [mem_subgroupOf, Subgroup.coe_mul]
  by_cases hb : (b : G) ∈ H <;> simp_all [Xor]

theorem not_le_of_index_two {H K : Subgroup G} (hH : H.index = 2) (hK : K.index = 2) (hne : H ≠ K) :
    ¬ H ≤ K := by
  intro h
  have tower := relIndex_mul_index h
  rw [hH, hK] at tower
  exact hne (le_antisymm h (relIndex_eq_one.mp (by omega)))

/-- `grp.cosets.two-subgroups-of-index-two.proof-parity-in-each`. The pair of the signs in `H` and `K` is
constant on the cosets of `D`; it takes four values and there are four cosets, so each value is one coset.
The product of the two signs is a homomorphism with kernel `L`, and a subgroup of index two containing `D`
consists of `D` and exactly one further coset. -/
theorem two_subgroups_of_index_two (H K : Subgroup G) (hne : H ≠ K) (hH : H.index = 2)
    (hK : K.index = 2) :
    ((¬ H ≤ K ∧ ¬ K ≤ H) ∧ (H ⊓ K).relIndex H = 2 ∧ (H ⊓ K).relIndex K = 2 ∧ (H ⊓ K).index = 4) ∧
    (Set.range fun g : G => g • ((H ⊓ K : Subgroup G) : Set G)) =
      {((H ⊓ K : Subgroup G) : Set G), (H : Set G) \ K, (K : Set G) \ H, ((H : Set G) ∪ K)ᶜ} ∧
    ∃ L : Subgroup G,
      ((L : Set G) = ((H ⊓ K : Subgroup G) : Set G) ∪ ((H : Set G) ∪ K)ᶜ ∧
        (∀ g : G, g ∈ L ↔ (g ∈ H ∧ g ∈ K) ∨ (g ∉ H ∧ g ∉ K)) ∧
        L.index = 2 ∧ L ≠ H ∧ L ≠ K ∧ ∀ g : G, parity L g = parity H g * parity K g) ∧
      (∀ M : Subgroup G, M.index = 2 ∧ H ⊓ K ≤ M ↔ M = H ∨ M = K ∨ M = L) ∧
      (∀ g : G, g ∉ H ⊓ K →
        (g ∈ H ∧ g ∉ K ∧ g ∉ L) ∨ (g ∉ H ∧ g ∈ K ∧ g ∉ L) ∨ (g ∉ H ∧ g ∉ K ∧ g ∈ L)) := by
  -- Part 1.
  have nHK := not_le_of_index_two hH hK hne
  have nKH := not_le_of_index_two hK hH hne.symm
  have rK : (H ⊓ K).relIndex K = 2 := by rw [inf_relIndex_right, relIndex_of_index_two hH nKH]
  have rH : (H ⊓ K).relIndex H = 2 := by rw [inf_relIndex_left, relIndex_of_index_two hK nHK]
  have four : (H ⊓ K).index = 4 := by
    rw [← relIndex_mul_index (inf_le_right : H ⊓ K ≤ K), rK, hK]
  obtain ⟨y, yH, yK⟩ := not_le_iff_exists_mem_notMem.mp nHK
  obtain ⟨x, xK, xH⟩ := not_le_iff_exists_mem_notMem.mp nKH
  -- The pair of signs, and its four values.
  let p : G →* ℤˣ × ℤˣ := (parityHom H hH).prod (parityHom K hK)
  have p_apply (g : G) : p g = (parity H g, parity K g) := rfl
  have ker_p : p.ker = H ⊓ K := by
    ext g
    rw [MonoidHom.mem_ker, p_apply, Prod.mk_eq_one, parity_eq_one, parity_eq_one, mem_inf]
  have px : p x = (-1, 1) := by rw [p_apply, parity_of_notMem xH, parity_eq_one.mpr xK]
  have py : p y = (1, -1) := by rw [p_apply, parity_of_notMem yK, parity_eq_one.mpr yH]
  have pxy : p (x * y) = (-1, -1) := by rw [map_mul, px, py]; rfl
  have onto : Function.Surjective p := by
    rintro ⟨u, v⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    exacts [⟨1, map_one p⟩, ⟨y, py⟩, ⟨x, px⟩, ⟨x * y, pxy⟩]
  -- Four values on four cosets: each value is taken on exactly one coset.
  have const (a b : G) (h : (a : G ⧸ (H ⊓ K)) = b) : p a = p b := by
    have h' : a⁻¹ * b ∈ p.ker := ker_p ▸ QuotientGroup.eq.mp h
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h'
    exact h'
  let pbar : G ⧸ (H ⊓ K) → ℤˣ × ℤˣ := Quotient.lift p fun a b h => const a b (Quotient.sound h)
  have finite : Finite (G ⧸ (H ⊓ K)) := Nat.finite_of_card_ne_zero (by
    change (H ⊓ K).index ≠ 0
    omega)
  have inj : Function.Injective pbar := by
    refine (Function.Surjective.bijective_of_nat_card_le (f := pbar) ?_ ?_).1
    · intro s
      obtain ⟨g, hg⟩ := onto s
      exact ⟨(g : G ⧸ (H ⊓ K)), hg⟩
    · change (H ⊓ K).index ≤ _
      rw [four, Nat.card_eq_fintype_card]
      decide
  have coset (g : G) : g • ((H ⊓ K : Subgroup G) : Set G) = {t | p t = p g} := by
    ext t
    rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq, Set.mem_ofPred_eq]
    exact ⟨fun h => (const _ _ h).symm, fun h => inj h.symm⟩
  have value_one : {t | p t = (1, 1)} = ((H ⊓ K : Subgroup G) : Set G) := by
    ext t
    simp [p_apply, parity_eq_one]
  have neg_iff (J : Subgroup G) (t : G) : parity J t = -1 ↔ t ∉ J := by
    by_cases h : t ∈ J <;> simp [parity, h]
  have value_y : {t | p t = (1, -1)} = (H : Set G) \ K := by
    ext t
    simp [p_apply, parity_eq_one, neg_iff]
  have value_x : {t | p t = (-1, 1)} = (K : Set G) \ H := by
    ext t
    simp [p_apply, parity_eq_one, neg_iff, and_comm]
  have value_xy : {t | p t = (-1, -1)} = ((H : Set G) ∪ K)ᶜ := by
    ext t
    simp [p_apply, neg_iff]
  -- Part 3: the product of the two signs.
  let l : G →* ℤˣ := parityHom H hH * parityHom K hK
  have l_apply (g : G) : l g = parity H g * parity K g := rfl
  have memL (g : G) : g ∈ l.ker ↔ (g ∈ H ∧ g ∈ K) ∨ (g ∉ H ∧ g ∉ K) := by
    rw [MonoidHom.mem_ker, l_apply]
    by_cases h : g ∈ H <;> by_cases k : g ∈ K <;> simp [parity, h, k]
  have ly : l y = -1 := by rw [l_apply, parity_eq_one.mpr yH, parity_of_notMem yK, one_mul]
  have lonto : Function.Surjective l := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    exacts [⟨1, map_one l⟩, ⟨y, ly⟩]
  have indexL : l.ker.index = 2 := by
    rw [index_ker, MonoidHom.range_eq_top.mpr lonto, card_top, Nat.card_eq_fintype_card]
    decide
  have yL : y ∉ l.ker := by rw [memL]; tauto
  have xL : x ∉ l.ker := by rw [memL]; tauto
  refine ⟨⟨⟨nHK, nKH⟩, rH, rK, four⟩, ?_, l.ker, ⟨?_, memL, indexL, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Part 2.
    simp only [coset]
    rw [← value_one, ← value_y, ← value_x, ← value_xy]
    ext s
    constructor
    · rintro ⟨g, rfl⟩
      rcases hg : p g with ⟨u, v⟩
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hg]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, by simp only [map_one]; rfl⟩
      · exact ⟨y, by simp only [py]⟩
      · exact ⟨x, by simp only [px]⟩
      · exact ⟨x * y, by simp only [pxy]⟩
  · ext g
    simp only [SetLike.mem_coe, memL, Set.mem_union, Set.mem_compl_iff, mem_inf, not_or]
  · exact fun h => yL (h ▸ yH)
  · exact fun h => xL (h ▸ xK)
  · intro g
    rw [← l_apply]
    by_cases h : g ∈ l.ker
    · rw [parity_eq_one.mpr h, MonoidHom.mem_ker.mp h]
    · rw [parity_of_notMem h]
      exact ((Int.units_eq_one_or (l g)).resolve_left h).symm
  · -- Part 4.
    intro M
    constructor
    · rintro ⟨hM, hD⟩
      have two : Nat.card (M.map p) = 2 := by
        rw [← relIndex_ker, ker_p]
        have := relIndex_mul_index hD
        rw [hM, four] at this
        omega
      have union (g : G) : g ∈ M ↔ p g ∈ M.map p := by
        refine ⟨fun h => ⟨g, h, rfl⟩, ?_⟩
        rintro ⟨m, hm, e⟩
        have : m⁻¹ * g ∈ M := hD (by
          rw [← ker_p, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]; exact e)
        simpa using M.mul_mem hm this
      -- `M` is `D` with exactly one further value `s` of the pair of signs.
      obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp
        ((Nat.card_coe_set_eq ((M.map p : Subgroup (ℤˣ × ℤˣ)) : Set (ℤˣ × ℤˣ))).symm.trans two)
      have one : (1 : ℤˣ × ℤˣ) ∈ ({a, b} : Set (ℤˣ × ℤˣ)) := hset ▸ (M.map p).one_mem
      obtain ⟨s, hs, hMs⟩ : ∃ s : ℤˣ × ℤˣ, s ≠ 1 ∧ ∀ g, g ∈ M ↔ p g = 1 ∨ p g = s := by
        rcases one with rfl | h
        · exact ⟨b, hab.symm, fun g => by rw [union, ← SetLike.mem_coe, hset]; rfl⟩
        · obtain rfl : (1 : ℤˣ × ℤˣ) = b := h
          refine ⟨a, hab, fun g => ?_⟩
          rw [union, ← SetLike.mem_coe, hset, Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
      have signs (g : G) : (p g = (1, 1) ↔ g ∈ H ∧ g ∈ K) ∧ (p g = (1, -1) ↔ g ∈ H ∧ g ∉ K) ∧
          (p g = (-1, 1) ↔ g ∉ H ∧ g ∈ K) ∧ (p g = (-1, -1) ↔ g ∉ H ∧ g ∉ K) := by
        simp only [p_apply, Prod.mk.injEq, parity_eq_one, neg_iff, and_self]
      obtain ⟨u, v⟩ := s
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
      · exact absurd rfl hs
      · refine Or.inl (Subgroup.ext fun g => ?_)
        rw [hMs, show (1 : ℤˣ × ℤˣ) = (1, 1) from rfl, (signs g).1, (signs g).2.1]
        tauto
      · refine Or.inr (Or.inl (Subgroup.ext fun g => ?_))
        rw [hMs, show (1 : ℤˣ × ℤˣ) = (1, 1) from rfl, (signs g).1, (signs g).2.2.1]
        tauto
      · refine Or.inr (Or.inr (Subgroup.ext fun g => ?_))
        rw [hMs, show (1 : ℤˣ × ℤˣ) = (1, 1) from rfl, (signs g).1, (signs g).2.2.2, memL]
    · rintro (rfl | rfl | rfl)
      · exact ⟨hH, inf_le_left⟩
      · exact ⟨hK, inf_le_right⟩
      · exact ⟨indexL, fun g hg => (memL g).mpr (Or.inl hg)⟩
  · intro g hg
    rw [mem_inf] at hg
    rw [memL]
    tauto

end Arche.Lessons.GroupProofs.Cosets.SubsetProductsAndIndexTwo
