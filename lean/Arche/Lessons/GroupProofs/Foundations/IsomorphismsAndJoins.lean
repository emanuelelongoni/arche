import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# What an isomorphism preserves, and the join as a set of products

Two proofs that isomorphisms keep orders, one by carrying each equation across the map and one by
counting powers, and the description of a join of subgroups by products from the union.
An isomorphism is a bijective map `f` with `f (x * y) = f x * f y`; nothing more is assumed.
-/

namespace Arche.Lessons.GroupProofs.Foundations.IsomorphismsAndJoins

open Subgroup

/-! ### Isomorphisms -/

section Hom

variable {G H : Type*} [Group G] [Group H] {f : G → H}

/-- Part 1 for the identity: cancel `f 1` in `f 1 * f 1 = f 1`. -/
theorem image_one (hf : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 := by
  have h : f 1 * f 1 = f 1 * 1 := by rw [← hf, mul_one, mul_one]
  exact mul_left_cancel h

/-- Part 1 for inverses: `f x⁻¹` is a right inverse of `f x`. -/
theorem image_inv (hf : ∀ x y, f (x * y) = f x * f y) (x : G) : f x⁻¹ = (f x)⁻¹ := by
  have h : f x * f x⁻¹ = 1 := by rw [← hf, mul_inv_cancel, image_one hf]
  exact eq_inv_of_mul_eq_one_right h

/-- Part 1 for powers with exponent `k ≥ 0`, by induction. -/
theorem image_pow (hf : ∀ x y, f (x * y) = f x * f y) (x : G) (k : ℕ) : f (x ^ k) = f x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, image_one hf]
  | succ k ih => rw [pow_succ, hf, ih, pow_succ]

/-- Part 1 for all integer powers; a negative power of `x` is a power of `x⁻¹`. -/
theorem image_zpow (hf : ∀ x y, f (x * y) = f x * f y) (x : G) (k : ℤ) : f (x ^ k) = f x ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, image_pow hf]
  · rw [zpow_neg, ← inv_zpow, zpow_natCast, image_pow hf, image_inv hf, zpow_neg, ← inv_zpow,
      zpow_natCast]

/-- Part 4, first sentence: the image of the powers of `x` is the set of powers of `f x`. -/
theorem image_zpowers (hf : ∀ x y, f (x * y) = f x * f y) (x : G) :
    f '' (zpowers x : Set G) = (zpowers (f x) : Set H) := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, (image_zpow hf x k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨x ^ k, ⟨k, rfl⟩, image_zpow hf x k⟩

/-- The inverse map of an isomorphism is an isomorphism. -/
theorem exists_inverse (hf : ∀ x y, f (x * y) = f x * f y) (hb : Function.Bijective f) :
    ∃ g : H → G, (∀ x y, g (x * y) = g x * g y) ∧ Function.Bijective g ∧ ∀ x, g (f x) = x := by
  obtain ⟨g, hgf, hfg⟩ := Function.bijective_iff_has_inverse.mp hb
  refine ⟨g, fun x y => hb.1 ?_, Function.bijective_iff_has_inverse.mpr ⟨f, hfg, hgf⟩, hgf⟩
  rw [hfg, hf, hfg, hfg]

/-- One direction of part 3. -/
theorem comm_of_surjective (hf : ∀ x y, f (x * y) = f x * f y) (hs : Function.Surjective f)
    (hG : ∀ a b : G, a * b = b * a) (y z : H) : y * z = z * y := by
  obtain ⟨a, rfl⟩ := hs y
  obtain ⟨b, rfl⟩ := hs z
  rw [← hf, hG, hf]

/-- One direction of the last sentence of part 4. -/
theorem generates_of_surjective (hf : ∀ x y, f (x * y) = f x * f y)
    (hs : Function.Surjective f) {g : G} (hg : zpowers g = ⊤) : zpowers (f g) = ⊤ := by
  apply SetLike.coe_injective
  rw [← image_zpowers hf, hg, coe_top, coe_top, Set.image_univ, hs.range_eq]

/-- From equal orders and bijectivity: a bijection between the elements of each order. The value
`0` of `orderOf` stands for infinite order. -/
theorem bijOn_order (hb : Function.Bijective f) (ho : ∀ x, orderOf (f x) = orderOf x) (d : ℕ) :
    Set.BijOn f {x | orderOf x = d} {y | orderOf y = d} := by
  refine ⟨fun x hx => (ho x).trans hx, hb.1.injOn, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hb.2 y
  exact ⟨x, (ho x).symm.trans hy, rfl⟩

end Hom

/-- Atom `grp.foundations.isomorphism-preserves-order.proof-transport-each-equation`.
Part 1 is proved from `f (x * y) = f x * f y` alone; `x` and `f x` then have the same exponents,
hence the same least positive one; parts 3 and 4 use the inverse map for the converses.
The two clauses at the end are the closing remarks of the statement. -/
theorem isomorphismPreservesOrder :
    (∀ (G H : Type*) [Group G] [Group H] (f : G → H), (∀ x y, f (x * y) = f x * f y) →
      f 1 = 1 ∧ (∀ x, f x⁻¹ = (f x)⁻¹) ∧ (∀ x (k : ℤ), f (x ^ k) = f x ^ k) ∧
      (∀ x, f '' (zpowers x : Set G) = (zpowers (f x) : Set H)) ∧
      (Function.Bijective f →
        (∀ x, (IsOfFinOrder (f x) ↔ IsOfFinOrder x) ∧ orderOf (f x) = orderOf x) ∧
        (∀ d : ℕ, 0 < d → Set.BijOn f {x | orderOf x = d} {y | orderOf y = d}) ∧
        Set.BijOn f {x | ¬ IsOfFinOrder x} {y | ¬ IsOfFinOrder y} ∧
        ((∀ a b : G, a * b = b * a) ↔ ∀ a b : H, a * b = b * a) ∧
        (∀ g, zpowers g = ⊤ ↔ zpowers (f g) = ⊤) ∧
        (IsCyclic G ↔ IsCyclic H))) ∧
    (∃ f : Equiv.Perm (Fin 3) → Unit, (∀ x y, f (x * y) = f x * f y) ∧
      (∃ x, orderOf (f x) ≠ orderOf x) ∧
      (¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) ∧ (∀ a b : Unit, a * b = b * a) ∧
      ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧ IsCyclic Unit ∧
      ∃ g, zpowers (f g) = ⊤ ∧ zpowers g ≠ ⊤) ∧
    (∃ f : Multiplicative ℤ → Multiplicative ℤ, Function.Bijective f ∧
      (∀ x, orderOf (f x) = orderOf x) ∧ ¬ ∀ x y, f (x * y) = f x * f y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ f hf
    refine ⟨image_one hf, image_inv hf, image_zpow hf, image_zpowers hf, fun hb => ?_⟩
    -- the same exponents
    have hexp : ∀ x (k : ℤ), x ^ k = 1 ↔ f x ^ k = 1 := by
      intro x k
      constructor
      · intro h
        rw [← image_zpow hf, h, image_one hf]
      · intro h
        apply hb.1
        rw [image_zpow hf, h, image_one hf]
    have hexpNat : ∀ x (k : ℕ), x ^ k = 1 ↔ f x ^ k = 1 := by
      intro x k
      simpa only [zpow_natCast] using hexp x k
    have hfin : ∀ x, IsOfFinOrder (f x) ↔ IsOfFinOrder x := by
      intro x
      simp only [isOfFinOrder_iff_pow_eq_one, hexpNat x]
    -- the least positive exponent
    have hord : ∀ x, orderOf (f x) = orderOf x := by
      intro x
      by_cases hx : IsOfFinOrder x
      · refine le_antisymm ?_ ?_
        · exact orderOf_le_of_pow_eq_one hx.orderOf_pos ((hexpNat x _).mp (pow_orderOf_eq_one x))
        · exact orderOf_le_of_pow_eq_one ((hfin x).mpr hx).orderOf_pos
            ((hexpNat x _).mpr (pow_orderOf_eq_one (f x)))
      · rw [orderOf_eq_zero hx, orderOf_eq_zero (mt (hfin x).mp hx)]
    have hinf := bijOn_order hb hord 0
    simp only [orderOf_eq_zero_iff] at hinf
    obtain ⟨g, hg, hgb, hgf⟩ := exists_inverse hf hb
    have hgen : ∀ x, zpowers x = ⊤ ↔ zpowers (f x) = ⊤ := by
      refine fun x => ⟨generates_of_surjective hf hb.2, fun h => ?_⟩
      have := generates_of_surjective hg hgb.2 h
      rwa [hgf] at this
    refine ⟨fun x => ⟨hfin x, hord x⟩, fun d _ => bijOn_order hb hord d, hinf,
      ⟨comm_of_surjective hf hb.2, comm_of_surjective hg hgb.2⟩, hgen, ?_⟩
    rw [isCyclic_iff_exists_zpowers_eq_top, isCyclic_iff_exists_zpowers_eq_top]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨f x, (hgen x).mp hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hb.2 y
      exact ⟨x, (hgen x).mpr hy⟩
  · have hnc : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by decide
    refine ⟨fun _ => 1, fun _ _ => rfl, ⟨Equiv.swap 0 1, ?_⟩, hnc, fun _ _ => rfl, ?_,
      inferInstance, 1, Subsingleton.elim _ _, ?_⟩
    · intro h
      have h1 : orderOf (Equiv.swap (0 : Fin 3) 1) = 1 := h.symm.trans orderOf_one
      exact absurd (orderOf_eq_one_iff.mp h1) (by decide)
    · intro hc
      obtain ⟨g, hg⟩ := hc
      refine hnc fun a b => ?_
      obtain ⟨i, rfl⟩ := hg a
      obtain ⟨j, rfl⟩ := hg b
      exact (Commute.refl g).zpow_zpow i j
    · rw [zpowers_one_eq_bot]
      exact bot_ne_top
  · -- exchange `1` and `2` in the integers
    let f : Multiplicative ℤ → Multiplicative ℤ :=
      Equiv.swap (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2)
    have h1 : f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 := Equiv.swap_apply_left _ _
    have h2 : f (Multiplicative.ofAdd 2) = Multiplicative.ofAdd 1 := Equiv.swap_apply_right _ _
    have hinf : ∀ x : Multiplicative ℤ, x ≠ 1 → orderOf x = 0 := by
      intro x hx
      rw [orderOf_eq_zero_iff']
      intro n hn h
      have h' : (n : ℤ) * x.toAdd = 0 := by
        simpa using congrArg Multiplicative.toAdd h
      rcases mul_eq_zero.mp h' with h0 | h0
      · omega
      · exact hx (Multiplicative.toAdd.injective h0)
    have f1 : f 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have hbij : Function.Bijective f := Equiv.bijective _
    refine ⟨f, hbij, fun x => ?_, fun h => ?_⟩
    · by_cases hx : x = 1
      · rw [hx, f1]
      · rw [hinf x hx, hinf (f x) fun h => hx (hbij.1 (h.trans f1.symm))]
    · have h3 := h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      rw [h1, show (Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd 1) =
        Multiplicative.ofAdd 2 from rfl, h2] at h3
      exact absurd h3 (by decide)

/-- Atom `grp.foundations.isomorphism-preserves-order.proof-count-the-powers`.
The map `f` restricts to a bijection from the powers of `x` onto the powers of `f x`, and the
order of an element is the number of its powers. -/
theorem elementOrdersByCountingPowers {G H : Type*} [Group G] [Group H] (f : G → H)
    (hf : ∀ x y, f (x * y) = f x * f y) (hb : Function.Bijective f) :
    (∀ x, (IsOfFinOrder x ∧ IsOfFinOrder (f x) ∧ orderOf x = orderOf (f x)) ∨
      (¬ IsOfFinOrder x ∧ ¬ IsOfFinOrder (f x))) ∧
    (∀ d : ℕ, 0 < d → Set.BijOn f {x | orderOf x = d} {y | orderOf y = d}) ∧
    Set.BijOn f {x | ¬ IsOfFinOrder x} {y | ¬ IsOfFinOrder y} := by
  let F : G →* H := MonoidHom.mk' f hf
  have hpow : ∀ x (k : ℤ), f (x ^ k) = f x ^ k := fun x k => map_zpow F x k
  have himage : ∀ x, Set.BijOn f (zpowers x : Set G) (zpowers (f x) : Set H) := by
    refine fun x => ⟨?_, hb.1.injOn, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨k, (hpow x k).symm⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨x ^ k, ⟨k, rfl⟩, hpow x k⟩
  have hcard : ∀ x, orderOf (f x) = orderOf x := by
    intro x
    have h : Nat.card (zpowers x) = Nat.card (zpowers (f x)) :=
      Nat.card_congr (himage x).equiv
    rw [Nat.card_zpowers, Nat.card_zpowers] at h
    exact h.symm
  have hfin : ∀ x, IsOfFinOrder x ↔ IsOfFinOrder (f x) := by
    intro x
    rw [← orderOf_pos_iff, ← orderOf_pos_iff, hcard]
  have hinf := bijOn_order hb hcard 0
  simp only [orderOf_eq_zero_iff] at hinf
  refine ⟨fun x => ?_, fun d _ => bijOn_order hb hcard d, hinf⟩
  by_cases hx : IsOfFinOrder x
  · exact Or.inl ⟨hx, (hfin x).mp hx, (hcard x).symm⟩
  · exact Or.inr ⟨hx, mt (hfin x).mpr hx⟩

/-! ### The join -/

/-- The product `h₁ * k₁ * h₂ * k₂ * ⋯ * hₘ * kₘ` of a list of pairs `(hⱼ, kⱼ)`. -/
def alternatingProduct {G : Type*} [Group G] : List (G × G) → G
  | [] => 1
  | (h, k) :: t => h * k * alternatingProduct t

/-- Merging: a product of elements of `H ∪ K` is an alternating product. A new first factor is
multiplied into the first run if it lies in the same subgroup, and otherwise starts a run. -/
theorem exists_alternating {G : Type*} [Group G] (H K : Subgroup G) (l : List G)
    (hl : ∀ u ∈ l, u ∈ H ∨ u ∈ K) :
    ∃ t : List (G × G), (∀ p ∈ t, p.1 ∈ H ∧ p.2 ∈ K) ∧ alternatingProduct t = l.prod := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons u l ih =>
    obtain ⟨t, ht, hprod⟩ := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
    rw [List.prod_cons, ← hprod]
    rcases hl u List.mem_cons_self with hu | hu
    · match t, ht with
      | [], _ =>
        exact ⟨[(u, 1)], by simpa using hu, by simp [alternatingProduct]⟩
      | (h, k) :: t, ht =>
        obtain ⟨hhk, ht'⟩ := List.forall_mem_cons.mp ht
        exact ⟨(u * h, k) :: t, List.forall_mem_cons.mpr ⟨⟨H.mul_mem hu hhk.1, hhk.2⟩, ht'⟩,
          by simp only [alternatingProduct, mul_assoc]⟩
    · match t, ht with
      | [], _ =>
        exact ⟨[(1, u)], by simpa using hu, by simp [alternatingProduct]⟩
      | (h, k) :: t, ht =>
        obtain ⟨hhk, ht'⟩ := List.forall_mem_cons.mp ht
        by_cases h1 : h = 1
        · subst h1
          exact ⟨(1, u * k) :: t, List.forall_mem_cons.mpr ⟨⟨H.one_mem, K.mul_mem hu hhk.2⟩, ht'⟩,
            by simp only [alternatingProduct, mul_assoc, one_mul]⟩
        · exact ⟨(1, u) :: (h, k) :: t, List.forall_mem_cons.mpr ⟨⟨H.one_mem, hu⟩, ht⟩,
            by simp only [alternatingProduct, one_mul]⟩

/-- An alternating product is the product of a list of elements of `H ∪ K`. -/
theorem exists_list_of_alternating {G : Type*} [Group G] (H K : Subgroup G) (t : List (G × G))
    (ht : ∀ p ∈ t, p.1 ∈ H ∧ p.2 ∈ K) :
    ∃ l : List G, (∀ u ∈ l, u ∈ H ∨ u ∈ K) ∧ l.prod = alternatingProduct t := by
  induction t with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons p t ih =>
    obtain ⟨hp, ht'⟩ := List.forall_mem_cons.mp ht
    obtain ⟨l, hl, hprod⟩ := ih ht'
    refine ⟨p.1 :: p.2 :: l, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨Or.inl hp.1, List.forall_mem_cons.mpr ⟨Or.inr hp.2, hl⟩⟩
    · rw [List.prod_cons, List.prod_cons, hprod, ← mul_assoc]; rfl

/-- The first statement: in a word in the union every inverse letter already lies in the union. -/
theorem join_eq_products {G : Type*} [Group G] {ι : Sort*} (H : ι → Subgroup G) :
    ((⨆ i, H i : Subgroup G) : Set G) =
      {x | ∃ l : List G, (∀ u ∈ l, u ∈ ⋃ i, (H i : Set G)) ∧ l.prod = x} := by
  rw [iSup_eq_closure]
  ext x
  constructor
  · intro hx
    rw [SetLike.mem_coe, ← mem_toSubmonoid, closure_toSubmonoid] at hx
    obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hx
    refine ⟨l, fun u hu => ?_, hprod⟩
    rcases hl u hu with h | h
    · exact h
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨i, by simpa using (H i).inv_mem hi⟩
  · rintro ⟨l, hl, rfl⟩
    exact list_prod_mem fun u hu => subset_closure (hl u hu)

/-- The powers of an element equal to its own inverse are `1` and the element. -/
theorem eq_one_or_self {G : Type*} [Group G] {s x : G} (hs : s * s = 1) (hx : x ∈ zpowers s) :
    x = 1 ∨ x = s := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · left; change s ^ (2 * m) = 1; rw [zpow_mul, zpow_two, hs, one_zpow]
  · right; change s ^ (2 * m + 1) = s; rw [zpow_add_one, zpow_mul, zpow_two, hs, one_zpow, one_mul]

/-- Atom `grp.foundations.join-is-products-from-the-union.proof-inverses-stay-in-the-union`.
The join is the set of values of words in the union, whose inverse letters lie in the union; for
two subgroups adjacent factors from the same subgroup are merged. The last clause is the closing
remark of the statement, in the symmetric group on three letters. -/
theorem joinIsProductsFromTheUnion :
    (∀ (G : Type*) [Group G] (ι : Type*) (H : ι → Subgroup G),
      ((⨆ i, H i : Subgroup G) : Set G) =
        {x | ∃ l : List G, (∀ u ∈ l, u ∈ ⋃ i, (H i : Set G)) ∧ l.prod = x}) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      ((H ⊔ K : Subgroup G) : Set G) =
        {x | ∃ t : List (G × G), (∀ p ∈ t, p.1 ∈ H ∧ p.2 ∈ K) ∧ alternatingProduct t = x}) ∧
    ∃ H K : Subgroup (Equiv.Perm (Fin 3)),
      {x | ∃ h ∈ H, ∃ k ∈ K, h * k = x} ⊂ ((H ⊔ K : Subgroup (Equiv.Perm (Fin 3))) : Set _) := by
  refine ⟨fun G _ ι H => join_eq_products H, fun G _ H K => ?_, ?_⟩
  · have two : ((H ⊔ K : Subgroup G) : Set G) =
        {x | ∃ l : List G, (∀ u ∈ l, u ∈ H ∨ u ∈ K) ∧ l.prod = x} := by
      rw [sup_eq_iSup, join_eq_products]
      simp only [Set.mem_iUnion, Bool.exists_bool, Bool.cond_true, Bool.cond_false, SetLike.mem_coe,
        or_comm]
    rw [two]
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact exists_alternating H K l hl
    · rintro ⟨t, ht, rfl⟩
      exact exists_list_of_alternating H K t ht
  · refine ⟨zpowers (Equiv.swap 0 1), zpowers (Equiv.swap 1 2), ?_, fun hsub => ?_⟩
    · rintro _ ⟨h, hh, k, hk, rfl⟩
      exact mul_mem (mem_sup_left hh) (mem_sup_right hk)
    · have hmem : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ∈
          (zpowers (Equiv.swap (0 : Fin 3) 1) ⊔ zpowers (Equiv.swap 1 2)) :=
        mul_mem (mem_sup_right (mem_zpowers _)) (mem_sup_left (mem_zpowers _))
      obtain ⟨h, hh, k, hk, e⟩ := hsub hmem
      rcases eq_one_or_self (by decide) hh with rfl | rfl <;>
        rcases eq_one_or_self (by decide) hk with rfl | rfl <;> revert e <;> decide

end Arche.Lessons.GroupProofs.Foundations.IsomorphismsAndJoins
