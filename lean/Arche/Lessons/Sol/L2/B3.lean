import Mathlib

/-!
# Witnesses of false claims about order, closure and equivalence

One theorem for each witness atom. Each states that the named object has the properties the atom
asserts of it, and that the refuted claim is therefore false.
-/

namespace Arche.Lessons.Sol.L2.B3

open Equiv

/-- A group of order at most five is commutative. -/
theorem comm_of_card_le_five {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 5) (a b : G) :
    a * b = b * a := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have key : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    have := Fact.mk hp
    have : IsCyclic G := isCyclic_of_prime_card hc
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with h1 | h2 | h3 | h4 | h5
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · exact key 2 Nat.prime_two h2
  · exact key 3 Nat.prime_three h3
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h4]; norm_num)
    exact this.is_comm.comm a b
  · exact key 5 Nat.prime_five h5

/-! ## The class of the identity -/

/-- The partition `{1, a}, {a²}` of the cyclic group of order three, as a relation. -/
def blockSetoid : Setoid (Multiplicative (ZMod 3)) :=
  Setoid.ker fun x => decide (Multiplicative.toAdd x = 2)

/-- `grp.order.false-class-of-identity-is-subgroup.witness` -/
theorem class_of_identity :
    let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    -- the class of the identity is `{1, a}`
    (∀ x, blockSetoid 1 x ↔ x = 1 ∨ x = a) ∧
    -- it is not closed under products
    a * a = a ^ 2 ∧ ¬ blockSetoid 1 (a * a) ∧
    (¬ ∃ H : Subgroup (Multiplicative (ZMod 3)), (H : Set _) = {x | blockSetoid 1 x}) ∧
    -- the claim is false
    (¬ ∀ (G : Type) [Group G] (r : Setoid G), ∃ H : Subgroup G, (H : Set G) = {x | r 1 x}) ∧
    -- no group of order one or two is a witness
    (∀ (G : Type*) [Group G], Nat.card G = 1 ∨ Nat.card G = 2 → ∀ r : Setoid G,
      ∃ H : Subgroup G, (H : Set G) = {x | r 1 x}) ∧
    -- compatibility on the left makes the class of `1` a subgroup `H` with `r` the relation of `H`
    (∀ (G : Type*) [Group G] (r : Setoid G), (∀ g x y : G, r x y → r (g * x) (g * y)) →
      ∃ H : Subgroup G, (H : Set G) = {x | r 1 x} ∧ (∀ x y, r x y ↔ x⁻¹ * y ∈ H) ∧
        ((∀ g x y : G, r x y → r (x * g) (y * g)) → H.Normal)) := by
  intro a
  have h1 : ∀ x, blockSetoid 1 x ↔ x = 1 ∨ x = a := by
    change ∀ x : Multiplicative (ZMod 3),
      (decide (Multiplicative.toAdd (1 : Multiplicative (ZMod 3)) = 2)
        = decide (Multiplicative.toAdd x = 2)) ↔ x = 1 ∨ x = Multiplicative.ofAdd 1
    decide
  have h2 : ¬ blockSetoid 1 (a * a) := by
    rw [h1]
    change ¬ (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1 = 1 ∨
      Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 1)
    decide
  have h3 : ¬ ∃ H : Subgroup (Multiplicative (ZMod 3)), (H : Set _) = {x | blockSetoid 1 x} := by
    rintro ⟨H, hH⟩
    have ha : a ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact (h1 a).2 (Or.inr rfl)
    have : a * a ∈ (H : Set _) := H.mul_mem ha ha
    rw [hH] at this
    exact h2 this
  refine ⟨h1, (sq a).symm, h2, h3, fun h => h3 (h _ blockSetoid), ?_, ?_⟩
  · intro G _ hG r
    rcases hG with hG | hG
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
      refine ⟨⊥, Set.ext fun x => ?_⟩
      rw [Subsingleton.elim x 1]
      simp
    · obtain ⟨y, z, hyz, huniv⟩ := Nat.card_eq_two_iff.mp hG
      have two : ∀ u v : G, u ≠ 1 → v ≠ 1 → u = v := by
        intro u v hu hv
        have m : ∀ w : G, w = y ∨ w = z := fun w => by
          have : w ∈ ({y, z} : Set G) := by rw [huniv]; trivial
          simpa using this
        rcases m u with rfl | rfl <;> rcases m v with rfl | rfl <;>
          rcases m 1 with h | h <;> simp_all
      by_cases hc : ∃ u, u ≠ 1 ∧ r 1 u
      · obtain ⟨u, hu, hr⟩ := hc
        refine ⟨⊤, Set.ext fun x => ?_⟩
        simp only [Subgroup.coe_top, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
        by_cases hx : x = 1
        · rw [hx]
        · rwa [two x u hx hu]
      · refine ⟨⊥, Set.ext fun x => ?_⟩
        simp only [Subgroup.coe_bot, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro rfl; exact r.refl' 1
        · intro hx
          by_contra hne
          exact hc ⟨x, hne, hx⟩
  · intro G _ r hl
    have key : ∀ x y, r x y ↔ r 1 (x⁻¹ * y) := by
      intro x y
      constructor
      · intro h
        simpa using hl x⁻¹ x y h
      · intro h
        simpa using hl x _ _ h
    let H : Subgroup G :=
      { carrier := {x | r 1 x}
        one_mem' := r.refl' 1
        mul_mem' := fun {x y} hx hy => by
          have := hl x 1 y hy
          rw [mul_one] at this
          exact r.trans' hx this
        inv_mem' := fun {x} hx => by
          have := hl x⁻¹ 1 x hx
          rw [mul_one, inv_mul_cancel] at this
          exact r.symm' this }
    refine ⟨H, rfl, key, fun hr => ⟨fun n hn g => ?_⟩⟩
    have h1' : r g (g * n) := by
      have := hl g 1 n hn
      simpa using this
    have h2' := hr g⁻¹ _ _ h1'
    rw [mul_inv_cancel] at h2'
    exact h2'

/-! ## Closure of an intersection -/

/-- "Generated subgroup" as a closure operator on the subsets of a group. -/
def genClosure (G : Type*) [Group G] : ClosureOperator (Set G) :=
  ClosureOperator.mk' (fun s => (Subgroup.closure s : Set G))
    (fun _ _ h => Subgroup.closure_mono h) (fun _ => Subgroup.subset_closure)
    (fun s => by simp [Subgroup.closure_eq])

@[simp] theorem genClosure_apply (G : Type*) [Group G] (s : Set G) :
    genClosure G s = (Subgroup.closure s : Set G) := rfl

/-- `grp.order.false-closure-of-intersection.witness` -/
theorem closure_of_intersection :
    let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    ({g} : Set _) ∩ {g ^ 2} = ∅ ∧
    Subgroup.closure (({g} : Set _) ∩ {g ^ 2}) = ⊥ ∧
    Subgroup.closure {g} = ⊤ ∧ Subgroup.closure {g ^ 2} = ⊤ ∧
    genClosure _ (({g} : Set _) ∩ {g ^ 2}) ≠ genClosure _ {g} ∩ genClosure _ {g ^ 2} ∧
    (¬ ∀ (X : Type) (c : ClosureOperator (Set X)) (A B : Set X), c (A ∩ B) = c A ∩ c B) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 1 ∨ Nat.card G = 2 → ∀ A B : Set G,
      Subgroup.closure (A ∩ B) = Subgroup.closure A ⊓ Subgroup.closure B) := by
  intro g
  have hI : ({g} : Set _) ∩ {g ^ 2} = ∅ := by
    have : g ≠ g ^ 2 := by
      change Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd (1 : ZMod 3) ^ 2
      decide
    simp [this]
  have h0 : Subgroup.closure (({g} : Set _) ∩ {g ^ 2}) = ⊥ := by
    rw [hI, Subgroup.closure_empty]
  have h1 : Subgroup.closure {g} = ⊤ := by
    rw [← Subgroup.zpowers_eq_closure, eq_top_iff]
    intro x _
    have : ∀ y : Multiplicative (ZMod 3), y = 1 ∨ y = Multiplicative.ofAdd 1 ∨
        y = Multiplicative.ofAdd 1 ^ 2 := by decide
    rcases this x with h | h | h <;> rw [h]
    · exact one_mem _
    · exact Subgroup.mem_zpowers g
    · exact pow_mem (Subgroup.mem_zpowers g) 2
  have h2 : Subgroup.closure {g ^ 2} = ⊤ := by
    rw [eq_top_iff, ← h1, Subgroup.closure_le, Set.singleton_subset_iff]
    have e : (g ^ 2) ^ 2 = g := by
      change (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ^ 2 = Multiplicative.ofAdd 1
      decide
    have := pow_mem (Subgroup.mem_closure_singleton_self (g ^ 2)) 2
    rwa [e] at this
  have h3 : genClosure _ (({g} : Set _) ∩ {g ^ 2}) ≠
      genClosure _ {g} ∩ genClosure _ {g ^ 2} := by
    rw [genClosure_apply, genClosure_apply, genClosure_apply, h0, h1, h2]
    intro h
    have : g ∈ ((⊥ : Subgroup (Multiplicative (ZMod 3))) : Set _) := by
      rw [h]; simp
    have hg : g = 1 := by simpa using this
    have : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := by decide
    exact this hg
  refine ⟨hI, h0, h1, h2, h3, fun h => h3 (h _ _ _ _), ?_⟩
  intro G _ hG A B
  refine le_antisymm (le_inf (Subgroup.closure_mono Set.inter_subset_left)
    (Subgroup.closure_mono Set.inter_subset_right)) fun x hx => ?_
  by_cases hx1 : x = 1
  · rw [hx1]; exact one_mem _
  have two : ∀ u v : G, u ≠ 1 → v ≠ 1 → u = v := by
    intro u v hu hv
    rcases hG with hG | hG
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
      exact Subsingleton.elim _ _
    · obtain ⟨y, z, hyz, huniv⟩ := Nat.card_eq_two_iff.mp hG
      have m : ∀ w : G, w = y ∨ w = z := fun w => by
        have : w ∈ ({y, z} : Set G) := by rw [huniv]; trivial
        simpa using this
      rcases m u with rfl | rfl <;> rcases m v with rfl | rfl <;>
        rcases m 1 with h | h <;> simp_all
  have mem : ∀ S : Set G, x ∈ Subgroup.closure S → x ∈ S := by
    intro S hS
    by_contra hxS
    have : Subgroup.closure S = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]
      intro u hu
      by_contra hu1
      have hu1' : u ≠ 1 := by simpa using hu1
      exact hxS (two u x hu1' hx1 ▸ hu)
    rw [this, Subgroup.mem_bot] at hS
    exact hx1 hS
  obtain ⟨hA, hB⟩ := Subgroup.mem_inf.mp hx
  exact Subgroup.subset_closure ⟨mem A hA, mem B hB⟩

/-! ## Closure of a union -/

/-- `grp.order.false-closure-of-union.witness` -/
theorem closure_of_union :
    let a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    let U := (Subgroup.closure {a} : Set _) ∪ Subgroup.closure {b}
    U = {1, a, b} ∧ U.ncard = 3 ∧
    Subgroup.closure ({a} ∪ {b}) = ⊤ ∧ Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
    genClosure _ ({a} ∪ {b}) ≠ genClosure _ {a} ∪ genClosure _ {b} ∧
    (¬ ∀ (X : Type) (c : ClosureOperator (Set X)) (A B : Set X), c (A ∪ B) = c A ∪ c B) ∧
    (∀ (X : Type*) (c : ClosureOperator (Set X)),
      (∀ A B : Set X, c (A ∪ B) = c A ∪ c B) ↔
        ∀ A B : Set X, c.IsClosed A → c.IsClosed B → c.IsClosed (A ∪ B)) ∧
    (∀ (G Y : Type*) [Group G] [MulAction G Y] (A B : Set Y),
      {y : Y | ∃ g : G, ∃ x ∈ A ∪ B, g • x = y} =
        {y | ∃ g : G, ∃ x ∈ A, g • x = y} ∪ {y | ∃ g : G, ∃ x ∈ B, g • x = y}) := by
  intro a b U
  have cyc : ∀ v : Multiplicative (ZMod 2 × ZMod 2),
      (Subgroup.closure {v} : Set _) = {1, v} := by
    intro v
    have hv : v * v = 1 := by
      revert v; decide
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_closure_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : v ^ (2 : ℤ) = 1 := by rw [zpow_two, hv]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
  have hab : a ≠ b := by
    change Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ≠ Multiplicative.ofAdd (0, 1)
    decide
  have ha : (1 : Multiplicative (ZMod 2 × ZMod 2)) ≠ a := by
    change 1 ≠ Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
    decide
  have hb : (1 : Multiplicative (ZMod 2 × ZMod 2)) ≠ b := by
    change 1 ≠ Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)
    decide
  have hU : U = {1, a, b} := by
    change (Subgroup.closure {a} : Set (Multiplicative (ZMod 2 × ZMod 2))) ∪
      (Subgroup.closure {b} : Set (Multiplicative (ZMod 2 × ZMod 2))) = _
    rw [cyc, cyc]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have htop : Subgroup.closure ({a} ∪ {b}) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y = 1 ∨
        y = Multiplicative.ofAdd (1, 0) ∨ y = Multiplicative.ofAdd (0, 1) ∨
        y = Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := by decide
    have ma : a ∈ Subgroup.closure ({a} ∪ {b}) := Subgroup.subset_closure (Or.inl rfl)
    have mb : b ∈ Subgroup.closure ({a} ∪ {b}) := Subgroup.subset_closure (Or.inr rfl)
    rcases this x with h | h | h | h <;> rw [h]
    · exact one_mem _
    · exact ma
    · exact mb
    · exact mul_mem ma mb
  have hne : genClosure _ ({a} ∪ {b}) ≠ genClosure _ {a} ∪ genClosure _ {b} := by
    rw [genClosure_apply, genClosure_apply, genClosure_apply, htop]
    change _ ≠ U
    rw [hU]
    intro h
    have hm : a * b ∈ ({1, a, b} : Set (Multiplicative (ZMod 2 × ZMod 2))) := by
      rw [← h]; trivial
    have n : ¬ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (0, 1) = 1
        ∨ Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (0, 1)
          = Multiplicative.ofAdd (1, 0)
        ∨ Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (0, 1)
          = Multiplicative.ofAdd (0, 1)) := by decide
    exact n hm
  refine ⟨hU, ?_, htop, ?_, hne, fun h => hne (h _ _ _ _), ?_, ?_⟩
  · rw [hU, Set.ncard_insert_of_notMem, Set.ncard_pair hab]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ha, hb⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro X c
    constructor
    · intro h A B hA hB
      rw [ClosureOperator.isClosed_iff] at hA hB ⊢
      change c (A ∪ B) = A ∪ B
      change c A = A at hA
      change c B = B at hB
      rw [h, hA, hB]
    · intro h A B
      apply le_antisymm
      · exact ClosureOperator.closure_min
          (Set.union_subset_union (c.le_closure A) (c.le_closure B))
          (h _ _ (c.isClosed_closure A) (c.isClosed_closure B))
      · exact Set.union_subset (c.monotone Set.subset_union_left)
          (c.monotone Set.subset_union_right)
  · intro G Y _ _ A B
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, x, hx | hx, h⟩
      · exact Or.inl ⟨g, x, hx, h⟩
      · exact Or.inr ⟨g, x, hx, h⟩
    · rintro (⟨g, x, hx, h⟩ | ⟨g, x, hx, h⟩)
      · exact ⟨g, x, Or.inl hx, h⟩
      · exact ⟨g, x, Or.inr hx, h⟩

/-! ## Commuting is not transitive -/

/-- `grp.order.false-commuting-is-transitive.witness` -/
theorem commuting_not_transitive :
    let s : Perm (Fin 3) := swap 0 1
    let t : Perm (Fin 3) := swap 0 2
    Commute s 1 ∧ Commute 1 t ∧ ¬ Commute s t ∧
    ((s * t) 0 = 2 ∧ (s * t) 2 = 1 ∧ (s * t) 1 = 0) ∧
    ((t * s) 0 = 1 ∧ (t * s) 1 = 2 ∧ (t * s) 2 = 0) ∧
    ¬ Equivalence (fun x y : Perm (Fin 3) => Commute x y) ∧
    (¬ ∀ (G : Type) [Group G], Equivalence (fun x y : G => Commute x y)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
    (∀ (G : Type*) [Group G],
      (∀ x y z : G, Commute x y → Commute y z → Commute x z) ↔ ∀ x y : G, x * y = y * x) := by
  intro s t
  have hst : ¬ Commute s t := by
    change ¬ (swap (0 : Fin 3) 1 * swap 0 2 = swap 0 2 * swap 0 1)
    decide
  have hne : ¬ Equivalence (fun x y : Perm (Fin 3) => Commute x y) := fun h =>
    hst (h.trans (Commute.one_right s) (Commute.one_left t))
  refine ⟨Commute.one_right s, Commute.one_left t, hst, ?_, ?_, hne,
    fun h => hne (h _), ?_, ?_⟩
  · have h : ∀ f : Perm (Fin 3), f = swap 0 1 * swap 0 2 → f 0 = 2 ∧ f 2 = 1 ∧ f 1 = 0 := by
      decide
    exact h _ rfl
  · have h : ∀ f : Perm (Fin 3), f = swap 0 2 * swap 0 1 → f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 0 := by
      decide
    exact h _ rfl
  · intro G _ _ h a b
    exact comm_of_card_le_five (by omega) a b
  · intro G _
    constructor
    · intro h x y
      exact h _ _ _ (Commute.one_right x) (Commute.one_left y)
    · intro h x y z _ _
      exact h x z

/-! ## Complemented subgroup lattices -/

/-- A finite group in which every proper non-trivial subgroup has prime order: two distinct
proper non-trivial subgroups are complements. -/
theorem isCompl_of_prime_order {G : Type*} [Group G] [Finite G]
    (hp : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → (Nat.card H).Prime)
    (H K : Subgroup G) (hH : H ≠ ⊥) (hH' : H ≠ ⊤) (hK : K ≠ ⊥) (hK' : K ≠ ⊤) (hne : H ≠ K) :
    IsCompl H K := by
  have le_of : ∀ A B : Subgroup G, A ≠ ⊥ → B ≠ ⊥ → B ≠ ⊤ → A ≤ B → A = B := by
    intro A B hA hB hB' hle
    have hb := hp B hB hB'
    have hd := Subgroup.card_dvd_of_le hle
    rcases hb.eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (Subgroup.card_eq_one.mp h) hA
    · exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq h.symm)
  constructor
  · rw [disjoint_iff]
    by_contra h
    have h1 := le_of _ H h hH hH' inf_le_left
    have h2 := le_of _ K h hK hK' inf_le_right
    exact hne (h1.symm.trans h2)
  · rw [codisjoint_iff]
    by_contra h
    have hsup : H ⊔ K ≠ ⊥ := fun e => hH (le_bot_iff.mp (e ▸ le_sup_left))
    have h1 := le_of H _ hH hsup h le_sup_left
    have h2 := le_of K _ hK hsup h le_sup_right
    exact hne (h1.trans h2.symm)

theorem complemented_of_prime_order {G : Type*} [Group G] [Finite G]
    (hp : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → (Nat.card H).Prime)
    (two : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → ∃ K : Subgroup G, K ≠ ⊥ ∧ K ≠ ⊤ ∧ H ≠ K) :
    ComplementedLattice (Subgroup G) := by
  refine ⟨fun H => ?_⟩
  by_cases hH : H = ⊥
  · exact ⟨⊤, hH ▸ isCompl_bot_top⟩
  by_cases hH' : H = ⊤
  · exact ⟨⊥, hH' ▸ isCompl_top_bot⟩
  obtain ⟨K, hK, hK', hne⟩ := two H hH hH'
  exact ⟨K, isCompl_of_prime_order hp H K hH hH' hK hK' hne⟩

/-- Proper non-trivial subgroups of a group whose order is a product of two primes have prime
order. -/
theorem prime_order_of_card {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hG : Nat.card G = p * q) (H : Subgroup G) (h1 : H ≠ ⊥) (h2 : H ≠ ⊤) :
    (Nat.card H).Prime := by
  obtain ⟨k, hk⟩ := H.card_subgroup_dvd_card
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact h2 (Subgroup.eq_top_of_card_eq H (by rw [hk, mul_one]))
  have hd : Nat.card H ∣ p * q := ⟨k, hG ▸ hk⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hd
  rcases hp.eq_one_or_self_of_dvd a ha with ha1 | ha1 <;>
    rcases hq.eq_one_or_self_of_dvd b hb with hb1 | hb1
  · rw [ha1, hb1, one_mul] at hab
    exact absurd (Subgroup.card_eq_one.mp hab.symm) h1
  · rw [ha1, hb1, one_mul] at hab
    rwa [← hab]
  · rw [ha1, hb1, mul_one] at hab
    rwa [← hab]
  · rw [ha1, hb1] at hab
    rw [← hab, hG] at hk
    have hpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    exact absurd (Nat.eq_of_mul_eq_mul_left hpos (by rw [← hk, mul_one])) hk1

/-- `grp.order.false-complemented-means-squarefree-cyclic.witness` -/
theorem complemented_not_squarefree_cyclic :
    let V := Multiplicative (ZMod 2 × ZMod 2)
    let S := Perm (Fin 3)
    -- the four-group
    Nat.card V = 4 ∧
    IsCompl (⊥ : Subgroup V) ⊤ ∧
    Nat.card {H : Subgroup V // Nat.card H = 2} = 3 ∧
    (∀ H K : Subgroup V, Nat.card H = 2 → Nat.card K = 2 → H ≠ K → IsCompl H K) ∧
    (∀ H : Subgroup V, Nat.card H = 2 → ∃ K L : Subgroup V, K ≠ L ∧ IsCompl H K ∧ IsCompl H L) ∧
    (∀ H : Subgroup V, Nat.card H = 2 → Set.ncard {K : Subgroup V | IsCompl H K} = 2) ∧
    ComplementedLattice (Subgroup V) ∧ ¬ IsCyclic V ∧
    -- the claim is false
    (¬ ∀ (G : Type) [Group G] [Finite G], ComplementedLattice (Subgroup G) →
      IsCyclic G ∧ Squarefree (Nat.card G)) ∧
    -- smallest
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 3 →
      IsCyclic G ∧ Squarefree (Nat.card G)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → IsCyclic G ∨ Nonempty (G ≃* V)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → IsCyclic G →
      ∃ H : Subgroup G, Nat.card H = 2 ∧
        (∀ K : Subgroup G, H ⊓ K = ⊥ → K = ⊥) ∧ H ⊔ (⊥ : Subgroup G) ≠ ⊤) ∧
    -- the symmetric group is another witness
    Nat.card {H : Subgroup S // H ≠ ⊥ ∧ H ≠ ⊤} = 4 ∧
    (∀ H K : Subgroup S, H ≠ ⊥ → H ≠ ⊤ → K ≠ ⊥ → K ≠ ⊤ → H ≠ K → IsCompl H K) ∧
    ComplementedLattice (Subgroup S) ∧ ¬ IsCyclic S ∧
    -- complements are unique in a distributive lattice
    (∀ (L : Type*) [DistribLattice L] [BoundedOrder L] (x y z : L),
      IsCompl x y → IsCompl x z → y = z) := by
  intro V S
  have : Finite V := inferInstanceAs (Finite (Multiplicative (ZMod 2 × ZMod 2)))
  have hV : Nat.card V = 4 := by
    change Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4
    rw [Nat.card_eq_fintype_card]; rfl
  have hVp : ∀ H : Subgroup V, H ≠ ⊥ → H ≠ ⊤ → (Nat.card H).Prime :=
    prime_order_of_card Nat.prime_two Nat.prime_two hV
  have proper2 : ∀ H : Subgroup V, Nat.card H = 2 → H ≠ ⊥ ∧ H ≠ ⊤ := by
    intro H h
    constructor
    · rintro rfl; rw [Subgroup.card_bot] at h; omega
    · rintro rfl; rw [Subgroup.card_top, hV] at h; omega
  have hC : ∀ H K : Subgroup V, Nat.card H = 2 → Nat.card K = 2 → H ≠ K → IsCompl H K := by
    intro H K h k hne
    exact isCompl_of_prime_order hVp H K (proper2 H h).1 (proper2 H h).2 (proper2 K k).1
      (proper2 K k).2 hne
  have inv : ∀ v : V, v * v = 1 := by
    change ∀ v : Multiplicative (ZMod 2 × ZMod 2), v * v = 1
    decide
  have card2 : ∀ v : V, v ≠ 1 → Nat.card (Subgroup.zpowers v) = 2 := by
    intro v hv
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [pow_two, inv]) hv
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw, all⟩ :
      ∃ u v w : V, u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ∀ x : V, x = 1 ∨ x = u ∨ x = v ∨ x = w := by
    change ∃ u v w : Multiplicative (ZMod 2 × ZMod 2), u ≠ 1 ∧ v ≠ 1 ∧ w ≠ 1 ∧ u ≠ v ∧
      u ≠ w ∧ v ≠ w ∧ ∀ x : Multiplicative (ZMod 2 × ZMod 2), x = 1 ∨ x = u ∨ x = v ∨ x = w
    exact ⟨Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1),
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have zne : ∀ a b : V, a ≠ 1 → b ≠ 1 → a ≠ b → Subgroup.zpowers a ≠ Subgroup.zpowers b := by
    intro a b _ hb hab h
    have : b ∈ Subgroup.zpowers a := h ▸ Subgroup.mem_zpowers b
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp this
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, inv]
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow] at hn; exact hb hn.symm
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hn; exact hab hn
  have three : ∀ H : Subgroup V, Nat.card H = 2 →
      H = Subgroup.zpowers u ∨ H = Subgroup.zpowers v ∨ H = Subgroup.zpowers w := by
    intro H h
    obtain ⟨x, hxH, hx⟩ : ∃ x ∈ H, x ≠ 1 := H.bot_or_exists_ne_one.resolve_left (proper2 H h).1
    have e : Subgroup.zpowers x = H :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) (by rw [h, card2 x hx])
    rcases all x with r | r | r | r
    · exact absurd r hx
    · exact Or.inl (r ▸ e.symm)
    · exact Or.inr (Or.inl (r ▸ e.symm))
    · exact Or.inr (Or.inr (r ▸ e.symm))
  have h3 : Nat.card {H : Subgroup V // Nat.card H = 2} = 3 := by
    change Set.ncard {H : Subgroup V | Nat.card H = 2} = 3
    have : {H : Subgroup V | Nat.card H = 2}
        = {Subgroup.zpowers u, Subgroup.zpowers v, Subgroup.zpowers w} := by
      ext H
      constructor
      · exact fun h => three H h
      · rintro (rfl | rfl | rfl)
        exacts [card2 _ hu, card2 _ hv, card2 _ hw]
    rw [this, Set.ncard_insert_of_notMem, Set.ncard_pair (zne v w hv hw hvw)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨zne u v hu hv huv, zne u w hu hw huw⟩
  have two : ∀ H : Subgroup V, Nat.card H = 2 →
      ∃ K L : Subgroup V, K ≠ L ∧ IsCompl H K ∧ IsCompl H L := by
    intro H h
    have zu := card2 u hu
    have zv := card2 v hv
    have zw := card2 w hw
    rcases three H h with r | r | r
    · exact ⟨_, _, zne v w hv hw hvw, hC _ _ h zv (r ▸ zne u v hu hv huv),
        hC _ _ h zw (r ▸ zne u w hu hw huw)⟩
    · exact ⟨_, _, zne u w hu hw huw, hC _ _ h zu (r ▸ zne v u hv hu huv.symm),
        hC _ _ h zw (r ▸ zne v w hv hw hvw)⟩
    · exact ⟨_, _, zne u v hu hv huv, hC _ _ h zu (r ▸ zne w u hw hu huw.symm),
        hC _ _ h zv (r ▸ zne w v hw hv hvw.symm)⟩
  have exactly : ∀ H : Subgroup V, Nat.card H = 2 →
      Set.ncard {K : Subgroup V | IsCompl H K} = 2 := by
    intro H h
    have e : {K : Subgroup V | IsCompl H K} = {K : Subgroup V | Nat.card K = 2} \ {H} := by
      ext K
      constructor
      · intro hK
        change IsCompl H K at hK
        have h1 : K ≠ ⊥ := by
          rintro rfl
          exact (proper2 H h).2 (by simpa using hK.sup_eq_top)
        have h2 : K ≠ ⊤ := by
          rintro rfl
          exact (proper2 H h).1 (by simpa using hK.inf_eq_bot)
        have h3 : K ≠ H := by
          rintro rfl
          exact (proper2 K h).1 (by simpa using hK.inf_eq_bot)
        refine ⟨?_, h3⟩
        change Nat.card K = 2
        have hpr := hVp K h1 h2
        have := K.card_subgroup_dvd_card
        rw [hV, show 4 = 2 ^ 2 from rfl] at this
        exact (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow this)
      · rintro ⟨hK, hne⟩
        exact hC H K h hK (Ne.symm hne)
    have c3 : Set.ncard {K : Subgroup V | Nat.card K = 2} = 3 := h3
    rw [e, Set.ncard_sdiff_singleton_of_mem h, c3]
  have hVc : ComplementedLattice (Subgroup V) := by
    refine complemented_of_prime_order hVp fun H h1 h2 => ?_
    have hc : Nat.card H = 2 := by
      have hpr := hVp H h1 h2
      have := H.card_subgroup_dvd_card
      rw [hV, show 4 = 2 ^ 2 from rfl] at this
      exact (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow this)
    obtain ⟨K, L, hKL, hK, _⟩ := two H hc
    by_cases hz : H = Subgroup.zpowers u
    · exact ⟨_, (proper2 _ (card2 v hv)).1, (proper2 _ (card2 v hv)).2, hz ▸ zne u v hu hv huv⟩
    · exact ⟨_, (proper2 _ (card2 u hu)).1, (proper2 _ (card2 u hu)).2, hz⟩
  have hVn : ¬ IsCyclic V := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have htop : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).2 hg
    have : orderOf g = 4 := by
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, hV]
    have d : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two, inv])
    rw [this] at d
    omega
  have hSc : Nat.card S = 2 * 3 := by
    change Nat.card (Perm (Fin 3)) = 2 * 3
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have : Finite S := inferInstanceAs (Finite (Perm (Fin 3)))
  have hSp : ∀ H : Subgroup S, H ≠ ⊥ → H ≠ ⊤ → (Nat.card H).Prime :=
    prime_order_of_card Nat.prime_two Nat.prime_three hSc
  have hSn : ¬ IsCyclic S := by
    intro h
    let := IsCyclic.commGroup (α := S)
    have : (swap 0 1 : Perm (Fin 3)) * swap 0 2 = swap 0 2 * swap 0 1 :=
      mul_comm (G := S) _ _
    exact absurd this (by decide)
  -- the four proper non-trivial subgroups of S₃
  obtain ⟨a, b, c, d, ha, hb, hc, hd, nab, nac, nad, nbc, nbd, ncd, allS⟩ :
      ∃ a b c d : S, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 ∧ ¬ Commute a b ∧ ¬ Commute a c ∧
        ¬ Commute a d ∧ ¬ Commute b c ∧ ¬ Commute b d ∧ ¬ Commute c d ∧
        ∀ x : S, x = 1 ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = d * d := by
    change ∃ a b c d : Perm (Fin 3), a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 ∧ ¬ (a * b = b * a) ∧
      ¬ (a * c = c * a) ∧ ¬ (a * d = d * a) ∧ ¬ (b * c = c * b) ∧ ¬ (b * d = d * b) ∧
      ¬ (c * d = d * c) ∧ ∀ x : Perm (Fin 3), x = 1 ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = d * d
    exact ⟨swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have znt : ∀ x : S, x ≠ 1 → ∀ y : S, ¬ Commute x y →
      Subgroup.zpowers x ≠ ⊥ ∧ Subgroup.zpowers x ≠ ⊤ := by
    intro x hx y hxy
    refine ⟨fun h => hx (Subgroup.zpowers_eq_bot.mp h), fun h => ?_⟩
    have : y ∈ Subgroup.zpowers x := by rw [h]; trivial
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp this
    exact hxy (hn ▸ (Commute.refl x).zpow_right n)
  have zc : ∀ x y : S, ¬ Commute x y → Subgroup.zpowers x ≠ Subgroup.zpowers y := by
    intro x y hxy h
    have : y ∈ Subgroup.zpowers x := h ▸ Subgroup.mem_zpowers y
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp this
    exact hxy (hn ▸ (Commute.refl x).zpow_right n)
  have za := znt a ha b nab
  have zb := znt b hb c nbc
  have zcc := znt c hc d ncd
  have zd := znt d hd a (fun h => nad h.symm)
  have four : Nat.card {H : Subgroup S // H ≠ ⊥ ∧ H ≠ ⊤} = 4 := by
    change Set.ncard {H : Subgroup S | H ≠ ⊥ ∧ H ≠ ⊤} = 4
    have : {H : Subgroup S | H ≠ ⊥ ∧ H ≠ ⊤}
        = {Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers c, Subgroup.zpowers d} := by
      ext H
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨x, hxH, hx⟩ : ∃ x ∈ H, x ≠ 1 := H.bot_or_exists_ne_one.resolve_left h1
        have key : ∀ y : S, y ≠ 1 → y ∈ H → Subgroup.zpowers y = H := by
          intro y hy hyH
          have hle : Subgroup.zpowers y ≤ H := Subgroup.zpowers_le.mpr hyH
          rcases (hSp H h1 h2).eq_one_or_self_of_dvd _ (Subgroup.card_dvd_of_le hle) with h | h
          · exact absurd (Subgroup.zpowers_eq_bot.mp (Subgroup.card_eq_one.mp h)) hy
          · exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq h.symm)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases allS x with r | r | r | r | r | r
        · exact absurd r hx
        · exact Or.inl (r ▸ (key x hx hxH).symm)
        · exact Or.inr (Or.inl (r ▸ (key x hx hxH).symm))
        · exact Or.inr (Or.inr (Or.inl (r ▸ (key x hx hxH).symm)))
        · exact Or.inr (Or.inr (Or.inr (r ▸ (key x hx hxH).symm)))
        · have hd3 : d ^ 3 = 1 := by
            have h6 : orderOf d ∣ Nat.card S := orderOf_dvd_natCard d
            have : ∀ e : Perm (Fin 3), ¬ e * e * e = 1 → e * e = 1 := by decide
            rw [pow_succ, pow_two]
            by_contra hne
            have hdd : d * d = 1 := this d hne
            exact hx (r.trans hdd)
          have : x * x = d := by
            rw [r]
            calc d * d * (d * d) = d ^ 3 * d := by simp [pow_succ, mul_assoc]
              _ = d := by rw [hd3, one_mul]
          have hdH : d ∈ H := this ▸ H.mul_mem hxH hxH
          exact Or.inr (Or.inr (Or.inr (key d hd hdH).symm))
      · rintro (rfl | rfl | rfl | rfl)
        exacts [za, zb, zcc, zd]
    rw [this, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair (zc c d ncd)]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zc b c nbc, zc b d nbd⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨zc a b nab, zc a c nac, zc a d nad⟩
  have hSC : ComplementedLattice (Subgroup S) := by
    refine complemented_of_prime_order hSp fun H _ _ => ?_
    by_cases h : H = Subgroup.zpowers a
    · exact ⟨_, zb.1, zb.2, h ▸ zc a b nab⟩
    · exact ⟨_, za.1, za.2, h⟩
  refine ⟨hV, isCompl_bot_top, h3, hC, two, exactly, hVc, hVn, ?_, ?_, ?_, ?_, four, ?_, hSC, hSn, ?_⟩
  · intro h
    exact hVn (h V hVc).1
  · intro G _ _ h
    have h0 : 0 < Nat.card G := Nat.card_pos
    have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
    rcases this with h1 | h1 | h1
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
      exact ⟨inferInstance, h1 ▸ squarefree_one⟩
    · have := Fact.mk Nat.prime_two
      exact ⟨isCyclic_of_prime_card h1, h1 ▸ Nat.prime_two.squarefree⟩
    · have := Fact.mk Nat.prime_three
      exact ⟨isCyclic_of_prime_card h1, h1 ▸ Nat.prime_three.squarefree⟩
  · intro G _ h4
    by_cases hc : IsCyclic G
    · exact Or.inl hc
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : IsKleinFour G :=
      { card_four := h4
        exponent_two := by
          have hpr : ∀ g : G, g ^ 2 = 1 := by
            intro g
            have d := orderOf_dvd_natCard g
            rw [h4, show 4 = 2 ^ 2 from rfl] at d
            obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
            have hk2 : k ≠ 2 := by
              rintro rfl
              exact hc (isCyclic_of_orderOf_eq_card g (by rw [e, h4]; rfl))
            apply orderOf_dvd_iff_pow_eq_one.mp
            rw [e]
            exact pow_dvd_pow 2 (by omega : k ≤ 1)
          have hd : Monoid.exponent G ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hpr
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h | h
          · have : Subsingleton G := Monoid.exp_eq_one_iff.mp h
            rw [Nat.card_of_subsingleton (1 : G)] at h4
            omega
          · exact h }
    have : IsKleinFour V :=
      { card_four := hV
        exponent_two := by
          have hd : Monoid.exponent V ∣ 2 :=
            Monoid.exponent_dvd_of_forall_pow_eq_one fun g => by rw [pow_two, inv]
          rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h | h
          · have : Subsingleton V := Monoid.exp_eq_one_iff.mp h
            exact absurd (Subsingleton.elim u 1) hu
          · exact h }
    exact Or.inr IsKleinFour.nonempty_mulEquiv
  · intro G _ h4 hc
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨g, hg⟩ := hc.exists_generator
    have htop : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).2 hg
    have o4 : orderOf g = 4 := by
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, h4]
    have o2 : orderOf (g ^ 2) = 2 := by
      rw [orderOf_pow, o4]; decide
    have hH : Nat.card (Subgroup.zpowers (g ^ 2)) = 2 := by rw [Nat.card_zpowers, o2]
    refine ⟨Subgroup.zpowers (g ^ 2), hH, fun K hK => ?_, ?_⟩
    · by_contra hne
      obtain ⟨x, hxK, hx⟩ : ∃ x ∈ K, x ≠ 1 := K.bot_or_exists_ne_one.resolve_left hne
      have hmem : g ^ 2 ∈ K := by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        have g4 : g ^ (4 : ℤ) = 1 := by
          have := pow_orderOf_eq_one g
          rw [o4] at this
          exact_mod_cast this
        rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
          · rw [show 2 * (2 * m) = 4 * m by ring, zpow_mul, g4, one_zpow] at hn
            exact absurd hn.symm hx
          · rw [show 2 * (2 * m + 1) = 4 * m + 2 by ring, zpow_add, zpow_mul, g4, one_zpow,
              one_mul] at hn
            have : x = g ^ 2 := by rw [← hn]; norm_cast
            exact this ▸ hxK
        · have e : x * x = g ^ 2 := by
            rw [← hn, ← zpow_add,
              show 2 * k + 1 + (2 * k + 1) = 4 * k + 2 by ring, zpow_add, zpow_mul, g4,
              one_zpow, one_mul]
            norm_cast
          exact e ▸ K.mul_mem hxK hxK
      have : g ^ 2 ∈ Subgroup.zpowers (g ^ 2) ⊓ K :=
        ⟨Subgroup.mem_zpowers _, hmem⟩
      rw [hK, Subgroup.mem_bot] at this
      rw [this, orderOf_one] at o2
      omega
    · intro h
      rw [sup_bot_eq] at h
      rw [h, Subgroup.card_top, h4] at hH
      omega
  · intro H K h1 h2 h3 h4 h5
    exact isCompl_of_prime_order hSp H K h1 h2 h3 h4 h5
  · intro L _ _ x y z h1 h2
    exact h1.right_unique h2

/-! ## The composite of two closure operators -/

/-- The union of the conjugates of a set, as a closure operator. -/
def conjClosure (G : Type*) [Group G] : ClosureOperator (Set G) :=
  ClosureOperator.mk' (fun s => Group.conjugatesOfSet s)
    (fun _ _ h => Group.conjugatesOfSet_mono h) (fun _ => Group.subset_conjugatesOfSet)
    (fun s => by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨z, hz, hzy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      exact Group.mem_conjugatesOfSet_iff.mpr ⟨z, hz, hzy.trans hyx⟩)

theorem conjClosure_eq (G : Type*) [Group G] (A : Set G) :
    conjClosure G A = ⋃ g : G, (fun a => g * a * g⁻¹) '' A := by
  ext x
  change x ∈ Group.conjugatesOfSet A ↔ _
  rw [Group.mem_conjugatesOfSet_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    exact ⟨g, a, ha, hg⟩
  · rintro ⟨g, a, ha, hg⟩
    exact ⟨a, ha, isConj_iff.mpr ⟨g, hg⟩⟩

/-- `grp.order.false-composite-of-closures.witness` -/
theorem composite_of_closures :
    let S := Perm (Fin 3)
    let c1 := genClosure S
    let c2 := conjClosure S
    let s : S := (swap 0 1 : Perm (Fin 3))
    -- the two operators
    (∀ A : Set S, c2 A = ⋃ g : S, (fun a => g * a * g⁻¹) '' A) ∧
    -- the composite `c1 ∘ c2` is the normal closure, a closure operator
    (∀ A : Set S, c1 (c2 A) = (Subgroup.normalClosure A : Set S)) ∧
    (∃ c : ClosureOperator (Set S), ∀ A, c A = c1 (c2 A)) ∧
    -- the composite `c2 ∘ c1`
    c2 (c1 {s}) = ({1, (swap 0 1 : Perm (Fin 3)), (swap 0 2 : Perm (Fin 3)),
      (swap 1 2 : Perm (Fin 3))} : Set S) ∧
    (c2 (c1 {s})).ncard = 4 ∧
    c2 (c1 (c2 (c1 {s}))) = Set.univ ∧
    c2 (c1 (c2 (c1 {s}))) ≠ c2 (c1 {s}) ∧
    (¬ ∀ (X : Type) (d1 d2 : ClosureOperator (Set X)),
      ∃ c : ClosureOperator (Set X), ∀ A, c A = d2 (d1 A)) ∧
    -- when the composite is idempotent
    (∀ (X : Type*) (d1 d2 : ClosureOperator (Set X)),
      (∀ A, d2 (d1 (d2 (d1 A))) = d2 (d1 A)) ↔ ∀ A, d1 (d2 (d1 A)) = d2 (d1 A)) ∧
    (∀ A : Set S, c2 (c1 (c2 A)) = c1 (c2 A)) ∧
    ¬ (∃ H : Subgroup S, (H : Set S) = c2 (c1 {s})) ∧
    -- `c1` leaves `c2`-closed sets `c2`-closed
    (∀ A : Set S, c2 A = A → c2 (c1 A) = c1 A) := by
  intro S c1 c2 s
  have nc : ∀ A : Set S, c1 (c2 A) = (Subgroup.normalClosure A : Set S) := fun A => rfl
  have nfix : ∀ A : Set S, c2 (c1 (c2 A)) = c1 (c2 A) := by
    intro A
    rw [nc]
    refine le_antisymm ?_ (c2.le_closure _)
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, hg⟩ := isConj_iff.mp hyx
    have hn : (Subgroup.normalClosure A).Normal := Subgroup.normalClosure_normal
    exact hg ▸ hn.conj_mem y hy g
  have cyc : c1 {s} = ({1, (swap 0 1 : Perm (Fin 3))} : Set (Perm (Fin 3))) := by
    change (Subgroup.closure {(swap 0 1 : Perm (Fin 3))} : Set (Perm (Fin 3))) = _
    ext x
    rw [SetLike.mem_coe, Subgroup.mem_closure_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : (swap 0 1 : Perm (Fin 3)) ^ (2 : ℤ) = 1 := by
        rw [zpow_two, swap_mul_self]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]; rfl
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
  have four : c2 (c1 {s}) = ({1, (swap 0 1 : Perm (Fin 3)), (swap 0 2 : Perm (Fin 3)),
      (swap 1 2 : Perm (Fin 3))} : Set (Perm (Fin 3))) := by
    rw [conjClosure_eq, cyc]
    ext x
    simp only [Set.mem_iUnion, Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    change (∃ g : Perm (Fin 3), x = g * 1 * g⁻¹ ∨ x = g * swap 0 1 * g⁻¹) ↔
      x = 1 ∨ x = swap 0 1 ∨ x = swap 0 2 ∨ x = swap 1 2
    revert x
    decide
  have card4 : (c2 (c1 {s})).ncard = 4 := by
    rw [four]
    change Set.ncard ({1, swap 0 1, swap 0 2, swap 1 2} : Set (Perm (Fin 3))) = 4
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, by decide, by decide⟩
  have gen : c1 (c2 (c1 {s})) = Set.univ := by
    change (Subgroup.closure (c2 (c1 {s})) : Set (Perm (Fin 3))) = Set.univ
    have : Subgroup.closure (c2 (c1 {s}) : Set (Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
      intro f hf
      apply Subgroup.subset_closure
      rw [four]
      have : ∀ x y : Fin 3, x ≠ y → swap x y = (1 : Perm (Fin 3)) ∨ swap x y = swap 0 1 ∨
          swap x y = swap 0 2 ∨ swap x y = swap 1 2 := by decide
      obtain ⟨x, y, hxy, rfl⟩ := hf
      exact this x y hxy
    rw [this]
    rfl
  have all : c2 (c1 (c2 (c1 {s}))) = Set.univ := by
    rw [gen]
    exact le_antisymm (Set.subset_univ _) (c2.le_closure _)
  have ne : c2 (c1 (c2 (c1 {s}))) ≠ c2 (c1 {s}) := by
    intro h
    rw [all] at h
    have h1 : (Set.univ : Set (Perm (Fin 3))).ncard = 4 := by
      change (Set.univ : Set S).ncard = 4
      rw [h]; exact card4
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h1
    exact absurd h1 (by decide)
  refine ⟨conjClosure_eq S, nc, ?_, four, card4, all, ne, ?_, ?_, nfix, ?_, ?_⟩
  · refine ⟨ClosureOperator.mk' (fun A => c1 (c2 A))
      (fun _ _ h => c1.monotone (c2.monotone h))
      (fun A => le_trans (c2.le_closure A) (c1.le_closure _))
      (fun A => ?_), fun _ => rfl⟩
    change c1 (c2 (c1 (c2 A))) ≤ c1 (c2 A)
    rw [nfix]
    exact le_of_eq (c1.idempotent _)
  · intro h
    obtain ⟨c, hc⟩ := h S c1 c2
    apply ne
    rw [← hc, ← hc]
    exact c.idempotent _
  · intro X d1 d2
    constructor
    · intro h A
      apply le_antisymm
      · calc d1 (d2 (d1 A)) ≤ d2 (d1 (d2 (d1 A))) := d2.le_closure _
          _ = d2 (d1 A) := h A
      · exact d1.le_closure _
    · intro h A
      rw [h, d2.idempotent]
  · rintro ⟨H, hH⟩
    have d := H.card_subgroup_dvd_card
    have h4 : Nat.card H = 4 := by
      rw [← card4, ← hH]; rfl
    have h6 : Nat.card S = 6 := by
      change Nat.card (Perm (Fin 3)) = 6
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    rw [h4, h6] at d
    exact absurd d (by decide)
  · intro A hA
    have := nfix A
    rwa [hA] at this

/-! ## A conjugate properly inside a subgroup -/

/-- The rationals whose denominator is a power of `2`. -/
def IsDyadic (q : ℚ) : Prop := ∃ (m : ℤ) (n : ℕ), q = m / 2 ^ n

theorem isDyadic_int (m : ℤ) : IsDyadic m := ⟨m, 0, by simp⟩

theorem isDyadic_add {a b : ℚ} : IsDyadic a → IsDyadic b → IsDyadic (a + b) := by
  rintro ⟨m, n, rfl⟩ ⟨k, l, rfl⟩
  refine ⟨m * 2 ^ l + k * 2 ^ n, n + l, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem isDyadic_neg {a : ℚ} : IsDyadic a → IsDyadic (-a) := by
  rintro ⟨m, n, rfl⟩
  exact ⟨-m, n, by push_cast; ring⟩

theorem isDyadic_zpow_mul {a : ℚ} (k : ℤ) : IsDyadic a → IsDyadic ((2 : ℚ) ^ k * a) := by
  rintro ⟨m, n, rfl⟩
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨2 ^ j * m, n, ?_⟩
    rw [zpow_natCast]; push_cast; ring
  · refine ⟨m, n + j, ?_⟩
    rw [zpow_neg, zpow_natCast, pow_add]
    field_simp

/-- The maps `x ↦ 2^k x + b` with `b` dyadic. -/
def affineGroup : Subgroup (Perm ℚ) where
  carrier := {f | ∃ (k : ℤ) (b : ℚ), IsDyadic b ∧ ∀ x, f x = 2 ^ k * x + b}
  one_mem' := ⟨0, 0, by simpa using isDyadic_int 0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨k, b, hb, hf⟩ ⟨l, c, hc, hg⟩
    refine ⟨k + l, 2 ^ k * c + b, isDyadic_add (isDyadic_zpow_mul k hc) hb, fun x => ?_⟩
    rw [Perm.mul_apply, hf, hg, zpow_add₀ (two_ne_zero)]
    ring
  inv_mem' := by
    rintro f ⟨k, b, hb, hf⟩
    refine ⟨-k, -((2 : ℚ) ^ (-k) * b), isDyadic_neg (isDyadic_zpow_mul _ hb), fun x => ?_⟩
    apply f.injective
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x, hf, zpow_neg]
    have h2 : (2 : ℚ) ^ k ≠ 0 := zpow_ne_zero _ two_ne_zero
    field_simp
    ring

/-- The translation `x ↦ x + c`. -/
def transl (c : ℚ) (hc : IsDyadic c) : affineGroup :=
  ⟨Equiv.addRight c, 0, c, hc, fun x => by simp⟩

/-- The doubling map `x ↦ 2x`. -/
def dbl : affineGroup :=
  ⟨Equiv.mulLeft₀ (2 : ℚ) two_ne_zero, 1, 0, by simpa using isDyadic_int 0,
    fun x => by simp⟩

@[simp] theorem transl_apply (c : ℚ) (hc) (x : ℚ) : (transl c hc : Perm ℚ) x = x + c := rfl
@[simp] theorem dbl_apply (x : ℚ) : (dbl : Perm ℚ) x = 2 * x := rfl

/-- The integer translations. -/
def intTransl : Subgroup affineGroup where
  carrier := {f | ∃ m : ℤ, ∀ x, (f : Perm ℚ) x = x + m}
  one_mem' := ⟨0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, fun x => ?_⟩
    rw [Subgroup.coe_mul, Perm.mul_apply, hm, hn]
    push_cast; ring
  inv_mem' := by
    rintro f ⟨m, hm⟩
    refine ⟨-m, fun x => ?_⟩
    apply (f : Perm ℚ).injective
    rw [Subgroup.coe_inv,
      show (f : Perm ℚ) ((f : Perm ℚ)⁻¹ x) = x from (f : Perm ℚ).apply_symm_apply x, hm]
    push_cast; ring

theorem dbl_conj (c : ℚ) (hc : IsDyadic c) (h2 : IsDyadic (2 * c)) :
    dbl * transl c hc * dbl⁻¹ = transl (2 * c) h2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  simp only [Subgroup.coe_mul, Perm.mul_apply, transl_apply, dbl_apply]
  ring

/-- `grp.order.false-conjugate-inside-is-equal.witness` -/
theorem conjugate_inside_not_equal :
    -- the elements of the group
    (∀ f : Perm ℚ, f ∈ affineGroup ↔
      ∃ (k : ℤ) (b : ℚ), IsDyadic b ∧ ∀ x, f x = 2 ^ k * x + b) ∧
    -- the conjugate of `H` consists of the even translations
    (∀ f : affineGroup, f ∈ intTransl.map (MulAut.conj dbl).toMonoidHom ↔
      ∃ m : ℤ, ∀ x, (f : Perm ℚ) x = x + 2 * m) ∧
    intTransl.map (MulAut.conj dbl).toMonoidHom ≤ intTransl ∧
    intTransl.map (MulAut.conj dbl).toMonoidHom ≠ intTransl ∧
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G) (g : G),
      H.map (MulAut.conj g).toMonoidHom ≤ H → H.map (MulAut.conj g).toMonoidHom = H) ∧
    Nonempty (Multiplicative ℤ ≃* intTransl) ∧ Infinite intTransl ∧
    (∀ (c d : ℚ) (hc : IsDyadic c) (hd : IsDyadic d), 0 ≤ c → c < 1 → 0 ≤ d → d < 1 →
      (QuotientGroup.mk (transl c hc) : affineGroup ⧸ intTransl) =
        QuotientGroup.mk (transl d hd) → c = d) ∧
    intTransl.index = 0 ∧ Infinite (affineGroup ⧸ intTransl) ∧
    (∀ k : ℕ, ∀ x : ℚ, ((dbl ^ k : affineGroup) : Perm ℚ) x = 2 ^ k * x) ∧
    orderOf dbl = 0 ∧
    Function.Injective (fun m : ℤ => 2 * m) ∧ Set.range (fun m : ℤ => 2 * m) ≠ Set.univ := by
  have half : IsDyadic (1 / 2) := ⟨1, 1, by norm_num⟩
  have one : IsDyadic 1 := by simpa using isDyadic_int 1
  have mapEq : ∀ f : affineGroup, f ∈ intTransl.map (MulAut.conj dbl).toMonoidHom ↔
      ∃ m : ℤ, ∀ x, (f : Perm ℚ) x = x + 2 * m := by
    intro f
    constructor
    · rintro ⟨t, ⟨m, hm⟩, rfl⟩
      refine ⟨m, fun x => ?_⟩
      have e : t = transl m (isDyadic_int m) :=
        Subtype.ext (Equiv.ext fun y => by rw [transl_apply, hm])
      have h2 : IsDyadic (2 * (m : ℚ)) := by exact_mod_cast isDyadic_int (2 * m)
      change ((dbl * t * dbl⁻¹ : affineGroup) : Perm ℚ) x = _
      rw [e, dbl_conj _ _ h2, transl_apply]
    · rintro ⟨m, hm⟩
      refine ⟨transl m (isDyadic_int m), ⟨m, fun x => rfl⟩, ?_⟩
      have h2 : IsDyadic (2 * (m : ℚ)) := by exact_mod_cast isDyadic_int (2 * m)
      change dbl * transl m _ * dbl⁻¹ = f
      rw [dbl_conj _ _ h2]
      exact Subtype.ext (Equiv.ext fun x => by rw [transl_apply, hm])
  have le : intTransl.map (MulAut.conj dbl).toMonoidHom ≤ intTransl := by
    intro f hf
    obtain ⟨m, hm⟩ := (mapEq f).1 hf
    exact ⟨2 * m, fun x => by rw [hm]; push_cast; ring⟩
  have ne : intTransl.map (MulAut.conj dbl).toMonoidHom ≠ intTransl := by
    intro h
    have : transl 1 one ∈ intTransl := ⟨1, fun x => by simp⟩
    rw [← h, mapEq] at this
    obtain ⟨m, hm⟩ := this
    have h0 := hm 0
    rw [transl_apply] at h0
    have : (2 * m : ℤ) = 1 := by
      have : (2 * (m : ℚ)) = 1 := by linarith
      exact_mod_cast this
    omega
  have inf : Infinite intTransl := by
    refine Infinite.of_injective
      (fun m : ℤ => (⟨transl m (isDyadic_int m), m, fun x => rfl⟩ : intTransl)) ?_
    intro m n h
    have := congrArg (fun t : intTransl => ((t : affineGroup) : Perm ℚ) 0) h
    simpa using this
  have iso : Nonempty (Multiplicative ℤ ≃* intTransl) := by
    let φ : Multiplicative ℤ →* intTransl :=
      MonoidHom.mk' (fun m => ⟨transl m.toAdd (isDyadic_int _), m.toAdd, fun x => rfl⟩)
        (fun m n => by
          apply Subtype.ext
          apply Subtype.ext
          apply Equiv.ext
          intro x
          simp only [Subgroup.coe_mul, Perm.mul_apply, transl_apply, toAdd_mul]
          push_cast; ring)
    refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · intro m n h
      have := congrArg (fun t : intTransl => ((t : affineGroup) : Perm ℚ) 0) h
      have e : ((m.toAdd : ℤ) : ℚ) = (n.toAdd : ℤ) := by simpa [φ] using this
      exact Multiplicative.toAdd.injective (by exact_mod_cast e)
    · rintro ⟨f, m, hm⟩
      refine ⟨Multiplicative.ofAdd m, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
      rw [hm]; rfl
  have cos : ∀ (c d : ℚ) (hc : IsDyadic c) (hd : IsDyadic d), 0 ≤ c → c < 1 → 0 ≤ d → d < 1 →
      (QuotientGroup.mk (transl c hc) : affineGroup ⧸ intTransl) =
        QuotientGroup.mk (transl d hd) → c = d := by
    intro c d hc hd c0 c1 d0 d1 h
    rw [QuotientGroup.eq] at h
    obtain ⟨m, hm⟩ := h
    have h0 := hm 0
    have e : transl c hc * ((transl c hc)⁻¹ * transl d hd) = transl d hd :=
      mul_inv_cancel_left _ _
    have := congrArg (fun t : affineGroup => (t : Perm ℚ) 0) e
    simp only [Subgroup.coe_mul _ (transl c hc), Perm.mul_apply, h0, transl_apply,
      zero_add] at this
    have hm1 : (m : ℚ) < 1 := by linarith
    have hm2 : (-1 : ℚ) < m := by linarith
    have : m = 0 := by
      have a : m < 1 := by exact_mod_cast hm1
      have b : -1 < m := by exact_mod_cast hm2
      omega
    subst this
    push_cast at *
    linarith
  have infQ : Infinite (affineGroup ⧸ intTransl) := by
    have d : ∀ n : ℕ, IsDyadic (1 / 2 ^ (n + 1)) := fun n => ⟨1, n + 1, by norm_num⟩
    refine Infinite.of_injective
      (fun n : ℕ => (QuotientGroup.mk (transl _ (d n)) : affineGroup ⧸ intTransl)) ?_
    intro n k h
    have lt : ∀ n : ℕ, (1 : ℚ) / 2 ^ (n + 1) < 1 := by
      intro n
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ one_lt_two (Nat.succ_ne_zero n)
    have := cos _ _ (d n) (d k) (by positivity) (lt n) (by positivity) (lt k) h
    rw [one_div, one_div, inv_inj] at this
    have := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) this
    omega
  have pw : ∀ k : ℕ, ∀ x : ℚ, ((dbl ^ k : affineGroup) : Perm ℚ) x = 2 ^ k * x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, Subgroup.coe_mul, Perm.mul_apply, ih, dbl_apply, pow_succ]
      ring
  refine ⟨fun f => Iff.rfl, mapEq, le, ne, fun h => ne (h _ _ _ le), iso, inf, cos,
    Subgroup.index_eq_zero_iff_infinite.mpr infQ, infQ, pw, ?_, ?_, ?_⟩
  · rw [orderOf_eq_zero_iff']
    intro n hn h
    have := pw n 1
    rw [h] at this
    simp only [OneMemClass.coe_one, Perm.one_apply, mul_one] at this
    exact absurd this (ne_of_lt (one_lt_pow₀ one_lt_two (by omega)))
  · intro a b h
    simpa using h
  · intro h
    have : (1 : ℤ) ∈ Set.range (fun m : ℤ => 2 * m) := by rw [h]; trivial
    obtain ⟨m, hm⟩ := this
    simp only at hm
    omega

/-! ## Multiplying cosets of a subgroup that is not normal -/

/-- `grp.order.false-coset-product-any-subgroup.witness` -/
theorem coset_product :
    let S := Perm (Fin 3)
    let H : Subgroup S := Subgroup.zpowers (swap 0 1 : Perm (Fin 3))
    let a : S := (swap 0 2 : Perm (Fin 3))
    let r : S := (swap 0 1 * swap 1 2 : Perm (Fin 3))
    let mk : S → S ⧸ H := QuotientGroup.mk
    (H : Set S) = {1, (swap 0 1 : Perm (Fin 3))} ∧
    mk a = mk r ∧ mk (a * a) = mk 1 ∧ mk (r * a) = mk (swap 1 2 : Perm (Fin 3)) ∧
    mk (swap 1 2 : Perm (Fin 3)) ≠ mk 1 ∧
    (¬ ∃ op : S ⧸ H → S ⧸ H → S ⧸ H, ∀ x y : S, op (mk x) (mk y) = mk (x * y)) ∧
    (¬ ∀ (G : Type) [Group G] (K : Subgroup G), ∃ op : G ⧸ K → G ⧸ K → G ⧸ K,
      ∀ x y : G, op (QuotientGroup.mk x) (QuotientGroup.mk y) = QuotientGroup.mk (x * y)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 →
      (∀ x y : G, x * y = y * x) ∧ ∀ K : Subgroup G, K.Normal ∧
        ∃ op : G ⧸ K → G ⧸ K → G ⧸ K,
          ∀ x y : G, op (QuotientGroup.mk x) (QuotientGroup.mk y) = QuotientGroup.mk (x * y)) ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G),
      (∀ x y z : G, (QuotientGroup.mk x : G ⧸ K) = QuotientGroup.mk y →
        (QuotientGroup.mk (z * x) : G ⧸ K) = QuotientGroup.mk (z * y)) ∧
      ((∀ x y z : G, (QuotientGroup.mk x : G ⧸ K) = QuotientGroup.mk y →
        (QuotientGroup.mk (x * z) : G ⧸ K) = QuotientGroup.mk (y * z)) ↔ K.Normal)) := by
  intro S H a r mk
  have hH : (H : Set S) = {1, (swap 0 1 : Perm (Fin 3))} := by
    ext x
    change x ∈ Subgroup.zpowers (swap 0 1 : Perm (Fin 3)) ↔
      (x : Perm (Fin 3)) = 1 ∨ (x : Perm (Fin 3)) = swap 0 1
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨n, rfl⟩
      have h2 : (swap 0 1 : Perm (Fin 3)) ^ (2 : ℤ) = 1 := by
        rw [zpow_two, swap_mul_self]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (h | h)
      · exact ⟨0, by rw [h, zpow_zero]⟩
      · exact ⟨1, by rw [h, zpow_one]⟩
  have eq : ∀ x y : S, mk x = mk y ↔ x⁻¹ * y = 1 ∨ x⁻¹ * y = (swap 0 1 : Perm (Fin 3)) := by
    intro x y
    change (QuotientGroup.mk x : S ⧸ H) = QuotientGroup.mk y ↔ _
    rw [QuotientGroup.eq, ← SetLike.mem_coe, hH]
    rfl
  have h1 : mk a = mk r := by
    rw [eq]
    change (swap 0 2 : Perm (Fin 3))⁻¹ * (swap 0 1 * swap 1 2) = 1 ∨
      (swap 0 2 : Perm (Fin 3))⁻¹ * (swap 0 1 * swap 1 2) = swap 0 1
    decide
  have h2 : mk (a * a) = mk 1 := by
    have : a * a = 1 := by
      change (swap 0 2 : Perm (Fin 3)) * swap 0 2 = 1
      decide
    rw [this]
  have h3 : mk (r * a) = mk (swap 1 2 : Perm (Fin 3)) := by
    have : r * a = (swap 1 2 : Perm (Fin 3)) := by
      change (swap 0 1 * swap 1 2 : Perm (Fin 3)) * swap 0 2 = swap 1 2
      decide
    rw [this]
  have h4 : mk (swap 1 2 : Perm (Fin 3)) ≠ mk 1 := by
    rw [Ne, eq]
    change ¬ ((swap 1 2 : Perm (Fin 3))⁻¹ * 1 = 1 ∨
      (swap 1 2 : Perm (Fin 3))⁻¹ * 1 = swap 0 1)
    decide
  have h5 : ¬ ∃ op : S ⧸ H → S ⧸ H → S ⧸ H, ∀ x y : S, op (mk x) (mk y) = mk (x * y) := by
    rintro ⟨op, hop⟩
    apply h4
    rw [← h3, ← hop r a, ← h1, hop a a, h2]
  refine ⟨hH, h1, h2, h3, h4, h5, fun h => h5 (h S H), ?_, ?_⟩
  · intro G _ _ hG
    have comm := comm_of_card_le_five hG
    refine ⟨comm, fun K => ?_⟩
    have hK : K.Normal := ⟨fun n hn g => by
      rw [comm g n, mul_inv_cancel_right]; exact hn⟩
    exact ⟨hK, (fun p q => p * q), fun x y => rfl⟩
  · intro G _ K
    constructor
    · intro x y z h
      rw [QuotientGroup.eq] at h ⊢
      simpa [mul_assoc] using h
    · constructor
      · intro h
        refine ⟨fun n hn g => ?_⟩
        have e : (QuotientGroup.mk (1 : G) : G ⧸ K) = QuotientGroup.mk n := by
          rw [QuotientGroup.eq]; simpa using hn
        have := h _ _ g⁻¹ e
        rw [QuotientGroup.eq] at this
        simpa [mul_assoc] using this
      · intro hK x y z h
        rw [QuotientGroup.eq] at h ⊢
        have := hK.conj_mem _ h z⁻¹
        simpa [mul_assoc] using this

end Arche.Lessons.Sol.L2.B3
