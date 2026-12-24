import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.PNat.Factors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Certificates for the fixed drills of `cat.products.binary`.

`IsProduct` is the definition of the page, in any category. For sets it is `IsMapProduct`, written
with maps. The sets `S` that test it lie in a universe `w` that is free, so the theorems hold for the
sets `S` of every universe. In Mathlib `f ≫ g` is `f` followed by `g`, which the page writes `g ∘ f`.
-/

set_option autoImplicit false

open CategoryTheory

universe u v w x y z

namespace Arche.Drills.Items.ProductDefinition

/-- `P` with the arrows `p` and `q` is a product of `X` and `Y` in the category `C`. -/
def IsProduct {C : Type u} [Category.{v} C] {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y), ∃! u : S ⟶ P, u ≫ p = a ∧ u ≫ q = b

/-- For all sets `S` and all `a`, `b` there is at least one map with these parts. -/
def AtLeastOne {X : Type x} {Y : Type y} {P : Type z} (p : P → X) (q : P → Y) : Prop :=
  ∀ (S : Type w) (a : S → X) (b : S → Y), ∃ u : S → P, p ∘ u = a ∧ q ∘ u = b

/-- For all sets `S` and all `a`, `b` there is at most one map with these parts. -/
def AtMostOne {X : Type x} {Y : Type y} {P : Type z} (p : P → X) (q : P → Y) : Prop :=
  ∀ (S : Type w) (a : S → X) (b : S → Y) (u u' : S → P),
    (p ∘ u = a ∧ q ∘ u = b) → (p ∘ u' = a ∧ q ∘ u' = b) → u = u'

/-- `P` with the maps `p` and `q` is a product of the sets `X` and `Y`. -/
def IsMapProduct {X : Type x} {Y : Type y} {P : Type z} (p : P → X) (q : P → Y) : Prop :=
  ∀ (S : Type w) (a : S → X) (b : S → Y), ∃! u : S → P, p ∘ u = a ∧ q ∘ u = b

theorem isMapProduct_iff_halves {X : Type x} {Y : Type y} {P : Type z} (p : P → X) (q : P → Y) :
    IsMapProduct.{w} p q ↔ AtLeastOne.{w} p q ∧ AtMostOne.{w} p q :=
  ⟨fun h => ⟨fun S a b => (h S a b).exists, fun S a b _ _ => (h S a b).unique⟩,
    fun h S a b => existsUnique_of_exists_of_unique (h.1 S a b) (h.2 S a b)⟩

/-- The maps make `P` a product exactly when `e ↦ (p e, q e)` is one to one and onto the pairs. -/
theorem isMapProduct_iff_bijective {X : Type x} {Y : Type y} {P : Type z} (p : P → X) (q : P → Y) :
    IsMapProduct.{w} p q ↔ Function.Bijective fun e => (p e, q e) := by
  constructor
  · intro h
    refine ⟨fun s t hst => ?_, fun ⟨x, y⟩ => ?_⟩
    · exact congrFun ((h PUnit (fun _ => p t) (fun _ => q t)).unique (y₁ := fun _ => s)
        (y₂ := fun _ => t) ⟨funext fun _ => congrArg Prod.fst hst,
          funext fun _ => congrArg Prod.snd hst⟩ ⟨rfl, rfl⟩) PUnit.unit
    · obtain ⟨u, ⟨h1, h2⟩, -⟩ := h PUnit (fun _ => x) (fun _ => y)
      exact ⟨u PUnit.unit, Prod.ext (congrFun h1 _) (congrFun h2 _)⟩
  · intro h S a b
    choose t ht using h.2
    refine ⟨fun s => t (a s, b s), ⟨funext fun s => congrArg Prod.fst (ht (a s, b s)),
      funext fun s => congrArg Prod.snd (ht (a s, b s))⟩, ?_⟩
    rintro u ⟨rfl, rfl⟩
    exact funext fun s => h.1 (ht _).symm

/-- In an order, where an arrow from `a` to `b` says `a ≤ b`, any two arrows `P → X` and `P → Y` make
`P` a product exactly when whatever has arrows to `X` and `Y` has one to `P`. -/
theorem isProduct_iff_le {A : Type u} [Preorder A] {X Y P : A} (p : P ⟶ X) (q : P ⟶ Y) :
    IsProduct p q ↔ ∀ S : A, S ≤ X → S ≤ Y → S ≤ P := by
  constructor
  · intro h S h1 h2
    exact leOfHom (h S (homOfLE h1) (homOfLE h2)).choose
  · intro h S a b
    exact ⟨homOfLE (h S (leOfHom a) (leOfHom b)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩

/-! ### Read the sentence -/

/-- The subsets of `{1, 2, 3, 4, 5}`. -/
abbrev Subsets : Type := {A : Finset ℕ // A ⊆ {1, 2, 3, 4, 5}}

/-- The subsets of `{1, 2, 3, 4, 5}` as objects, with an arrow from `A` to `B` when `A` contains `B`. -/
structure Containing where
  /-- the subset -/
  set : Subsets

instance : Preorder Containing where
  le A B := B.set.1 ⊆ A.set.1
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h k := Finset.Subset.trans k h

/-- Drill `cat.products.binary/larger-sets`. There is at most one arrow from `A` to `B`, and there is
one exactly when `A` contains `B`. A subset is a product of `{1, 2}` and `{2, 3}` exactly when it is
`{1, 2, 3}`, so options 0, 2 and 3 are wrong. From `{2}` there is no arrow to `{1, 2}`; the whole set
has arrows to both, `{1, 2, 3}` has too, and has none to the whole set. The sets with arrows to both
are those that contain `{1, 2, 3}`, and the product of any two sets is their union. -/
theorem larger_sets :
    (∀ A B : Containing, Subsingleton (A ⟶ B) ∧ (Nonempty (A ⟶ B) ↔ B.set.1 ⊆ A.set.1)) ∧
    (let X : Containing := ⟨{1, 2}, by decide⟩
     let Y : Containing := ⟨{2, 3}, by decide⟩
     let two : Containing := ⟨{2}, by decide⟩
     let three : Containing := ⟨{1, 2, 3}, by decide⟩
     let all : Containing := ⟨{1, 2, 3, 4, 5}, by decide⟩
     (∀ P : Containing, (∃ (p : P ⟶ X) (q : P ⟶ Y), IsProduct p q) ↔ P = three) ∧
     (two ≠ three ∧ all ≠ three) ∧
     IsEmpty (two ⟶ X) ∧
     (Nonempty (all ⟶ X) ∧ Nonempty (all ⟶ Y) ∧ Nonempty (three ⟶ X) ∧ Nonempty (three ⟶ Y) ∧
       IsEmpty (three ⟶ all)) ∧
     (∀ S : Containing, Nonempty (S ⟶ X) ∧ Nonempty (S ⟶ Y) ↔ {1, 2, 3} ⊆ S.set.1)) ∧
    (∀ X Y P : Containing, (∃ (p : P ⟶ X) (q : P ⟶ Y), IsProduct p q) ↔
      P.set.1 = X.set.1 ∪ Y.set.1) := by
  have arrow : ∀ A B : Containing, Nonempty (A ⟶ B) ↔ B.set.1 ⊆ A.set.1 := fun A B =>
    ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩
  have union : ∀ X Y P : Containing, (∃ (p : P ⟶ X) (q : P ⟶ Y), IsProduct p q) ↔
      P.set.1 = X.set.1 ∪ Y.set.1 := by
    intro X Y P
    constructor
    · rintro ⟨p, q, h⟩
      refine Finset.Subset.antisymm ?_ (Finset.union_subset (leOfHom p) (leOfHom q))
      exact (isProduct_iff_le p q).1 h ⟨X.set.1 ∪ Y.set.1, Finset.union_subset X.set.2 Y.set.2⟩
        (Finset.subset_union_left (s₁ := X.set.1)) (Finset.subset_union_right (s₁ := X.set.1))
    · intro h
      have h1 : P ≤ X := show X.set.1 ⊆ P.set.1 from h ▸ Finset.subset_union_left
      have h2 : P ≤ Y := show Y.set.1 ⊆ P.set.1 from h ▸ Finset.subset_union_right
      refine ⟨homOfLE h1, homOfLE h2, (isProduct_iff_le _ _).2 fun S a b => ?_⟩
      exact show P.set.1 ⊆ S.set.1 from h ▸ Finset.union_subset a b
  refine ⟨fun A B => ⟨inferInstance, arrow A B⟩, ⟨fun P => ?_, ⟨?_, ?_⟩, ?_, ?_, fun S => ?_⟩, union⟩
  · rw [union]
    constructor
    · rintro h
      rcases P with ⟨⟨P, hP⟩⟩
      have : P = {1, 2, 3} := h.trans (by decide)
      subst this
      rfl
    · rintro rfl
      decide
  · intro h
    exact absurd (congrArg (fun A : Containing => A.set.1) h) (by decide)
  · intro h
    exact absurd (congrArg (fun A : Containing => A.set.1) h) (by decide)
  · rw [← not_nonempty_iff, arrow]; decide
  · rw [← not_nonempty_iff]; simp only [arrow]; decide
  · rw [arrow, arrow, ← Finset.union_subset_iff]
    exact iff_of_eq (congrArg (· ⊆ S.set.1) (by decide))

/-- Drill `cat.products.binary/one-element`. If `Y` has one element, `X` with its identity and any map
`q : X → Y`, of which there is exactly one, is a product of `X` and `Y`. For given `a` and `b` the only
`u` with `p ∘ u = a` is `a`, and every `u` has `q ∘ u = b`. -/
theorem one_element (X : Type x) (Y : Type y) (hY : ∃ y₀ : Y, ∀ y, y = y₀) :
    (∃! _q : X → Y, True) ∧
    ∀ q : X → Y, IsMapProduct.{w} (id : X → X) q ∧
      ∀ (S : Type w) (a : S → X) (b : S → Y),
        (∀ u : S → X, id ∘ u = a ↔ u = a) ∧ ∀ u : S → X, q ∘ u = b := by
  obtain ⟨y₀, hy⟩ := hY
  have one : ∀ y y' : Y, y = y' := fun y y' => (hy y).trans (hy y').symm
  exact ⟨⟨fun _ => y₀, trivial, fun q _ => funext fun _ => one _ _⟩,
    fun q => ⟨fun S a b => ⟨a, ⟨rfl, funext fun _ => one _ _⟩, fun u hu => hu.1⟩,
      fun S a b => ⟨fun u => Iff.rfl, fun u => funext fun _ => one _ _⟩⟩⟩

/-- Drill `cat.products.binary/how-many-ways`. If `X`, `Y` and `P` have `2`, `3` and `6` elements,
there are `720 = 6 · 5 · 4 · 3 · 2 · 1` pairs of maps `p : P → X`, `q : P → Y` that make `P` a product,
among `46656 = 2⁶ · 3⁶` pairs of maps. They are those for which `e ↦ (p e, q e)` is a bijection from `P`
to the pairs. -/
theorem how_many_ways (X : Type x) (Y : Type y) (P : Type z)
    (hX : Nat.card X = 2) (hY : Nat.card Y = 3) (hP : Nat.card P = 6) :
    Nat.card {m : (P → X) × (P → Y) // IsMapProduct.{w} m.1 m.2} = 720 ∧
    (∀ (p : P → X) (q : P → Y),
      IsMapProduct.{w} p q ↔ Function.Bijective fun e => (p e, q e)) ∧
    Nat.card (X × Y) = 6 ∧ 6 * 5 * 4 * 3 * 2 * 1 = 720 ∧
    Nat.card ((P → X) × (P → Y)) = 46656 ∧ 2 ^ 6 * 3 ^ 6 = 46656 := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have hXY : Nat.card (X × Y) = 6 := by rw [Nat.card_prod, hX, hY]
  refine ⟨?_, fun p q => isMapProduct_iff_bijective p q, hXY, by norm_num, ?_, by norm_num⟩
  · let e : {m : (P → X) × (P → Y) // IsMapProduct.{w} m.1 m.2} ≃ (P ≃ X × Y) :=
      { toFun := fun m => Equiv.ofBijective _ ((isMapProduct_iff_bijective m.1.1 m.1.2).1 m.2)
        invFun := fun f => ⟨(fun t => (f t).1, fun t => (f t).2),
          (isMapProduct_iff_bijective _ _).2 f.bijective⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Equiv.ext fun _ => rfl }
    let f : P ≃ Fin 6 := Finite.equivFinOfCardEq hP
    let g : X × Y ≃ Fin 6 := Finite.equivFinOfCardEq hXY
    rw [Nat.card_congr (e.trans (Equiv.equivCongr f g)), Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hP]

/-! ### Two maps in place of one -/

/-- Drill `cat.products.binary/one-to-one`. If the first part of a map into the pairs is one to one,
so is the map: equal values have equal first parts. -/
theorem one_to_one (X : Type x) (Y : Type y) (S : Type w) (u : S → X × Y)
    (h : Function.Injective (Prod.fst ∘ u)) :
    Function.Injective u ∧ ∀ s t, u s = u t → (u s).1 = (u t).1 ∧ s = t :=
  ⟨h.of_comp, fun _ _ e => ⟨congrArg Prod.fst e, h (congrArg Prod.fst e)⟩⟩

/-- Drill `cat.products.binary/not-from-parts`. It is false that for every map into pairs that is one
to one, one of the parts is. If `X` and `Y` have two elements each, the identity of `X × Y` is one to
one, neither of its parts is, each part takes every value exactly twice, and there are four pairs. -/
theorem not_from_parts :
    (¬ ∀ (X Y S : Type u) (f : S → X × Y), Function.Injective f →
      Function.Injective (Prod.fst ∘ f) ∨ Function.Injective (Prod.snd ∘ f)) ∧
    ∀ (X : Type x) (Y : Type y), Nat.card X = 2 → Nat.card Y = 2 →
      Function.Injective (id : X × Y → X × Y) ∧
      ¬ Function.Injective (Prod.fst ∘ (id : X × Y → X × Y)) ∧
      ¬ Function.Injective (Prod.snd ∘ (id : X × Y → X × Y)) ∧
      (∀ x : X, Nat.card {t : X × Y // t.1 = x} = 2) ∧
      (∀ y : Y, Nat.card {t : X × Y // t.2 = y} = 2) ∧
      Nat.card (X × Y) = 4 := by
  have key : ∀ (X : Type x) (Y : Type y), Nat.card X = 2 → Nat.card Y = 2 →
      Function.Injective (id : X × Y → X × Y) ∧
      ¬ Function.Injective (Prod.fst ∘ (id : X × Y → X × Y)) ∧
      ¬ Function.Injective (Prod.snd ∘ (id : X × Y → X × Y)) ∧
      (∀ x : X, Nat.card {t : X × Y // t.1 = x} = 2) ∧
      (∀ y : Y, Nat.card {t : X × Y // t.2 = y} = 2) ∧
      Nat.card (X × Y) = 4 := by
    intro X Y hX hY
    obtain ⟨x₀, x₁, hx, -⟩ := Nat.card_eq_two_iff.1 hX
    obtain ⟨y₀, y₁, hy, -⟩ := Nat.card_eq_two_iff.1 hY
    refine ⟨Function.injective_id, fun h => hy ?_, fun h => hx ?_, fun x => ?_, fun y => ?_, ?_⟩
    · exact congrArg Prod.snd (@h (x₀, y₀) (x₀, y₁) rfl)
    · exact congrArg Prod.fst (@h (x₀, y₀) (x₁, y₀) rfl)
    · rw [← hY]
      exact Nat.card_congr
        { toFun := fun t => t.1.2, invFun := fun y => ⟨(x, y), rfl⟩,
          left_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl, right_inv := fun _ => rfl }
    · rw [← hX]
      exact Nat.card_congr
        { toFun := fun t => t.1.1, invFun := fun x => ⟨(x, y), rfl⟩,
          left_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl, right_inv := fun _ => rfl }
    · rw [Nat.card_prod, hX, hY]
  refine ⟨fun h => ?_, key⟩
  have a : (ULift.up true : ULift.{u} Bool) ≠ ULift.up false := by simp
  rcases h (ULift.{u} Bool) (ULift.{u} Bool) _ id Function.injective_id with h | h
  · exact a (congrArg Prod.snd (@h (ULift.up true, ULift.up true) (ULift.up true, ULift.up false) rfl))
  · exact a (congrArg Prod.fst (@h (ULift.up true, ULift.up true) (ULift.up false, ULift.up true) rfl))

/-- Drill `cat.products.binary/order-of-a-pair`. If `g` has order `4` and `h` has order `6`, then
`(g, h)` has order `12`. The powers are taken in each part, `(g, h) ^ n` is neutral exactly when `4` and
`6` divide `n`, and `12` is the smallest such `n ≥ 1`. -/
theorem order_of_a_pair (G : Type x) (H : Type y) [Group G] [Group H] (g : G) (h : H)
    (hg : orderOf g = 4) (hh : orderOf h = 6) :
    orderOf (g, h) = 12 ∧
    (∀ n : ℕ, (g, h) ^ n = (g ^ n, h ^ n) ∧ ((g, h) ^ n = 1 ↔ g ^ n = 1 ∧ h ^ n = 1) ∧
      ((g, h) ^ n = 1 ↔ 4 ∣ n ∧ 6 ∣ n)) ∧
    IsLeast {n : ℕ | 1 ≤ n ∧ 4 ∣ n ∧ 6 ∣ n} 12 := by
  refine ⟨?_, fun n => ⟨rfl, Prod.ext_iff, ?_⟩, ⟨by norm_num, fun n hn => ?_⟩⟩
  · rw [Prod.orderOf_mk, hg, hh]; rfl
  · rw [← hg, ← hh, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
    exact Prod.ext_iff
  · obtain ⟨h1, h2, h3⟩ := hn
    omega

/-- A homomorphism out of `G × H` is the product of its two parts. -/
theorem split {G : Type x} {H : Type y} {K : Type z} [Group G] [Group H] [Group K]
    (f : G × H →* K) (g : G) (h : H) : f (g, h) = f (g, 1) * f (1, h) := by
  rw [← map_mul]; simp

/-- The formula `α g * β h` defines a homomorphism exactly when the values commute. -/
theorem formula_iff_commute {G : Type x} {H : Type y} {K : Type z} [Group G] [Group H] [Group K]
    (α : G →* K) (β : H →* K) :
    (∃ f : G × H →* K, ∀ g h, f (g, h) = α g * β h) ↔ ∀ g h, α g * β h = β h * α g := by
  constructor
  · rintro ⟨f, hf⟩ g h
    have e : f ((1, h) * (g, 1)) = f (g, h) := by simp
    rw [map_mul, hf, hf, hf] at e
    simpa using e.symm
  · intro c
    refine ⟨MonoidHom.mk' (fun t => α t.1 * β t.2) fun s t => ?_, fun g h => rfl⟩
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc (α t.1), c t.1 s.2, mul_assoc]

/-- The two parts determine a homomorphism out of `G × H`. -/
theorem parts_injective (G : Type x) (H : Type y) (K : Type z) [Group G] [Group H] [Group K] :
    Function.Injective fun f : G × H →* K =>
      (f.comp (MonoidHom.inl G H), f.comp (MonoidHom.inr G H)) := by
  intro f f' e
  refine MonoidHom.ext fun ⟨g, h⟩ => ?_
  have h1 := DFunLike.congr_fun (congrArg Prod.fst e) g
  have h2 := DFunLike.congr_fun (congrArg Prod.snd e) h
  simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at h1 h2
  rw [split f, split f', h1, h2]

/-- Drill `cat.products.binary/maps-out`. Lines 0 and 1 hold for all groups. Line 2 fails: the formula
`f (g, h) = α g * β h` defines a homomorphism exactly when each `α g` commutes with each `β h`, and
for `G = H = K` not commutative and `α = β` the identity it does not. Such a group is `S₃`. Line 3
follows from line 2: if every pair comes from a homomorphism, then `f ↦ (α, β)` is a bijection. The
claim is false also if any other matching is allowed: for a finite group `G` that is not commutative
there is no bijection at all between the homomorphisms `G × G → G` and the pairs of homomorphisms
`G → G`. -/
theorem maps_out :
    -- line 0
    (∀ (G : Type x) (H : Type y) (K : Type z) [Group G] [Group H] [Group K] (f : G × H →* K),
      ∃ (α : G →* K) (β : H →* K), (∀ g, α g = f (g, 1)) ∧ ∀ h, β h = f (1, h)) ∧
    -- line 1
    (∀ (G : Type x) (H : Type y) (K : Type z) [Group G] [Group H] [Group K],
      (∀ (g : G) (h : H), (g, h) = (g, 1) * (1, h)) ∧
      (∀ (f : G × H →* K) (g : G) (h : H), f (g, h) = f (g, 1) * f (1, h)) ∧
      ∀ f f' : G × H →* K, (∀ g, f (g, 1) = f' (g, 1)) → (∀ h, f (1, h) = f' (1, h)) → f = f') ∧
    -- line 2
    (∀ (G : Type x) (H : Type y) (K : Type z) [Group G] [Group H] [Group K]
      (α : G →* K) (β : H →* K),
      (∃ f : G × H →* K, ∀ g h, f (g, h) = α g * β h) ↔ ∀ g h, α g * β h = β h * α g) ∧
    (∀ (G : Type x) [Group G], (¬ ∀ a b : G, a * b = b * a) →
      ¬ ∃ f : G × G →* G, ∀ g h, f (g, h) = MonoidHom.id G g * MonoidHom.id G h) ∧
    (¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) ∧
    -- line 3 follows from line 2
    (∀ (G : Type x) (H : Type y) (K : Type z) [Group G] [Group H] [Group K],
      (∀ (α : G →* K) (β : H →* K), ∃ f : G × H →* K, ∀ g h, f (g, h) = α g * β h) →
      Function.Bijective fun f : G × H →* K =>
        (f.comp (MonoidHom.inl G H), f.comp (MonoidHom.inr G H))) ∧
    -- the claim is false for every matching
    (∀ (G : Type x) [Group G] [Finite G], (¬ ∀ a b : G, a * b = b * a) →
      ¬ Nonempty ((G × G →* G) ≃ (G →* G) × (G →* G))) := by
  have no : ∀ (G : Type x) [Group G], (¬ ∀ a b : G, a * b = b * a) →
      ¬ ∃ f : G × G →* G, ∀ g h, f (g, h) = MonoidHom.id G g * MonoidHom.id G h :=
    fun G _ h k => h ((formula_iff_commute _ _).1 k)
  refine ⟨?_, ?_, fun G H K _ _ _ => formula_iff_commute, no, by decide, ?_, ?_⟩
  · intro G H K _ _ _ f
    exact ⟨f.comp (MonoidHom.inl G H), f.comp (MonoidHom.inr G H), fun _ => rfl, fun _ => rfl⟩
  · intro G H K _ _ _
    refine ⟨fun g h => by simp, split, fun f f' h1 h2 => ?_⟩
    refine MonoidHom.ext fun ⟨g, h⟩ => ?_
    rw [split f, split f', h1, h2]
  · intro G H K _ _ _ h
    refine ⟨parts_injective G H K, fun ⟨α, β⟩ => ?_⟩
    obtain ⟨f, hf⟩ := h α β
    refine ⟨f, Prod.ext (MonoidHom.ext fun g => ?_) (MonoidHom.ext fun h => ?_)⟩
    · simpa using hf g 1
    · simpa using hf 1 h
  · rintro G _ _ hG ⟨e⟩
    have : Finite (G →* G) := Finite.of_injective _ DFunLike.coe_injective
    have : Finite (G × G →* G) := Finite.of_injective _ DFunLike.coe_injective
    have sur := (parts_injective G G G).surjective_of_finite e
    obtain ⟨f, hf⟩ := sur (MonoidHom.id G, MonoidHom.id G)
    refine no G hG ⟨f, fun g h => ?_⟩
    have h1 := DFunLike.congr_fun (congrArg Prod.fst hf) g
    have h2 := DFunLike.congr_fun (congrArg Prod.snd hf) h
    simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at h1 h2
    rw [split f, h1, h2]

/-- Drill `cat.products.binary/sets-out`. If `X`, `Y` and `T` have `2`, `3` and `2` elements, there are
`36` maps from `T` to the pairs, `64` maps from the pairs to `T`, and `32` pairs of maps `X → T`,
`Y → T`. A map into the pairs is a map to each factor. A map from the disjoint union of `X` and `Y`,
which has `5` elements, is a map from each of them. -/
theorem sets_out (X : Type x) (Y : Type y) (T : Type z)
    (hX : Nat.card X = 2) (hY : Nat.card Y = 3) (hT : Nat.card T = 2) :
    (Nat.card (T → X × Y) = 36 ∧ Nat.card (X × Y → T) = 64 ∧
      Nat.card ((X → T) × (Y → T)) = 32) ∧
    (2 ^ 2 * 3 ^ 2 = 36 ∧ 2 ^ 6 = 64 ∧ 2 ^ 2 * 2 ^ 3 = 32) ∧
    (Function.Bijective fun u : T → X × Y => (Prod.fst ∘ u, Prod.snd ∘ u)) ∧
    (Function.Bijective fun u : X ⊕ Y → T => (u ∘ Sum.inl, u ∘ Sum.inr)) ∧
    Nat.card (X ⊕ Y) = 2 + 3 := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : Finite Y := Nat.finite_of_card_ne_zero (by omega)
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, by norm_num, ⟨fun u v h => funext fun s => ?_,
    fun ab => ⟨fun s => (ab.1 s, ab.2 s), rfl⟩⟩, ⟨fun u v h => funext fun s => ?_,
    fun ab => ⟨Sum.elim ab.1 ab.2, rfl⟩⟩, ?_⟩
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hT]
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hT]
  · simp [Nat.card_prod, Nat.card_fun, hX, hY, hT]
  · exact Prod.ext (congrFun (congrArg Prod.fst h) s) (congrFun (congrArg Prod.snd h) s)
  · cases s with
    | inl s => exact congrFun (congrArg Prod.fst h) s
    | inr s => exact congrFun (congrArg Prod.snd h) s
  · rw [Nat.card_sum, hX, hY]

/-! ### Which half fails? -/

/-- The set of the two pairs `(0, 0)` and `(1, 1)`. -/
abbrev Diagonal : Type := {t : Fin 2 × Fin 2 // t = (0, 0) ∨ t = (1, 1)}

/-- Drill `cat.products.binary/which-half`. For options 0 and 2 there is always at most one `u` and
not always one; for option 1 always at least one and not always at most one; option 3 is a product.
So exactly the options 0 and 2 are right. In both of them no two elements of `P` give the same
answers, and for `a = 0`, `b = 1` there is no `u` from a set with one element. -/
theorem which_half :
    let p₀ : Diagonal → Fin 2 := fun t => t.1.1
    let q₀ : Diagonal → Fin 2 := fun t => t.1.2
    let p₁ : Fin 2 × Fin 2 × Fin 2 → Fin 2 := fun t => t.1
    let q₁ : Fin 2 × Fin 2 × Fin 2 → Fin 2 := fun t => t.2.1
    let p₃ : Fin 2 × Fin 2 → Fin 2 := fun t => t.2
    let q₃ : Fin 2 × Fin 2 → Fin 2 := fun t => t.1
    (AtMostOne.{w} p₀ q₀ ∧ ¬ AtLeastOne.{w} p₀ q₀) ∧
    (¬ AtMostOne.{w} p₁ q₁ ∧ AtLeastOne.{w} p₁ q₁) ∧
    (∀ p₂ q₂ : Empty → Fin 2, AtMostOne.{w} p₂ q₂ ∧ ¬ AtLeastOne.{w} p₂ q₂) ∧
    IsMapProduct.{w} p₃ q₃ ∧
    -- the explanation
    (∀ s t : Diagonal, p₀ s = p₀ t → q₀ s = q₀ t → s = t) ∧
    (¬ ∃ u : PUnit.{w + 1} → Diagonal, p₀ ∘ u = (fun _ => 0) ∧ q₀ ∘ u = fun _ => 1) ∧
    (∀ p₂ q₂ : Empty → Fin 2,
      ¬ ∃ u : PUnit.{w + 1} → Empty, p₂ ∘ u = (fun _ => 0) ∧ q₂ ∘ u = fun _ => 1) := by
  intro p₀ q₀ p₁ q₁ p₃ q₃
  have i₀ : ∀ s t : Diagonal, p₀ s = p₀ t → q₀ s = q₀ t → s = t :=
    fun s t h k => Subtype.ext (Prod.ext h k)
  have n₀ : ¬ ∃ u : PUnit.{w + 1} → Diagonal, p₀ ∘ u = (fun _ => 0) ∧ q₀ ∘ u = fun _ => 1 := by
    rintro ⟨u, h, k⟩
    have h' : (u PUnit.unit).1.1 = 0 := congrFun h PUnit.unit
    have k' : (u PUnit.unit).1.2 = 1 := congrFun k PUnit.unit
    rcases (u PUnit.unit).2 with e | e <;> rw [e] at h' k' <;> revert h' k' <;> decide
  have n₂ : ∀ p₂ q₂ : Empty → Fin 2,
      ¬ ∃ u : PUnit.{w + 1} → Empty, p₂ ∘ u = (fun _ => 0) ∧ q₂ ∘ u = fun _ => 1 :=
    fun _ _ ⟨u, _⟩ => (u PUnit.unit).elim
  refine ⟨⟨fun S a b u u' h h' => funext fun s => ?_, fun h => n₀ (h _ _ _)⟩,
    ⟨fun h => ?_, fun S a b => ⟨fun s => (a s, b s, 0), rfl, rfl⟩⟩,
    fun p₂ q₂ => ⟨fun S a b u u' _ _ => funext fun s => (u s).elim, fun h => n₂ p₂ q₂ (h _ _ _)⟩,
    ?_, i₀, n₀, n₂⟩
  · exact i₀ _ _ (congrFun (h.1.trans h'.1.symm) s) (congrFun (h.2.trans h'.2.symm) s)
  · have e := h PUnit (fun _ => 0) (fun _ => 0) (fun _ => (0, 0, 0)) (fun _ => (0, 0, 1))
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact absurd (congrFun e PUnit.unit) (by decide)
  · rw [isMapProduct_iff_bijective]
    decide

/-- The plane, as the set of pairs of real numbers. -/
def Plane : Type := ℝ × ℝ

/-- Every subset of `Plane` is called open. -/
instance : TopologicalSpace Plane := ⊥

/-- Drill `cat.products.binary/every-subset-open`. Every subset of `Plane` is open, and every map from
`Plane` to a space is continuous, so both projections are and option 0 is wrong. Points with the same
projections are equal, so option 1 is wrong. A map into `Plane` is `s ↦ (a s, b s)` when its parts are
`a` and `b`, so option 3 is wrong. Option 2 is right: `a = b =` the identity of the line are
continuous, and no continuous `u` has these parts. Indeed the point `(0, 0)` is open, only `0` goes
there under `s ↦ (s, s)`, and `{0}` is not open in the line. -/
theorem every_subset_open :
    let p : Plane → ℝ := fun t => t.1
    let q : Plane → ℝ := fun t => t.2
    (∀ U : Set Plane, IsOpen U) ∧
    (∀ (T : Type w) [TopologicalSpace T] (f : Plane → T), Continuous f) ∧
    -- options 0, 1, 3 are wrong
    (Continuous p ∧ Continuous q) ∧
    (¬ ∃ s t : Plane, s ≠ t ∧ p s = p t ∧ q s = q t) ∧
    (¬ ∃ (S : Type w) (_ : TopologicalSpace S) (a b : S → ℝ) (u u' : S → Plane),
      Continuous a ∧ Continuous b ∧ Continuous u ∧ Continuous u' ∧ u ≠ u' ∧
      (p ∘ u = a ∧ q ∘ u = b) ∧ (p ∘ u' = a ∧ q ∘ u' = b)) ∧
    (∀ (S : Type w) (a b : S → ℝ) (u : S → Plane),
      (p ∘ u = a ∧ q ∘ u = b) ↔ u = fun s => (a s, b s)) ∧
    -- option 2 is right
    (Continuous (fun s : ℝ => s) ∧
      ¬ ∃ u : ℝ → Plane, Continuous u ∧ p ∘ u = (fun s => s) ∧ q ∘ u = fun s => s) ∧
    -- the reason
    (let d : ℝ → Plane := fun s => (s, s)
     ¬ Continuous d ∧ IsOpen ({((0 : ℝ), (0 : ℝ))} : Set Plane) ∧
      (∀ s, d s = ((0 : ℝ), (0 : ℝ)) ↔ s = 0) ∧ ¬ IsOpen ({0} : Set ℝ)) := by
  intro p q
  have op : ∀ U : Set Plane, IsOpen U := fun _ => trivial
  have only : ∀ (S : Type w) (a b : S → ℝ) (u : S → Plane),
      (p ∘ u = a ∧ q ∘ u = b) ↔ u = fun s => (a s, b s) := by
    intro S a b u
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨rfl, rfl⟩
  have zero : ∀ s : ℝ, ((s, s) : ℝ × ℝ) = (0, 0) ↔ s = 0 := by simp
  let d : ℝ → Plane := fun s => (s, s)
  have nd : ¬ Continuous d := by
    intro h
    have k := h.isOpen_preimage _ (op {((0 : ℝ), (0 : ℝ))})
    have e : d ⁻¹' {((0 : ℝ), (0 : ℝ))} = {0} := Set.ext zero
    rw [e] at k
    exact not_isOpen_singleton (0 : ℝ) k
  refine ⟨op, fun T _ f => ⟨fun _ _ => op _⟩, ⟨⟨fun _ _ => op _⟩, ⟨fun _ _ => op _⟩⟩, ?_, ?_, only,
    ⟨continuous_id, ?_⟩, nd, op _, zero, not_isOpen_singleton 0⟩
  · rintro ⟨s, t, h, h1, h2⟩
    exact h (Prod.ext h1 h2)
  · rintro ⟨S, _, a, b, u, u', -, -, -, -, h, h1, h2⟩
    exact h (((only S a b u).1 h1).trans ((only S a b u').1 h2).symm)
  · rintro ⟨u, hu, h1, h2⟩
    have : u = d :=
      funext fun s => Prod.ext (congrFun h1 s) (congrFun h2 s)
    exact nd (this ▸ hu)

/-- The positive whole numbers as objects, with an arrow from `a` to `b` when `a` divides `b`. -/
structure Divides where
  /-- the number -/
  num : ℕ+

instance : Preorder Divides where
  le a b := a.num ∣ b.num
  le_refl a := dvd_refl a.num
  le_trans _ _ _ h k := dvd_trans h k

/-- The definition of a product, tested with the one object `S` only. -/
def PassesWith {C : Type u} [Category.{v} C] (S : C) {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Prop :=
  ∀ (a : S ⟶ X) (b : S ⟶ Y), ∃! u : S ⟶ P, u ≫ p = a ∧ u ≫ q = b

/-- Drill `cat.products.binary/test-with-one-source`. There is one arrow from `a` to `b` when `a`
divides `b`, and otherwise none; from `1` there is exactly one to every number. Every common divisor
`P` of `X` and `Y` passes the test with `S = 1`. For `12` and `18` these are `1`, `2`, `3` and `6`, and
only `6` is a product, so the test with `S = 1` is not enough. Among sets the test with any one set
that has one element is enough. -/
theorem test_with_one_source :
    (∀ a b : Divides, Subsingleton (a ⟶ b) ∧ (Nonempty (a ⟶ b) ↔ a.num ∣ b.num)) ∧
    (∀ X : Divides, ∃! _f : (⟨1⟩ : Divides) ⟶ X, True) ∧
    -- it is not enough
    (¬ ∀ (X Y P : Divides) (p : P ⟶ X) (q : P ⟶ Y),
      PassesWith (⟨1⟩ : Divides) p q → IsProduct p q) ∧
    -- every common divisor passes
    (∀ X Y P : Divides, (∃ (p : P ⟶ X) (q : P ⟶ Y), PassesWith (⟨1⟩ : Divides) p q) ↔
      P.num ∣ X.num ∧ P.num ∣ Y.num) ∧
    (∀ P : Divides, (∃ (p : P ⟶ ⟨12⟩) (q : P ⟶ ⟨18⟩), PassesWith (⟨1⟩ : Divides) p q) ↔
      P.num = 1 ∨ P.num = 2 ∨ P.num = 3 ∨ P.num = 6) ∧
    (∀ P : Divides, (∃ (p : P ⟶ ⟨12⟩) (q : P ⟶ ⟨18⟩), IsProduct p q) ↔ P.num = 6) ∧
    -- for sets one set with one element is enough
    (∀ (X : Type x) (Y : Type y) (P : Type z) (p : P → X) (q : P → Y) (E : Type v),
      (∃ e₀ : E, ∀ e, e = e₀) →
      (∀ (a : E → X) (b : E → Y), ∃! u : E → P, p ∘ u = a ∧ q ∘ u = b) →
      IsMapProduct.{w} p q) := by
  have pass : ∀ X Y P : Divides, (∃ (p : P ⟶ X) (q : P ⟶ Y), PassesWith (⟨1⟩ : Divides) p q) ↔
      P.num ∣ X.num ∧ P.num ∣ Y.num := by
    intro X Y P
    constructor
    · rintro ⟨p, q, -⟩
      exact ⟨leOfHom p, leOfHom q⟩
    · rintro ⟨h, k⟩
      exact ⟨homOfLE h, homOfLE k, fun a b => ⟨homOfLE (one_dvd P.num),
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩
  have six : ∀ n : ℕ+, n ∣ 6 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
    intro n
    constructor
    · intro h
      have h6 : n ≤ 6 := PNat.le_of_dvd h
      have h' : (n : ℕ) ∣ 6 := PNat.dvd_iff.1 h
      have h6' : (n : ℕ) ≤ 6 := h6
      have pos := n.pos
      simp only [← PNat.coe_inj]
      change (n : ℕ) = 1 ∨ (n : ℕ) = 2 ∨ (n : ℕ) = 3 ∨ (n : ℕ) = 6
      generalize (n : ℕ) = m at *
      interval_cases m <;> revert h' <;> decide
    · rintro (rfl | rfl | rfl | rfl) <;> exact PNat.dvd_iff.2 (by decide)
  have g : PNat.gcd 12 18 = 6 := PNat.eq (by rw [PNat.gcd_coe]; rfl)
  have common : ∀ n : ℕ+, n ∣ 12 ∧ n ∣ 18 ↔ n ∣ 6 := fun n =>
    ⟨fun h => g ▸ PNat.dvd_gcd h.1 h.2,
      fun h => ⟨h.trans (PNat.dvd_iff.2 (by decide)), h.trans (PNat.dvd_iff.2 (by decide))⟩⟩
  have prod : ∀ P : Divides, (∃ (p : P ⟶ ⟨12⟩) (q : P ⟶ ⟨18⟩), IsProduct p q) ↔ P.num = 6 := by
    intro P
    constructor
    · rintro ⟨p, q, h⟩
      refine PNat.dvd_antisymm ((common _).1 ⟨leOfHom p, leOfHom q⟩) ?_
      have c := (common 6).2 (dvd_refl 6)
      exact (isProduct_iff_le p q).1 h ⟨6⟩ c.1 c.2
    · intro h
      have c := (common P.num).2 (h ▸ dvd_refl _)
      refine ⟨homOfLE c.1, homOfLE c.2, (isProduct_iff_le _ _).2 fun S a b => ?_⟩
      exact show S.num ∣ P.num from h ▸ (common _).1 ⟨a, b⟩
  refine ⟨fun a b => ⟨inferInstance, ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩⟩,
    fun X => ⟨homOfLE (one_dvd X.num), trivial, fun _ _ => Subsingleton.elim _ _⟩,
    fun h => ?_, pass, fun P => ?_, prod, ?_⟩
  · obtain ⟨p, q, hpq⟩ := (pass ⟨12⟩ ⟨18⟩ ⟨1⟩).2 ⟨one_dvd _, one_dvd _⟩
    exact absurd ((prod ⟨1⟩).1 ⟨p, q, h _ _ _ p q hpq⟩) (by decide)
  · rw [pass, ← six]; exact common P.num
  · rintro X Y P p q E ⟨e₀, he⟩ h
    rw [isMapProduct_iff_bijective]
    refine ⟨fun s t hst => ?_, fun ⟨x, y⟩ => ?_⟩
    · exact congrFun ((h (fun _ => p t) (fun _ => q t)).unique (y₁ := fun _ => s)
        (y₂ := fun _ => t) ⟨funext fun _ => congrArg Prod.fst hst,
          funext fun _ => congrArg Prod.snd hst⟩ ⟨rfl, rfl⟩) e₀
    · obtain ⟨u, ⟨h1, h2⟩, -⟩ := h (fun _ => x) (fun _ => y)
      exact ⟨u e₀, Prod.ext (congrFun h1 _) (congrFun h2 _)⟩

end Arche.Drills.Items.ProductDefinition
