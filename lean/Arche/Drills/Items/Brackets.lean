import Arche.Lessons.Category.FamilyProducts
import Arche.Lessons.Category.EndsExamples
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.Brackets

/-!
Certificates for the drills of `library/drills/dev.cat.families.regroup.brackets.yaml`. Maps are functions
between sets, and `f ∘ g` is first `g`, then `f`, as in the text.
-/

/-! ### What do the components decide? -/

/-- Equal first components and equal second components give equal maps. -/
theorem of_components {S X Y : Type*} {u v : S → X × Y} (h₁ : Prod.fst ∘ u = Prod.fst ∘ v)
    (h₂ : Prod.snd ∘ u = Prod.snd ∘ v) : u = v :=
  funext fun s => Prod.ext (congrFun h₁ s) (congrFun h₂ s)

/-- In a set with exactly one element any two elements are equal. -/
theorem only_one {A : Type*} (h : ∃! _a : A, True) (x y : A) : x = y :=
  (h.choose_spec.2 x trivial).trans (h.choose_spec.2 y trivial).symm

/-- Drill `dev.cat.families.regroup.brackets/when-one-is-enough`. Let `u` and `v` have the same first
component. Then `u = v` follows if `Y` has exactly one element, if `S` is empty, and if the second components
agree (options 1, 3 and 4). It does not follow if `X` has exactly one element, and not if `S` has exactly one
(options 0 and 2). The rest is the explanation: if `u ≠ v`, the second components differ at some element of
`S`. If `X` has one element, any two maps have the same first component. And for given sets the first
component is enough exactly if `S` is empty, or `X` is empty, or `Y` has at most one element. -/
theorem when_one_is_enough :
    (∀ {S X Y : Type*} (u v : S → X × Y), Prod.fst ∘ u = Prod.fst ∘ v →
      ((∃! _y : Y, True) → u = v) ∧ (IsEmpty S → u = v) ∧ (Prod.snd ∘ u = Prod.snd ∘ v → u = v) ∧
      (u ≠ v → ∃ s, (u s).2 ≠ (v s).2)) ∧
    (¬ ∀ (S X Y : Type) (u v : S → X × Y), Prod.fst ∘ u = Prod.fst ∘ v → (∃! _x : X, True) → u = v) ∧
    (¬ ∀ (S X Y : Type) (u v : S → X × Y), Prod.fst ∘ u = Prod.fst ∘ v → (∃! _s : S, True) → u = v) ∧
    (∀ {S X Y : Type*} (u v : S → X × Y), (∃! _x : X, True) → Prod.fst ∘ u = Prod.fst ∘ v) ∧
    ∀ S X Y : Type*, (∀ u v : S → X × Y, Prod.fst ∘ u = Prod.fst ∘ v → u = v) ↔
      IsEmpty S ∨ IsEmpty X ∨ ∀ y z : Y, y = z := by
  -- One counterexample for both wrong options: two points over the same first entry.
  have two : (fun _ : Unit => ((), false)) ≠ fun _ => ((), true) := fun h =>
    Bool.noConfusion (congrArg Prod.snd (congrFun h ()))
  refine ⟨fun u v h => ⟨fun one => of_components h (funext fun _ => only_one one _ _),
      fun none => funext fun s => none.elim s, of_components h, fun ne => ?_⟩,
    fun h => two (h Unit Unit Bool _ _ rfl ⟨(), trivial, fun _ _ => rfl⟩),
    fun h => two (h Unit Unit Bool _ _ rfl ⟨(), trivial, fun _ _ => rfl⟩),
    fun u v one => funext fun _ => only_one one _ _, fun S X Y => ⟨fun h => ?_, ?_⟩⟩
  · by_contra all
    exact ne (of_components h (funext fun s => by_contra fun k => all ⟨s, k⟩))
  · by_contra no
    simp only [not_or, not_isEmpty_iff, not_forall] at no
    obtain ⟨⟨s⟩, ⟨x⟩, y, z, ne⟩ := no
    exact ne (congrArg Prod.snd (congrFun (h (fun _ => (x, y)) (fun _ => (x, z)) rfl) s))
  · rintro (none | none | all) u v h
    · exact funext fun s => none.elim s
    · exact funext fun s => none.elim (u s).1
    · exact of_components h (funext fun _ => all _ _)

/-! ### Which work is done where? -/

/-- The map `⟨a, b⟩` with `⟨a, b⟩(x) = (a(x), b(x))`. -/
def pair {S X Y : Type*} (a : S → X) (b : S → Y) : S → X × Y := fun x => (a x, b x)

/-- The map `a × b` with `(a × b)(x, y) = (a(x), b(y))`. -/
def side {X Y X' Y' : Type*} (a : X → X') (b : Y → Y') : X × Y → X' × Y' := fun z => (a z.1, b z.2)

/-- Drill `dev.cat.families.regroup.brackets/follow-the-wires`. With `f(x) = x + 1`, `g(x) = x²` and
`h(x) = 2x` on the integers the four numbers are `7`, `16`, `36` and `9`. The other equations are the
intermediate values of the explanation. -/
theorem follow_the_wires (f g h : ℤ → ℤ) (hf : ∀ x, f x = x + 1) (hg : ∀ x, g x = x ^ 2)
    (hh : ∀ x, h x = 2 * x) :
    (pair f g (h 3)).1 = 7 ∧ (side f g (3, 4)).2 = 16 ∧ (side f g (pair h f 5)).2 = 36 ∧
    (side f id (side h f (2, 3))).1 + (side f id (side h f (2, 3))).2 = 9 ∧
    h 3 = 6 ∧ side f g (3, 4) = (4, 16) ∧ pair h f 5 = (10, 6) ∧ side h f (2, 3) = (4, 4) ∧
    side f id (4, 4) = (5, 4) := by
  simp [pair, side, hf, hg, hh]

/-- Drill `dev.cat.families.regroup.brackets/same-arrow`. For all functions `f`, `g`, `h` from `ℝ` to `ℝ` the
first, the second and the fifth composite are `⟨h ∘ f, g⟩` (options 0, 1 and 4). The third and the fourth are
not for all of them (options 2 and 3). The components of these two are those of the explanation. -/
theorem same_arrow :
    (∀ f g h : ℝ → ℝ, side h id ∘ pair f g = pair (h ∘ f) g ∧ side h g ∘ pair f id = pair (h ∘ f) g ∧
      side (h ∘ f) g ∘ pair id id = pair (h ∘ f) g) ∧
    (¬ ∀ f g h : ℝ → ℝ, pair f g ∘ h = pair (h ∘ f) g) ∧
    (¬ ∀ f g h : ℝ → ℝ, side h h ∘ pair f g = pair (h ∘ f) g) ∧
    ∀ (f g h : ℝ → ℝ) (x : ℝ), (pair f g ∘ h) x = (f (h x), g (h x)) ∧
      (side h h ∘ pair f g) x = (h (f x), h (g x)) := by
  refine ⟨fun f g h => ⟨rfl, rfl, rfl⟩, fun all => ?_, fun all => ?_, fun f g h x => ⟨rfl, rfl⟩⟩
  -- Both fail for `f = g = 1` and `h(x) = x + 1`, at `0`: the second component is `1` instead of `0`.
  · have := congrArg Prod.snd (congrFun (all id id fun x => x + 1) 0)
    simp [pair] at this
  · have := congrArg Prod.snd (congrFun (all id id fun x => x + 1) 0)
    simp [pair, side] at this

/-! ### How many respect the questions? -/

/-- The bijections of `X × Y` that keep the first entry are the same as one bijection of `Y` for each first
entry. -/
def keepFirst (X Y : Type*) : {σ : Equiv.Perm (X × Y) // ∀ z, (σ z).1 = z.1} ≃ (X → Equiv.Perm Y) where
  toFun σ x :=
    { toFun := fun y => (σ.1 (x, y)).2
      invFun := fun y => (σ.1.symm (x, y)).2
      left_inv := fun y => by
        have h : (x, (σ.1 (x, y)).2) = σ.1 (x, y) := Prod.ext (σ.2 (x, y)).symm rfl
        change (σ.1.symm (x, (σ.1 (x, y)).2)).2 = y
        rw [h, Equiv.symm_apply_apply]
      right_inv := fun y => by
        have back : (σ.1.symm (x, y)).1 = x := by
          have := σ.2 (σ.1.symm (x, y))
          rw [Equiv.apply_symm_apply] at this
          exact this.symm
        have h : (x, (σ.1.symm (x, y)).2) = σ.1.symm (x, y) := Prod.ext back.symm rfl
        change (σ.1 (x, (σ.1.symm (x, y)).2)).2 = y
        rw [h, Equiv.apply_symm_apply] }
  invFun τ :=
    ⟨{ toFun := fun z => (z.1, τ z.1 z.2)
       invFun := fun z => (z.1, (τ z.1).symm z.2)
       left_inv := fun z => by simp
       right_inv := fun z => by simp }, fun _ => rfl⟩
  left_inv σ := Subtype.ext (Equiv.ext fun z => Prod.ext (σ.2 z).symm rfl)
  right_inv τ := funext fun x => Equiv.ext fun y => rfl

/-- Drill `dev.cat.families.regroup.brackets/keep-the-entries`. For a set `X` with two elements there are
`24` bijections of `X × X`. Exactly `1` keeps both entries, the identity. Exactly `1` exchanges both, and it
sends each pair to its mirror image. Exactly `4` keep the first entry. -/
theorem keep_the_entries {X : Type*} (two : Nat.card X = 2) :
    Nat.card (Equiv.Perm (X × X)) = 24 ∧
    Nat.card {σ : Equiv.Perm (X × X) // ∀ z, (σ z).1 = z.1 ∧ (σ z).2 = z.2} = 1 ∧
    Nat.card {σ : Equiv.Perm (X × X) // ∀ z, (σ z).1 = z.2 ∧ (σ z).2 = z.1} = 1 ∧
    Nat.card {σ : Equiv.Perm (X × X) // ∀ z, (σ z).1 = z.1} = 4 ∧
    (∀ σ : Equiv.Perm (X × X), (∀ z, (σ z).1 = z.1 ∧ (σ z).2 = z.2) ↔ σ = Equiv.refl _) ∧
    ∀ σ : Equiv.Perm (X × X), (∀ z, (σ z).1 = z.2 ∧ (σ z).2 = z.1) ↔ ∀ x y, σ (x, y) = (y, x) := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨?_, ?_, ?_, ?_, fun σ => ⟨fun h => Equiv.ext fun z => Prod.ext (h z).1 (h z).2, ?_⟩,
    fun σ => ⟨fun h x y => Prod.ext (h (x, y)).1 (h (x, y)).2, fun h z => ?_⟩⟩
  · rw [Nat.card_perm, Nat.card_prod, two]
    decide
  · exact Nat.card_eq_one_iff_exists.mpr ⟨⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩, fun σ =>
      Subtype.ext (Equiv.ext fun z => Prod.ext (σ.2 z).1 (σ.2 z).2)⟩
  · exact Nat.card_eq_one_iff_exists.mpr ⟨⟨Equiv.prodComm X X, fun _ => ⟨rfl, rfl⟩⟩, fun σ =>
      Subtype.ext (Equiv.ext fun z => Prod.ext (σ.2 z).1 (σ.2 z).2)⟩
  · rw [Nat.card_congr (keepFirst X X), Nat.card_fun, Nat.card_perm, two]
    decide
  · rintro rfl z
    exact ⟨rfl, rfl⟩
  · rw [show σ z = (z.2, z.1) from h z.1 z.2]
    exact ⟨rfl, rfl⟩

/-- If `X` is empty, both products are empty. -/
theorem empty_factor (X Y Z : Type*) (none : IsEmpty X) :
    IsEmpty (X × Y) ∧ IsEmpty (X × Z) ∧ Nonempty (X × Y ≃ X × Z) :=
  ⟨⟨fun z => none.false z.1⟩, ⟨fun z => none.false z.1⟩, ⟨⟨fun z => none.elim z.1,
    fun z => none.elim z.1, fun z => none.elim z.1, fun z => none.elim z.1⟩⟩⟩

/-- Drill `dev.cat.families.regroup.brackets/cancel-a-factor`. The answer is no: there are finite sets with a
bijection between `X × Y` and `X × Z` whose `Y` and `Z` have different numbers of elements. If `X` is empty,
both products are empty, whatever `Y` and `Z` are, and so there is a bijection. If `X` is not empty, `Y` and
`Z` have equally many elements. -/
theorem cancel_a_factor :
    (¬ ∀ (X Y Z : Type) [Finite X] [Finite Y] [Finite Z], Nonempty (X × Y ≃ X × Z) →
      Nat.card Y = Nat.card Z) ∧
    (∀ X Y Z : Type*, IsEmpty X → IsEmpty (X × Y) ∧ IsEmpty (X × Z) ∧ Nonempty (X × Y ≃ X × Z)) ∧
    ∀ (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z], Nonempty X → Nonempty (X × Y ≃ X × Z) →
      Nat.card Y = Nat.card Z := by
  refine ⟨fun h => ?_, empty_factor, fun X Y Z _ _ _ _ ⟨e⟩ => ?_⟩
  · have := h Empty Unit Bool (empty_factor Empty Unit Bool inferInstance).2.2
    simp at this
  · have same := Nat.card_congr e
    rw [Nat.card_prod, Nat.card_prod] at same
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos same

/-! ### What is the product of nothing? -/

open CategoryTheory
open Arche.Lessons.Category.Universal (Terminal Product FamilyProduct)
open Arche.Lessons.Category.ProductExamples (ThinOb product_iff)

universe u v w

/-- The positive divisors of `12`, with one arrow `a → b` if `a` divides `b`, and none otherwise. -/
abbrev DivisorsOfTwelve : Type :=
  ThinOb (P := {n : ℕ // n ∣ 12}) (r := fun a b => a.1 ∣ b.1) (fun _ => dvd_rfl) fun _ _ _ => dvd_trans

/-- The integers `0, 1, 2, …`, with one arrow `a → b` if `a` divides `b`, and none otherwise. -/
abbrev NumbersDivide : Type :=
  ThinOb (P := ℕ) (r := fun a b => a ∣ b) (fun _ => dvd_rfl) fun _ _ _ => dvd_trans

/-- The integers from `1` to `10`, with one arrow `a → b` if `a ≤ b`, and none otherwise. -/
abbrev OneToTen : Type :=
  ThinOb (P := {n : ℕ // 1 ≤ n ∧ n ≤ 10}) (r := fun a b => a.1 ≤ b.1) (fun _ => le_rfl)
    fun _ _ _ => le_trans

/-- The subsets of `{1, 2, 3}`, with one arrow `a → b` if `a ⊆ b`, and none otherwise. -/
abbrev Subsets : Type :=
  ThinOb (P := {A : Set ℕ // A ⊆ {1, 2, 3}}) (r := fun a b => a.1 ⊆ b.1)
    (fun _ => subset_rfl) fun _ _ _ => subset_trans

/-- `m`, with suitable projections, is a product of `a` and `b`. -/
def IsProductOf {C : Type u} [Category.{v} C] (m a b : C) : Prop :=
  ∃ (p : m ⟶ a) (q : m ⟶ b), Product p q

/-- Drill `dev.cat.families.regroup.brackets/empty-products`. An object with exactly one arrow from every
object is the same as a product of no factors. In the four lines there is exactly one such object: `12`,
`0`, `10`, and the subset `{1, 2, 3}`, which has `3` elements. The rest is the end of the explanation: a
product of two objects is the greatest common divisor, the smaller number or the intersection, and in every
category a product of `a` and an object with exactly one arrow from every object is `a` itself. -/
theorem empty_products :
    (∀ {C : Type u} [Category.{v} C] {T : C} (X : PEmpty.{w + 1} → C) (p : ∀ j, T ⟶ X j),
      FamilyProduct p ↔ Terminal T) ∧
    ((∃ a : DivisorsOfTwelve, Terminal a) ∧ ∀ a : DivisorsOfTwelve, Terminal a ↔ a.1 = 12) ∧
    (∀ a : NumbersDivide, Terminal a ↔ a = (0 : ℕ)) ∧
    ((∃ a : OneToTen, Terminal a) ∧ ∀ a : OneToTen, Terminal a ↔ a.1 = 10) ∧
    ((∃ a : Subsets, Terminal a) ∧ (∀ a : Subsets, Terminal a ↔ a.1 = {1, 2, 3}) ∧
      ∀ a : Subsets, Terminal a → a.1.ncard = 3) ∧
    ((∀ m a b : DivisorsOfTwelve, IsProductOf m a b ↔ m.1 = Nat.gcd a.1 b.1) ∧
      (∀ m a b : NumbersDivide, IsProductOf m a b ↔ m = Nat.gcd a b) ∧
      (∀ m a b : OneToTen, IsProductOf m a b ↔ m.1 = min a.1 b.1) ∧
      ∀ m a b : Subsets, IsProductOf m a b ↔ m.1 = a.1 ∩ b.1) ∧
    ∀ {C : Type u} [Category.{v} C] {T : C}, Terminal T → ∀ a : C, IsProductOf a a T := by
  have twelve (a : DivisorsOfTwelve) : Terminal a ↔ a.1 = 12 := by
    refine (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ a).2.trans ⟨fun h => ?_, fun h x => ?_⟩
    · exact Nat.dvd_antisymm a.2 (h ⟨12, dvd_rfl⟩)
    · rw [h]
      exact x.2
  have zero (a : NumbersDivide) : Terminal a ↔ a = (0 : ℕ) := by
    refine (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ a).2.trans ⟨fun h => ?_, ?_⟩
    · exact Nat.eq_zero_of_zero_dvd (h (0 : ℕ))
    · rintro rfl x
      exact dvd_zero (α := ℕ) x
  have ten (a : OneToTen) : Terminal a ↔ a.1 = 10 := by
    refine (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ a).2.trans ⟨fun h => ?_, fun h x => ?_⟩
    · exact le_antisymm a.2.2 (h ⟨10, by decide⟩)
    · rw [h]
      exact x.2.2
  have whole (a : Subsets) : Terminal a ↔ a.1 = {1, 2, 3} := by
    refine (Arche.Lessons.Category.EndsExamples.minimum_iff _ _ a).2.trans ⟨fun h => ?_, fun h x => ?_⟩
    · exact Set.Subset.antisymm a.2 (h ⟨{1, 2, 3}, subset_rfl⟩)
    · rw [h]
      exact x.2
  refine ⟨fun X p => Arche.Lessons.Category.FamilyProducts.noIndex X p,
    ⟨⟨_, (twelve ⟨12, dvd_rfl⟩).mpr rfl⟩, twelve⟩, zero,
    ⟨⟨_, (ten ⟨10, by decide⟩).mpr rfl⟩, ten⟩,
    ⟨⟨_, (whole ⟨{1, 2, 3}, subset_rfl⟩).mpr rfl⟩, whole, fun a h => ?_⟩,
    ⟨fun m a b => ?_, fun m a b => ?_, fun m a b => ?_, fun m a b => ?_⟩, fun {C _ T} hT a => ?_⟩
  · rw [(whole a).mp h, Set.ncard_eq_toFinset_card']
    decide
  · refine (product_iff _ _ a b m).trans ⟨fun h => ?_, fun h => ⟨⟨?_, ?_⟩, fun s ha hb => ?_⟩⟩
    · exact Nat.dvd_antisymm (Nat.dvd_gcd h.1.1 h.1.2)
        (h.2 ⟨Nat.gcd a.1 b.1, (Nat.gcd_dvd_left _ _).trans a.2⟩ (Nat.gcd_dvd_left _ _)
          (Nat.gcd_dvd_right _ _))
    · change m.1 ∣ a.1
      rw [h]
      exact Nat.gcd_dvd_left _ _
    · change m.1 ∣ b.1
      rw [h]
      exact Nat.gcd_dvd_right _ _
    · change s.1 ∣ m.1
      rw [h]
      exact Nat.dvd_gcd ha hb
  · refine (product_iff _ _ a b m).trans ⟨fun h => ?_, ?_⟩
    · exact Nat.dvd_antisymm (Nat.dvd_gcd h.1.1 h.1.2)
        (h.2 (Nat.gcd a b) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · rintro rfl
      exact ⟨⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩, fun s ha hb => Nat.dvd_gcd ha hb⟩
  · refine (product_iff _ _ a b m).trans ⟨fun h => ?_, fun h => ⟨⟨?_, ?_⟩, fun s ha hb => ?_⟩⟩
    · exact le_antisymm (le_min h.1.1 h.1.2)
        (h.2 ⟨min a.1 b.1, le_min a.2.1 b.2.1, (min_le_left _ _).trans a.2.2⟩ (min_le_left _ _)
          (min_le_right _ _))
    · change m.1 ≤ a.1
      rw [h]
      exact min_le_left _ _
    · change m.1 ≤ b.1
      rw [h]
      exact min_le_right _ _
    · change s.1 ≤ m.1
      rw [h]
      exact le_min ha hb
  · refine (product_iff _ _ a b m).trans ⟨fun h => ?_, fun h => ⟨⟨?_, ?_⟩, fun s ha hb => ?_⟩⟩
    · exact Set.Subset.antisymm (Set.subset_inter h.1.1 h.1.2)
        (h.2 ⟨a.1 ∩ b.1, Set.inter_subset_left.trans a.2⟩ Set.inter_subset_left Set.inter_subset_right)
    · change m.1 ⊆ a.1
      rw [h]
      exact Set.inter_subset_left
    · change m.1 ⊆ b.1
      rw [h]
      exact Set.inter_subset_right
    · change s.1 ⊆ m.1
      rw [h]
      exact Set.subset_inter ha hb
  · obtain ⟨t, _⟩ := hT a
    refine ⟨𝟙 a, t, fun S f g => ⟨f, ⟨Category.comp_id f, ?_⟩, fun k hk => ?_⟩⟩
    · exact Arche.Lessons.Category.TerminalObjects.sameInto hT _ _
    · exact (Category.comp_id k).symm.trans hk.1

end Arche.Drills.Items.Brackets
