import Arche.Developments.ThereAndBack.Claim4
import Arche.Developments.ThereAndBack.Claim6
import Arche.Lessons.First.W4Topology.Squeeze
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Drills.Items.ThereAndBack

open CategoryTheory Arche.Lessons.Category.ConcreteCategories
open Arche.Developments.ThereAndBack.Claim1 Arche.Developments.ThereAndBack.Claim2
open Arche.Developments.ThereAndBack.Claim6

universe u

/-!
Certificates for the drills of `library/drills/dev.cat.iso.concrete.there-and-back.yaml`.

`Div n` is the set of divisors of `n`, `dv n d` is the divisor `d` of `n`, and `a ≤ b` in `Div n` means
that `a` divides `b`. Mathlib's `f ≫ g` is the prose `g ∘ f`, first `f` and then `g`. `Obj K` is the
category whose arrows are the allowed maps between sets with structure, and `f.fn` is the map of the
arrow `f`.
-/

/-! ### Round trips -/

/-- The maps of the drill: every element is reached exactly once, and if `a` divides `b`, then the image
of `a` divides the image of `b`. -/
def Keeps {m n : ℕ} (f : Div m → Div n) : Prop :=
  Function.Bijective f ∧ ∀ a b : Div m, a.1 ∣ b.1 → (f a).1 ∣ (f b).1

theorem Keeps.mono {m n : ℕ} {f : Div m → Div n} (h : Keeps f) : Monotone f := fun a b => h.2 a b

theorem six_to_eight : {f : Div 6 → Div 8 | Keeps f} =
    {onSix (dv 8 1) (dv 8 2) (dv 8 4) (dv 8 8), onSix (dv 8 1) (dv 8 4) (dv 8 2) (dv 8 8)} := by
  ext f
  constructor
  · intro h
    exact two_ways eight h.1.1 (least h.mono h.1.2 (by decide) (by decide))
      (greatest h.mono h.1.2 (by decide) (by decide))
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩

theorem eight_to_six (f : Div 8 → Div 6) : ¬ Keeps f := by
  intro h
  have h1 : f (dv 8 1) = dv 6 1 := least h.mono h.1.2 (by decide) (by decide)
  have h8 : f (dv 8 8) = dv 6 6 := greatest h.mono h.1.2 (by decide) (by decide)
  have h24 := h.mono (show dv 8 2 ≤ dv 8 4 by decide)
  have ne : ∀ {a b : Div 8}, a ≠ b → f a ≠ f b := fun k l => k (h.1.1 l)
  have a := ne (show dv 8 2 ≠ dv 8 1 by decide)
  have b := ne (show dv 8 2 ≠ dv 8 8 by decide)
  have c := ne (show dv 8 4 ≠ dv 8 1 by decide)
  have d := ne (show dv 8 4 ≠ dv 8 8 by decide)
  have e := ne (show dv 8 2 ≠ dv 8 4 by decide)
  rw [h1] at a c
  rw [h8] at b d
  revert a b c d e h24
  generalize f (dv 8 2) = x
  generalize f (dv 8 4) = y
  revert x y
  decide

/-- The primes `2, 3, 5` among the divisors of `30`. -/
def p : Fin 3 → Div 30 := ![dv 30 2, dv 30 3, dv 30 5]

/-- A divisor of `30` is known from the primes that divide it. -/
theorem known : ∀ x y : Div 30, (∀ i, p i ≤ x ↔ p i ≤ y) → x = y := by decide

/-- The primes are the divisors other than `1` that only `1` and they themselves divide. -/
theorem prime_iff : ∀ y : Div 30, (y ≠ dv 30 1 ∧ ∀ z ≤ y, z = dv 30 1 ∨ z = y) ↔ ∃ i, y = p i := by
  decide

/-- Exchange the primes in every divisor: the prime `p i` becomes `p (s i)`. -/
def move (s : Equiv.Perm (Fin 3)) (d : Div 30) : Div 30 :=
  ⟨(if 2 ∣ d.1 then (p (s 0)).1 else 1) * (if 3 ∣ d.1 then (p (s 1)).1 else 1) *
    (if 5 ∣ d.1 then (p (s 2)).1 else 1), by revert s d; decide⟩

theorem move_spec : ∀ (s : Equiv.Perm (Fin 3)) (d : Div 30) (i : Fin 3),
    p (s i) ≤ move s d ↔ p i ≤ d := by decide

theorem move_prime : ∀ (s : Equiv.Perm (Fin 3)) (i : Fin 3), move s (p i) = p (s i) := by decide

theorem le_of_primes : ∀ x y : Div 30, (∀ i, p i ≤ x → p i ≤ y) → x ≤ y := by decide

theorem move_keeps (s : Equiv.Perm (Fin 3)) : Keeps (move s) := by
  refine ⟨Finite.injective_iff_bijective.1 fun x y h => known x y fun i => ?_,
    fun a b h => le_of_primes _ _ fun j => ?_⟩
  · rw [← move_spec s x i, h, move_spec]
  · obtain ⟨i, rfl⟩ := s.surjective j
    rw [move_spec, move_spec]
    exact fun k => le_trans k h

/-- Every such map exchanges the primes, and is known from what it does to them. -/
theorem is_move {f : Div 30 → Div 30} (h : Keeps f) : ∃ s, f = move s := by
  have iff : ∀ a b, a ≤ b ↔ f a ≤ f b := fun a b =>
    ⟨h.2 a b, Arche.Developments.ThereAndBack.Claim4.reflects h.1.1 h.2⟩
  have h1 : f (dv 30 1) = dv 30 1 := least h.mono h.1.2 (by decide) (by decide)
  have hp : ∀ i, ∃ j, f (p i) = p j := by
    intro i
    obtain ⟨n1, only⟩ := (prime_iff (p i)).2 ⟨i, rfl⟩
    refine (prime_iff _).1 ⟨fun k => n1 (h.1.1 (k.trans h1.symm)), fun z hz => ?_⟩
    obtain ⟨w, rfl⟩ := h.1.2 z
    rcases only w ((iff _ _).2 hz) with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  choose s hs using hp
  have pinj : Function.Injective p := by decide
  have sinj : Function.Injective s := fun i j k =>
    pinj (h.1.1 ((hs i).trans ((congrArg p k).trans (hs j).symm)))
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 sinj)
  refine ⟨e, funext fun d => known _ _ fun j => ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  have hi : p (e i) = f (p i) := (hs i).symm
  rw [move_spec, hi, ← iff]

theorem move_injective : Function.Injective move := by
  intro s t h
  refine Equiv.ext fun i => (show Function.Injective p by decide) ?_
  rw [← move_prime, ← move_prime, h]

/-- Drill `dev.cat.iso.concrete.there-and-back/three-orders`. There are `2`, `0` and `6` maps. All those
from the divisors of `6` to those of `8` send `1` to `1` and `6` to `8`, and they are the two that send
`2, 3` to `2, 4` or to `4, 2`. From `8` to `6` there is none; `2` divides `4`, and neither of `2` and `3`
divides the other. For `30` every such map fixes `1` and exchanges the primes `2, 3, 5`, and for each of
the ways to exchange them there is exactly one such map. -/
theorem three_orders :
    ({f : Div 6 → Div 8 | Keeps f}.ncard = 2 ∧ {f : Div 8 → Div 6 | Keeps f}.ncard = 0 ∧
      {f : Div 30 → Div 30 | Keeps f}.ncard = 6) ∧
    (∀ f : Div 6 → Div 8, Keeps f ↔ f (dv 6 1) = dv 8 1 ∧ f (dv 6 6) = dv 8 8 ∧
      (f (dv 6 2) = dv 8 2 ∧ f (dv 6 3) = dv 8 4 ∨ f (dv 6 2) = dv 8 4 ∧ f (dv 6 3) = dv 8 2)) ∧
    (2 ∣ 4 ∧ ¬ 2 ∣ 3 ∧ ¬ 3 ∣ 2) ∧
    (∀ f : Div 30 → Div 30, Keeps f → f (dv 30 1) = dv 30 1 ∧
      ∃ s : Equiv.Perm (Fin 3), ∀ i, f (p i) = p (s i)) ∧
    (∀ s : Equiv.Perm (Fin 3), ∃! f : Div 30 → Div 30, Keeps f ∧ ∀ i, f (p i) = p (s i)) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun f => ⟨fun h => ?_, ?_⟩, by decide, fun f h => ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [six_to_eight]
    exact Set.ncard_pair (by decide)
  · rw [Set.ncard_eq_zero]
    exact Set.eq_empty_iff_forall_notMem.2 eight_to_six
  · have : {f : Div 30 → Div 30 | Keeps f} = Set.range move := by
      ext f
      exact ⟨fun h => (is_move h).imp fun _ k => k.symm, fun ⟨s, k⟩ => k ▸ move_keeps s⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ move_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    decide
  · have : f ∈ {f : Div 6 → Div 8 | Keeps f} := h
    rw [six_to_eight] at this
    rcases this with rfl | rfl
    · exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨h1, h6, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    all_goals
      change f ∈ {f : Div 6 → Div 8 | Keeps f}
      rw [six_to_eight, eq_onSix f, h1, h2, h3, h6]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact least h.mono h.1.2 (by decide) (by decide)
  · obtain ⟨s, rfl⟩ := is_move h
    exact ⟨s, move_prime s⟩
  · refine ⟨move s, ⟨move_keeps s, move_prime s⟩, ?_⟩
    rintro f ⟨h, k⟩
    obtain ⟨t, rfl⟩ := is_move h
    refine congrArg move (Equiv.ext fun i => (show Function.Injective p by decide) ?_)
    rw [← move_prime, k]

/-- The category of sets, with all maps. -/
abbrev Sets : Type (u + 1) := Obj (allMaps fun X : Type u => X)

/-- The map from `{0}` to `{0, 1}` with `f(0) = 0`. -/
def fOne : (⟨Fin 1⟩ : Sets) ⟶ ⟨Fin 2⟩ := arrow (fun _ => (0 : Fin 2)) trivial

/-- The only map from `{0, 1}` to `{0}`. -/
def gOne : (⟨Fin 2⟩ : Sets) ⟶ ⟨Fin 1⟩ := arrow (fun _ => (0 : Fin 1)) trivial

theorem one_two : ¬ ∃ h : Fin 1 → Fin 2, Function.Bijective h := by decide

/-- Drill `dev.cat.iso.concrete.there-and-back/one-trip`. In every category, if `g ∘ f = 1_A`, then
option 2 holds, `(f ∘ g) ∘ (f ∘ g) = f ∘ g`. Options 0, 1 and 3 fail for the sets `{0}` and `{0, 1}` and
`f(0) = 0`: there `f ∘ g` sends `1` to `0`, `f` is no isomorphism, the two sets are not isomorphic and
there is no bijection between them. If `f` is an isomorphism, then `g` undoes it on both sides. -/
theorem one_trip :
    (∀ (C : Type*) [Category* C] (A B : C) (f : A ⟶ B) (g : B ⟶ A), f ≫ g = 𝟙 A →
      (g ≫ f) ≫ (g ≫ f) = g ≫ f ∧ (IsIso f → g ≫ f = 𝟙 B)) ∧
    (fOne ≫ gOne = 𝟙 _ ∧ gOne ≫ fOne ≠ 𝟙 _ ∧ ¬ IsIso fOne ∧
      ¬ Nonempty ((⟨Fin 1⟩ : Sets) ≅ ⟨Fin 2⟩)) ∧
    (fOne.fn (0 : Fin 1) = (0 : Fin 2) ∧ (gOne ≫ fOne).fn (1 : Fin 2) = (0 : Fin 2)) ∧
    ¬ ∃ h : Fin 1 → Fin 2, Function.Bijective h := by
  have no : ¬ Nonempty ((⟨Fin 1⟩ : Sets) ≅ ⟨Fin 2⟩) := by
    rintro ⟨e⟩
    exact one_two ⟨e.hom.fn, bijective e.hom inferInstance⟩
  refine ⟨fun C _ A B f g h => ⟨?_, fun _ => ?_⟩, ⟨?_, fun h => ?_, fun h => no ⟨asIso fOne⟩, no⟩,
    ⟨rfl, rfl⟩, one_two⟩
  · calc (g ≫ f) ≫ (g ≫ f) = g ≫ (f ≫ g) ≫ f := by simp only [Category.assoc]
      _ = g ≫ f := by rw [h, Category.id_comp]
  · rw [← IsIso.inv_eq_of_hom_inv_id h, IsIso.inv_hom_id]
  · exact Arrow.eq fun x => Subsingleton.elim (α := Fin 1) _ _
  · have := congrFun (congrArg Arrow.fn h) (1 : Fin 2)
    exact absurd (show (0 : Fin 2) = 1 from this) (by decide)

/-! ### How many ways to undo? -/

section Inverses

variable {A B : Type*}

/-- A left inverse of a one-to-one map is forced on the images, and free everywhere else. -/
noncomputable def leftInverses (f : A → B) (hf : Function.Injective f) :
    {l : B → A // ∀ a, l (f a) = a} ≃ (((Set.range f)ᶜ : Set B) → A) where
  toFun l b := l.1 b
  invFun k := ⟨fun b => by
      classical exact if h : b ∈ Set.range f then h.choose else k ⟨b, h⟩, fun a => by
      have h : f a ∈ Set.range f := ⟨a, rfl⟩
      simp only [dite_eq_left h]
      exact hf h.choose_spec⟩
  left_inv l := by
    refine Subtype.ext (funext fun b => ?_)
    by_cases h : b ∈ Set.range f
    · simp only [dite_eq_left h]
      conv_rhs => rw [← h.choose_spec, l.2]
    · simp only [dite_eq_right h]
  right_inv k := by
    funext b
    exact dite_eq_right b.2

/-- A right inverse chooses for each `b` one of the elements that `f` sends there. -/
def rightInverses (f : A → B) : {r : B → A // ∀ b, f (r b) = b} ≃ ∀ b, {a : A // f a = b} where
  toFun r b := ⟨r.1 b, r.2 b⟩
  invFun k := ⟨fun b => (k b).1, fun b => (k b).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Inverses

/-- Drill `dev.cat.iso.concrete.there-and-back/count-inverses`. A one-to-one map from a set with `2` to a
set with `4` elements has `4` left inverses: two elements are not images, and there are `2 ^ 2` maps from
these two to `A`. If `A` has `5` elements, `B` consists of `b₁` and `b₂`, and `f` sends two elements to
`b₁` and three to `b₂`, then `f` has `6 = 2 · 3` right inverses and no left inverse. There are such maps. -/
theorem count_inverses :
    (∀ (A B : Type*) (f : A → B), Nat.card A = 2 → Nat.card B = 4 → Function.Injective f →
      Nat.card {l : B → A // ∀ a, l (f a) = a} = 4 ∧ (Set.range f)ᶜ.ncard = 2) ∧
    (∀ (A B : Type*) (f : A → B) (b₁ b₂ : B), Nat.card A = 5 → Nat.card B = 2 → b₁ ≠ b₂ →
      Nat.card {a // f a = b₁} = 2 → Nat.card {a // f a = b₂} = 3 →
      Nat.card {r : B → A // ∀ b, f (r b) = b} = 6 ∧
      Nat.card {l : B → A // ∀ a, l (f a) = a} = 0) ∧
    (∃ f : Fin 2 → Fin 4, Function.Injective f) ∧
    (∃ f : Fin 5 → Fin 2, Nat.card {a // f a = 0} = 2 ∧ Nat.card {a // f a = 1} = 3) := by
  refine ⟨fun A B f hA hB hf => ?_, fun A B f b₁ b₂ _ hB hb h1 h2 => ⟨?_, ?_⟩, ?_, ?_⟩
  · have : Finite B := Nat.finite_of_card_ne_zero (by omega)
    have c : (Set.range f)ᶜ.ncard = 2 := by
      have := Set.ncard_add_ncard_compl (Set.range f)
      rw [Set.ncard_range_of_injective hf, hA, hB] at this
      omega
    refine ⟨?_, c⟩
    rw [Nat.card_congr (leftInverses f hf), Nat.card_fun, hA, Nat.card_coe_set_eq, c]
    rfl
  · have : Finite B := Nat.finite_of_card_ne_zero (by omega)
    classical
    have : Fintype B := Fintype.ofFinite B
    have all : (Finset.univ : Finset B) = {b₁, b₂} := by
      symm
      rw [← Finset.card_eq_iff_eq_univ, Finset.card_pair hb, ← Nat.card_eq_fintype_card, hB]
    rw [Nat.card_congr (rightInverses f), Nat.card_pi, all, Finset.prod_pair hb, h1, h2]
    rfl
  · have : IsEmpty {l : B → A // ∀ a, l (f a) = a} := by
      refine ⟨fun l => ?_⟩
      have : Subsingleton {a // f a = b₁} :=
        ⟨fun x y => Subtype.ext (by rw [← l.2 x.1, ← l.2 y.1, x.2, y.2])⟩
      have := Finite.card_le_one_iff_subsingleton.2 this
      omega
    exact Nat.card_of_isEmpty
  · exact ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  · refine ⟨![0, 0, 1, 1, 1], ?_, ?_⟩ <;> rw [Nat.card_eq_fintype_card] <;> decide

/-- A left inverse and a right inverse of the same arrow are equal. -/
theorem agree {C : Type*} [Category* C] {A B : C} {f : A ⟶ B} {l r : B ⟶ A} (hl : f ≫ l = 𝟙 A)
    (hr : r ≫ f = 𝟙 B) : l = r := by
  rw [← Category.id_comp l, ← hr, Category.assoc, hl, Category.comp_id]

/-- The map from `{0, 1}` to `{0, 1, 2}` with `f(0) = 0` and `f(1) = 1`. -/
def fTwo : (⟨Fin 2⟩ : Sets) ⟶ ⟨Fin 3⟩ := arrow (![0, 1] : Fin 2 → Fin 3) trivial

/-- The map back that sends `2` to `t`. -/
def backTwo (t : Fin 2) : (⟨Fin 3⟩ : Sets) ⟶ ⟨Fin 2⟩ := arrow (![0, 1, t] : Fin 3 → Fin 2) trivial

/-- Drill `dev.cat.iso.concrete.there-and-back/two-left-inverses`. Let `l ∘ f = 1_A` and `k ∘ f = 1_A`, in
any category. Line 0 holds, line 2 follows from line 1, and line 3 holds. Line 1 does not follow, and
neither does the claim: for the sets `{0, 1}` and `{0, 1, 2}` the maps `l` and `k` that send `2` to `0`
and to `1` both undo `f`, `f ∘ k` is not `1_B`, and `l ≠ k`. If `f` also has a right inverse `r`, then
`l = r = k`. -/
theorem two_left_inverses :
    (∀ (C : Type*) [Category* C] (A B : C) (f : A ⟶ B) (l k : B ⟶ A), f ≫ l = 𝟙 A → f ≫ k = 𝟙 A →
      l = 𝟙 B ≫ l ∧
      (𝟙 B = k ≫ f → l = (k ≫ f) ≫ l ∧ (k ≫ f) ≫ l = k ≫ (f ≫ l)) ∧
      (k ≫ (f ≫ l) = k ≫ 𝟙 A ∧ k ≫ 𝟙 A = k) ∧
      (∀ r : B ⟶ A, r ≫ f = 𝟙 B → l = r ∧ r = k)) ∧
    (fTwo ≫ backTwo 0 = 𝟙 _ ∧ fTwo ≫ backTwo 1 = 𝟙 _ ∧
      (∀ t, 𝟙 _ ≠ backTwo t ≫ fTwo) ∧ backTwo 0 ≠ backTwo 1) := by
  refine ⟨fun C _ A B f l k hl hk => ⟨(Category.id_comp l).symm, fun h => ⟨?_, Category.assoc _ _ _⟩,
    ⟨by rw [hl], Category.comp_id k⟩, fun r hr => ⟨agree hl hr, (agree hk hr).symm⟩⟩,
    Arrow.eq (show ∀ x : Fin 2, _ by decide), Arrow.eq (show ∀ x : Fin 2, _ by decide),
    fun t h => ?_, fun h => ?_⟩
  · rw [← h, Category.id_comp]
  · have : (2 : Fin 3) = (![0, 1] : Fin 2 → Fin 3) t := congrFun (congrArg Arrow.fn h) (2 : Fin 3)
    clear h; revert t; decide
  · have : (0 : Fin 2) = 1 := congrFun (congrArg Arrow.fn h) (2 : Fin 3)
    exact absurd this (by decide)

/-! ### Is the way back allowed? -/

/-- A group. -/
structure GroupOb where
  T : Type u
  [str : Group T]
attribute [instance] GroupOb.str

/-- An ordered set. -/
structure OrderOb where
  T : Type u
  [str : PartialOrder T]
attribute [instance] OrderOb.str

/-- A set with an associative product and an identity. -/
structure MonoidOb where
  T : Type u
  [str : Monoid T]
attribute [instance] MonoidOb.str

/-- Groups, with homomorphisms. -/
theorem groups : IsConcrete GroupOb.T.{u} fun _ _ f => ∀ x y, f (x * y) = f x * f y :=
  ⟨fun _ _ _ => rfl, fun _ _ _ f g hf hg x y => by simp only [Function.comp, hf, hg]⟩

/-- Ordered sets, with the maps such that `x ≤ y` implies `f(x) ≤ f(y)`. -/
theorem orders : IsConcrete OrderOb.T.{u} fun _ _ f => ∀ x y, x ≤ y → f x ≤ f y :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ _ hf hg _ _ h => hg _ _ (hf _ _ h)⟩

/-- Sets of real numbers, with the maps such that `|f(x) - f(y)| ≤ |x - y|`. -/
theorem shrinking : IsConcrete (fun S : Set ℝ => (S : Type))
    fun _ _ f => ∀ x y, |(f x : ℝ) - f y| ≤ |(x : ℝ) - y| :=
  ⟨fun _ _ _ => le_rfl, fun _ _ _ _ _ hf hg _ _ => (hg _ _).trans (hf _ _)⟩

/-- Monoids, with the maps such that `f(xy) = f(x)f(y)` and `f(e) = e`. -/
theorem monoids : IsConcrete MonoidOb.T.{u}
    fun _ _ f => (∀ x y, f (x * y) = f x * f y) ∧ f 1 = 1 :=
  ⟨fun _ => ⟨fun _ _ => rfl, rfl⟩, fun _ _ _ f g hf hg =>
    ⟨fun x y => by simp only [Function.comp, hf.1, hg.1], by simp only [Function.comp, hf.2, hg.2]⟩⟩

/-- The set of all real numbers, as an object. -/
def line : Obj shrinking := ⟨Set.univ⟩

/-- The map `x ↦ x/2` on the real numbers. -/
noncomputable def half : line ⟶ line :=
  arrow (fun x => ⟨1 / 2 * x.1, trivial⟩) fun x y => by
    change |1 / 2 * x.1 - 1 / 2 * y.1| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (x.1 - y.1)]

/-- Drill `dev.cat.iso.concrete.there-and-back/which-categories`. Options 0, 1 and 4: for sets, groups and
monoids an arrow is an isomorphism exactly when it is a bijection. Option 2: the map
`1, 2, 3, 6 ↦ 1, 2, 4, 8` between the divisors of `6` and of `8` is a bijection and an arrow, but no
isomorphism; it sends `2` and `3`, which are not comparable, to `2` and `4`, which are. Option 3:
`x ↦ x/2` on the real numbers is a bijection and an arrow, but no isomorphism, and its inverse doubles
all distances. -/
theorem which_categories :
    ((∀ (A B : Sets.{u}) (f : A ⟶ B), IsIso f ↔ Function.Bijective f.fn) ∧
      (∀ (A B : Obj groups.{u}) (f : A ⟶ B), IsIso f ↔ Function.Bijective f.fn) ∧
      (∃ (A B : Obj orders.{0}) (f : A ⟶ B), Function.Bijective f.fn ∧ ¬ IsIso f) ∧
      (∃ (A B : Obj shrinking) (f : A ⟶ B), Function.Bijective f.fn ∧ ¬ IsIso f) ∧
      (∀ (A B : Obj monoids.{u}) (f : A ⟶ B), IsIso f ↔ Function.Bijective f.fn)) ∧
    ((¬ dv 6 2 ≤ dv 6 3 ∧ ¬ dv 6 3 ≤ dv 6 2) ∧ toEight (dv 6 2) ≤ toEight (dv 6 3)) ∧
    (Function.Bijective half.fn ∧ ∀ g : line.ob → line.ob, Function.LeftInverse g half.fn →
      Function.RightInverse g half.fn → ∀ x y, |(g x : ℝ) - g y| = 2 * |(x : ℝ) - y|) := by
  have hb : Function.Bijective half.fn := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨2 * x.1, trivial⟩, fun x => ?_, fun x => ?_⟩
    · exact Subtype.ext (show 2 * (1 / 2 * x.1) = x.1 by ring)
    · exact Subtype.ext (show 1 / 2 * (2 * x.1) = x.1 by ring)
  have hg : ∀ g : line.ob → line.ob, Function.RightInverse g half.fn →
      ∀ x y, |(g x : ℝ) - g y| = 2 * |(x : ℝ) - y| := by
    intro g h x y
    have hx : 1 / 2 * (g x : ℝ) = x := congrArg Subtype.val (h x)
    have hy : 1 / 2 * (g y : ℝ) = y := congrArg Subtype.val (h y)
    rw [← hx, ← hy, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  refine ⟨⟨fun A B f => isIso_iff_bijective f fun _ _ _ => trivial,
    fun A B f => isIso_iff_bijective f fun g h1 h2 x y => ?_, ?_, ?_,
    fun A B f => isIso_iff_bijective f fun g h1 h2 => ⟨fun x y => ?_, ?_⟩⟩, by decide,
    hb, fun g _ => hg g⟩
  · exact h1.injective (by rw [h2, f.adm, h2, h2])
  · refine ⟨⟨⟨Div 6⟩⟩, ⟨⟨Div 8⟩⟩, arrow toEight fun _ _ h => toEight_monotone h, toEight_bijective,
      fun h => ?_⟩
    obtain ⟨g, h1, _, ad⟩ := (isIso_iff _).1 h
    exact no_way_back g h1 fun a b k => ad a b k
  · refine ⟨line, line, half, hb, fun h => ?_⟩
    obtain ⟨g, _, h2, ad⟩ := (isIso_iff _).1 h
    have a := ad ⟨1, trivial⟩ ⟨0, trivial⟩
    rw [hg g h2] at a
    norm_num at a
  · exact h1.injective (by rw [h2, f.adm.1, h2, h2])
  · exact h1.injective (by rw [h2, f.adm.2])

/-- Drill `dev.cat.iso.concrete.there-and-back/order-proof`. Lines 0, 1 and 2 hold for all ordered sets,
all such bijections and their inverses. Line 3 does not follow: for `1, 2, 3, 6 ↦ 1, 2, 4, 8` between the
divisors of `6` and of `8` one has `2 ≤ 4`, but the elements `2` and `3` that go there are not `2 ≤ 3`. -/
theorem order_proof :
    (∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q] (f : P → Q) (g : Q → P),
      Function.LeftInverse g f → Function.RightInverse g f → (∀ x y, x ≤ y → f x ≤ f y) →
      ∀ u v, u ≤ v → ∃ x y, x = g u ∧ y = g v ∧ (f x = u ∧ f y = v) ∧ f x ≤ f y) ∧
    (Function.LeftInverse fromEight toEight ∧ Function.RightInverse fromEight toEight ∧
      (∀ x y, x ≤ y → toEight x ≤ toEight y) ∧ dv 8 2 ≤ dv 8 4 ∧
      fromEight (dv 8 2) = dv 6 2 ∧ fromEight (dv 8 4) = dv 6 3 ∧
      toEight (dv 6 2) ≤ toEight (dv 6 3) ∧ ¬ dv 6 2 ≤ dv 6 3) ∧
    (2 ∣ 4 ∧ ¬ 2 ∣ 3) := by
  refine ⟨fun P Q _ _ f g _ h2 _ u v h => ⟨g u, g v, rfl, rfl, ⟨h2 u, h2 v⟩, ?_⟩,
    ⟨back.1, back.2, fun _ _ h => toEight_monotone h, by decide⟩, by decide⟩
  rw [h2, h2]
  exact h

/-! ### The same, for whom? -/

/-- Sets of real numbers, with the continuous maps. -/
theorem continuousMaps : IsConcrete (fun S : Set ℝ => (S : Type)) fun _ _ f => Continuous f :=
  ⟨fun _ => continuous_id, fun _ _ _ _ _ hf hg => hg.comp hf⟩

/-- Sets of real numbers, with the maps such that `f(x) ≤ f(y)` whenever `x ≤ y`. -/
theorem increasing : IsConcrete (fun S : Set ℝ => (S : Type)) fun _ _ f => ∀ x y, x ≤ y → f x ≤ f y :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ _ hf hg _ _ h => hg _ _ (hf _ _ h)⟩

/-- All real numbers. -/
abbrev L : Set ℝ := Set.univ

/-- The real numbers between `-1` and `1`, without the ends. -/
abbrev J : Set ℝ := Set.Ioo (-1) 1

open Arche.Lessons.First.W4Topology in
/-- `h(x) = x / (1 + |x|)`. -/
noncomputable def h (x : L) : J := ⟨x.1 / (1 + |x.1|), Squeeze.h_mem x.1⟩

/-- `y ↦ y / (1 - |y|)`. -/
noncomputable def hBack (y : J) : L := ⟨y.1 / (1 - |y.1|), trivial⟩

section
open Arche.Lessons.First.W4Topology

theorem h_left : Function.LeftInverse hBack h := fun x => Subtype.ext (Squeeze.g_h x.1)
theorem h_right : Function.RightInverse hBack h := fun y => Subtype.ext (Squeeze.h_g y.2)

theorem h_continuous : Continuous h :=
  (Squeeze.continuous_h.comp continuous_subtypeVal).subtype_mk _

theorem hBack_continuous : Continuous hBack :=
  (continuousOn_iff_continuous_domRestrict.1 Squeeze.continuousOn_g).subtype_mk _

theorem h_mono (x y : L) (hxy : x ≤ y) : h x ≤ h y := by
  have hxy : x.1 ≤ y.1 := hxy
  change x.1 / (1 + |x.1|) ≤ y.1 / (1 + |y.1|)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases abs_cases x.1 with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases y.1 with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rw [a, b] <;> nlinarith

theorem hBack_mono (x y : J) (hxy : x ≤ y) : hBack x ≤ hBack y := by
  have hxy : x.1 ≤ y.1 := hxy
  change x.1 / (1 - |x.1|) ≤ y.1 / (1 - |y.1|)
  rw [div_le_div_iff₀ (Squeeze.den_pos' x.2) (Squeeze.den_pos' y.2)]
  rcases abs_cases x.1 with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases y.1 with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rw [a, b] <;> nlinarith [x.2.1, y.2.2]

end

/-- In the last category an isomorphism keeps all distances. -/
theorem keeps_distances {A B : Obj shrinking} (e : A ≅ B) (x y : A.ob) :
    |(e.hom.fn x : ℝ) - e.hom.fn y| = |(x : ℝ) - y| := by
  have b := ((undo_iff e.hom e.inv).1 ⟨e.hom_inv_id, e.inv_hom_id⟩).1
  refine le_antisymm (e.hom.adm x y) ?_
  have := e.inv.adm (e.hom.fn x) (e.hom.fn y)
  rwa [b, b] at this

/-- Drill `dev.cat.iso.concrete.there-and-back/line-and-interval`. The line `L` and the interval `J` are
isomorphic for all maps, for the continuous maps and for the maps that keep the order (options 0, 1, 2),
and not for the maps that make no distance larger (option 3). The map `h(x) = x / (1 + |x|)` and
`y ↦ y / (1 - |y|)` undo each other, both are continuous and both keep the order. In the last category
every isomorphism keeps all distances, and there are points of `L`, but none of `J`, at the distance `5`. -/
theorem line_and_interval :
    (Nonempty ((⟨L⟩ : Obj (allMaps fun S : Set ℝ => (S : Type))) ≅ ⟨J⟩) ∧
      Nonempty ((⟨L⟩ : Obj continuousMaps) ≅ ⟨J⟩) ∧
      Nonempty ((⟨L⟩ : Obj increasing) ≅ ⟨J⟩) ∧
      ¬ Nonempty ((⟨L⟩ : Obj shrinking) ≅ ⟨J⟩)) ∧
    ((∀ x, (h x : ℝ) = x / (1 + |(x : ℝ)|)) ∧ (∀ y, (hBack y : ℝ) = y / (1 - |(y : ℝ)|)) ∧
      Function.LeftInverse hBack h ∧ Function.RightInverse hBack h ∧
      Continuous h ∧ Continuous hBack ∧
      (∀ x y, x ≤ y → h x ≤ h y) ∧ ∀ x y, x ≤ y → hBack x ≤ hBack y) ∧
    (∀ (A B : Obj shrinking) (e : A ≅ B) (x y : A.ob),
      |(e.hom.fn x : ℝ) - e.hom.fn y| = |(x : ℝ) - y|) ∧
    (∃ x y : L, |(x : ℝ) - y| = 5) ∧ ¬ ∃ x y : J, |(x : ℝ) - y| = 5 := by
  have five : ∃ x y : L, |(x : ℝ) - y| = 5 := ⟨⟨5, trivial⟩, ⟨0, trivial⟩, by norm_num⟩
  have none : ¬ ∃ x y : J, |(x : ℝ) - y| = 5 := by
    rintro ⟨x, y, hxy⟩
    have : |(x : ℝ) - y| < 5 := abs_lt.2 ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
    exact this.ne hxy
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun _ => rfl, fun _ => rfl, h_left, h_right, h_continuous,
    hBack_continuous, h_mono, hBack_mono⟩, fun A B e => keeps_distances e, five, none⟩
  · exact (isomorphic_iff _ _).2 ⟨h, hBack, trivial, trivial, h_left, h_right⟩
  · exact (isomorphic_iff _ _).2 ⟨h, hBack, h_continuous, hBack_continuous, h_left, h_right⟩
  · exact (isomorphic_iff _ _).2 ⟨h, hBack, h_mono, hBack_mono, h_left, h_right⟩
  · rintro ⟨e⟩
    obtain ⟨x, y, hxy⟩ := five
    exact none ⟨e.hom.fn x, e.hom.fn y, (keeps_distances e x y).trans hxy⟩

/-- The number of digits of an integer in the usual notation, without the minus sign. `0` has one. -/
def digits (a : ℤ) : ℕ := (Nat.toDigits 10 a.natAbs).length

/-- One digit have the integers from `-9` to `9`. -/
theorem digits_eq_one (a : ℤ) : digits a = 1 ↔ a ∈ Set.Icc (-9 : ℤ) 9 := by
  have h1 : 0 < digits a := Nat.length_toDigits_pos
  have h2 : digits a ≤ 1 ↔ a.natAbs < 10 ^ 1 := Nat.length_toDigits_le_iff (by decide) one_pos
  rw [Set.mem_Icc]
  omega

instance : Std.Refl fun a b : ℤ => digits a ≤ digits b := ⟨fun _ => le_rfl⟩
instance : IsTrans ℤ fun a b : ℤ => digits a ≤ digits b := ⟨fun _ _ _ => le_trans⟩

/-- Drill `dev.cat.iso.concrete.there-and-back/how-many-the-same`. The category `Thin r` has one arrow
from `a` to `b` if `r a b`, and no others. The numbers of integers isomorphic to `6` are `2` for
divisibility, `1` for `≤`, and `19` for "`a` has at most as many digits as `b`". For all integers `a` and
`b`: they are isomorphic for divisibility exactly when `b = a` or `b = -a`, for `≤` exactly when `a = b`,
and in the last case exactly when they have equally many digits. The integers with one digit are those
from `-9` to `9`. -/
theorem how_many_the_same :
    ({b : ℤ | Nonempty ((⟨6⟩ : Thin fun a b : ℤ => a ∣ b) ≅ ⟨b⟩)}.ncard = 2 ∧
      {b : ℤ | Nonempty ((⟨6⟩ : Thin fun a b : ℤ => a ≤ b) ≅ ⟨b⟩)}.ncard = 1 ∧
      {b : ℤ | Nonempty ((⟨6⟩ : Thin fun a b : ℤ => digits a ≤ digits b) ≅ ⟨b⟩)}.ncard = 19) ∧
    (∀ a b : ℤ, Nonempty ((⟨a⟩ : Thin fun a b : ℤ => a ∣ b) ≅ ⟨b⟩) ↔ b = a ∨ b = -a) ∧
    (∀ a b : ℤ, Nonempty ((⟨a⟩ : Thin fun a b : ℤ => a ≤ b) ≅ ⟨b⟩) ↔ a = b) ∧
    (∀ a b : ℤ, Nonempty ((⟨a⟩ : Thin fun a b : ℤ => digits a ≤ digits b) ≅ ⟨b⟩) ↔
      digits a = digits b) ∧
    ∀ a : ℤ, digits a = 1 ↔ -9 ≤ a ∧ a ≤ 9 := by
  have h1 : ∀ a b : ℤ, Nonempty ((⟨a⟩ : Thin fun a b : ℤ => a ∣ b) ≅ ⟨b⟩) ↔ b = a ∨ b = -a :=
    fun a b => (thin_iff _ _ _).trans (dvd_iff a b)
  have h2 : ∀ a b : ℤ, Nonempty ((⟨a⟩ : Thin fun a b : ℤ => a ≤ b) ≅ ⟨b⟩) ↔ a = b :=
    fun a b => (thin_iff _ _ _).trans le_antisymm_iff.symm
  have h3 : ∀ a b : ℤ, Nonempty ((⟨a⟩ : Thin fun a b : ℤ => digits a ≤ digits b) ≅ ⟨b⟩) ↔
      digits a = digits b := fun a b => (thin_iff _ _ _).trans le_antisymm_iff.symm
  refine ⟨⟨?_, ?_, ?_⟩, h1, h2, h3, digits_eq_one⟩
  · simp only [h1]
    exact Set.ncard_pair (by decide)
  · simp only [h2]
    exact (congrArg Set.ncard (Set.ext fun b => eq_comm)).trans (Set.ncard_singleton (6 : ℤ))
  · have six : digits 6 = 1 := (digits_eq_one 6).2 (by decide)
    have : {b : ℤ | digits 6 = digits b} = ((Finset.Icc (-9 : ℤ) 9 : Finset ℤ) : Set ℤ) := by
      ext b
      rw [Set.mem_ofPred_eq, six, eq_comm, digits_eq_one, Finset.coe_Icc]
    simp only [h3]
    rw [this, Set.ncard_coe_finset]
    rfl

end Arche.Drills.Items.ThereAndBack
