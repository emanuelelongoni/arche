import Arche.Lessons.Category.PairCodes
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Injective, surjective, bijective and pair, read on all generalised elements, and an epic arrow that is
not surjective on them. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.Dictionary

open CategoryTheory

universe u v

section General

variable {C : Type u} [Category.{v} C] {X Y : C}

/-- `f_S : s ↦ f ∘ s`, from the arrows `S → X` to the arrows `S → Y`. -/
def look (f : X ⟶ Y) (S : C) : (S ⟶ X) → (S ⟶ Y) := fun s => s ≫ f

/-- Step 1. All `f_S` are injective if and only if `f` is monic. Both say the same. -/
theorem injective_iff (f : X ⟶ Y) : (∀ S, Function.Injective (look f S)) ↔ Mono f :=
  ⟨fun inj => ⟨fun {S} _ _ same => inj S same⟩, fun mono _ s t same => mono.right_cancellation s t same⟩

/-- Step 2. All `f_S` are surjective if and only if `f` has a section. -/
theorem surjective_iff (f : X ⟶ Y) :
    (∀ S, Function.Surjective (look f S)) ↔ ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y := by
  constructor
  · intro onto
    exact onto Y (𝟙 Y)
  · rintro ⟨r, hr⟩ S t
    refine ⟨t ≫ r, ?_⟩
    change (t ≫ r) ≫ f = t
    rw [Category.assoc, hr, Category.comp_id]

/-- Step 3. All `f_S` are bijective if and only if `f` is an isomorphism. -/
theorem bijective_iff (f : X ⟶ Y) : (∀ S, Function.Bijective (look f S)) ↔ IsIso f := by
  constructor
  · intro bij
    have mono : Mono f := (injective_iff f).1 fun S => (bij S).1
    obtain ⟨r, hr⟩ := (surjective_iff f).1 fun S => (bij S).2
    have same : (f ≫ r) ≫ f = 𝟙 X ≫ f := by
      rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
    exact ⟨r, mono.right_cancellation _ _ same, hr⟩
  · intro iso S
    refine Function.bijective_iff_has_inverse.2 ⟨fun t => t ≫ inv f, fun s => ?_, fun t => ?_⟩
    · change (s ≫ f) ≫ inv f = s
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · change (t ≫ inv f) ≫ f = t
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Step 4. The condition in (d) is the definition of a product: for all `a : S → X` and `b : S → Y`
there is exactly one `s : S → Z` with `p ∘ s = a` and `q ∘ s = b`. -/
theorem product_iff {Z : C} (p : Z ⟶ X) (q : Z ⟶ Y) :
    PairCodes.Binary p q ↔
      ∀ S : C, Function.Bijective fun s : S ⟶ Z => ((s ≫ p, s ≫ q) : (S ⟶ X) × (S ⟶ Y)) := by
  refine forall_congr' fun S => ?_
  rw [Function.bijective_iff_existsUnique, Prod.forall]
  exact forall_congr' fun a => forall_congr' fun b => existsUnique_congr fun s => Prod.mk_inj.symm

/-- **`cat.looks.dictionary.proof`.** Let `f_S` be the map `s ↦ f ∘ s` on the arrows from `S`.
(a) All `f_S` are injective if and only if `f` is monic. (b) All are surjective if and only if `f` has
a section. (c) All are bijective if and only if `f` is an isomorphism. (d) `(Z, p, q)` is a product of
`X` and `Y` if and only if for every `S` the map `s ↦ (p ∘ s, q ∘ s)` is bijective. -/
theorem dictionary (X Y : C) :
    (∀ f : X ⟶ Y,
      ((∀ S, Function.Injective (look f S)) ↔ Mono f) ∧
      ((∀ S, Function.Surjective (look f S)) ↔ ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y) ∧
      ((∀ S, Function.Bijective (look f S)) ↔ IsIso f)) ∧
    ∀ (Z : C) (p : Z ⟶ X) (q : Z ⟶ Y), PairCodes.Binary p q ↔
      ∀ S : C, Function.Bijective fun s : S ⟶ Z => ((s ≫ p, s ≫ q) : (S ⟶ X) × (S ⟶ Y)) :=
  ⟨fun f => ⟨injective_iff f, surjective_iff f, bijective_iff f⟩, fun _ => product_iff⟩

/-- Remark. An arrow that is surjective on all generalised elements has a section, and so is epic. -/
theorem epic_of_surjective (f : X ⟶ Y) (onto : ∀ S, Function.Surjective (look f S)) : Epi f := by
  obtain ⟨r, hr⟩ := (surjective_iff f).1 onto
  refine ⟨fun a b same => ?_⟩
  calc a = (r ≫ f) ≫ a := by rw [hr, Category.id_comp]
    _ = (r ≫ f) ≫ b := by rw [Category.assoc, same, Category.assoc]
    _ = b := by rw [hr, Category.id_comp]

end General

/-! ### An epic arrow that is not surjective on generalised elements -/

/-- The group of integers, as an object of the category of groups. -/
abbrev Z : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)

/-- The group `ℤ/2`. -/
abbrev Z2 : GrpCat.{0} := GrpCat.of (Multiplicative (ZMod 2))

/-- `f : ℤ → ℤ/2` sends each integer to its class. -/
def f : Z ⟶ Z2 := GrpCat.ofHom (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))

/-- Step 1. `f` is surjective. -/
theorem f_surjective : Function.Surjective f := by
  intro y
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := 2) (Multiplicative.toAdd (α := ZMod 2) y)
  exact ⟨Multiplicative.ofAdd n, congrArg Multiplicative.ofAdd hn⟩

/-- Step 1. `f` is epic, because it is surjective: two arrows that agree after `f` agree on each
element `f(n)`. -/
theorem f_epic : Epi f := by
  refine ⟨fun a b same => ?_⟩
  ext y
  obtain ⟨n, rfl⟩ := f_surjective y
  exact congrArg (fun g => g n) same

/-- Step 2, first half. A homomorphism `ℤ/2 → ℤ` is trivial, because an element of `ℤ/2` has at most
the order `2`, and `0` is the only integer of finite order. -/
theorem trivial_back (s : Multiplicative (ZMod 2) →* Multiplicative ℤ)
    (y : Multiplicative (ZMod 2)) : s y = 1 := by
  have order : y ^ 2 = 1 := by
    revert y
    decide
  have finite : (s y) ^ 2 = 1 := by rw [← map_pow, order, map_one]
  have twice : 2 • Multiplicative.toAdd (s y) = 0 := congrArg Multiplicative.toAdd finite
  have zero : Multiplicative.toAdd (s y) = 0 := by simpa using twice
  exact congrArg Multiplicative.ofAdd zero

/-- Step 2, second half. The identity of `ℤ/2` is not `f ∘ s`, because `f ∘ s` is trivial. -/
theorem no_section (s : Z2 ⟶ Z) : s ≫ f ≠ 𝟙 Z2 := by
  intro same
  let y : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have value : f.hom (s.hom y) = y := congrArg (fun g : Z2 ⟶ Z2 => g.hom y) same
  have trivial : f.hom (s.hom y) = (1 : Multiplicative (ZMod 2)) :=
    (congrArg f.hom (trivial_back s.hom y)).trans (map_one f.hom)
  exact absurd (value.symm.trans trivial) (by decide)

/-- **`cat.looks.false-epic.witness`.** In the category of groups `f : ℤ → ℤ/2` is epic, but the
identity of `ℤ/2` is not `f ∘ s` for any `s : ℤ/2 → ℤ`. So the claim that an arrow is epic if and only
if every arrow into its target comes from an arrow into its source is false. Remarks: the condition
does imply epic, in every category; and the identity of `ℤ/2`, composed with `ℤ → ℤ/2`, is
`f ∘ 1_ℤ`. -/
theorem false_epic :
    (Epi f ∧ ∀ s : Z2 ⟶ Z, s ≫ f ≠ 𝟙 Z2) ∧
    (¬ ∀ (C : Type 1) [Category.{0} C] (X Y : C) (g : X ⟶ Y),
      Epi g ↔ ∀ (S : C) (t : S ⟶ Y), ∃ s : S ⟶ X, s ≫ g = t) ∧
    (∀ (C : Type u) [Category.{v} C] (X Y : C) (g : X ⟶ Y),
      (∀ (S : C) (t : S ⟶ Y), ∃ s : S ⟶ X, s ≫ g = t) → Epi g) ∧
    f ≫ 𝟙 Z2 = 𝟙 Z ≫ f := by
  refine ⟨⟨f_epic, no_section⟩, fun claim => ?_, fun _ _ _ _ g => epic_of_surjective g, ?_⟩
  · obtain ⟨s, hs⟩ := (claim GrpCat.{0} Z Z2 f).1 f_epic Z2 (𝟙 Z2)
    exact no_section s hs
  · rw [Category.comp_id, Category.id_comp]

end Arche.Lessons.Next.N6Looks.Dictionary
