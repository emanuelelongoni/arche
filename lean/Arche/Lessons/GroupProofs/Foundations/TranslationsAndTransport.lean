import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Translations are bijections; transport of structure

Translations of a group by an explicit inverse map and, in a finite group, by counting; and the
group structure that a bijection carries from a group to a set.
-/

namespace Arche.Lessons.GroupProofs.Foundations.TranslationsAndTransport

/-! ### Translations -/

/-- Atom `grp.foundations.translations-are-bijections.proof-write-down-the-inverse-map`.
Translation by `a⁻¹` is a two-sided inverse of translation by `a`, on the left and on the right, and
a map with a two-sided inverse is a bijection. -/
theorem translations_by_inverse_map {G : Type*} [Group G] (a : G) :
    (Function.Bijective (fun x : G => a * x) ∧
      Function.LeftInverse (fun x : G => a⁻¹ * x) (fun x => a * x) ∧
      Function.RightInverse (fun x : G => a⁻¹ * x) (fun x => a * x)) ∧
    (Function.Bijective (fun x : G => x * a) ∧
      Function.LeftInverse (fun x : G => x * a⁻¹) (fun x => x * a) ∧
      Function.RightInverse (fun x : G => x * a⁻¹) (fun x => x * a)) := by
  have l1 : Function.LeftInverse (fun x : G => a⁻¹ * x) (fun x => a * x) := fun x => by
    change a⁻¹ * (a * x) = x
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have l2 : Function.RightInverse (fun x : G => a⁻¹ * x) (fun x => a * x) := fun x => by
    change a * (a⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have r1 : Function.LeftInverse (fun x : G => x * a⁻¹) (fun x => x * a) := fun x => by
    change x * a * a⁻¹ = x
    rw [mul_assoc, mul_inv_cancel, mul_one]
  have r2 : Function.RightInverse (fun x : G => x * a⁻¹) (fun x => x * a) := fun x => by
    change x * a⁻¹ * a = x
    rw [mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨⟨⟨l1.injective, l2.surjective⟩, l1, l2⟩, ⟨⟨r1.injective, r2.surjective⟩, r1, r2⟩⟩

/-- The claim of `grp.foundations.translations-are-bijections-finite`: both translations by `a`
permute the elements of the group. -/
def TranslationsPermute (G : Type*) [Group G] : Prop :=
  ∀ a : G, Function.Bijective (fun x : G => a * x) ∧ Function.Bijective (fun x : G => x * a)

/-- A bijection takes a list containing each element once to another such list. -/
theorem list_once {G : Type*} {f : G → G} (hf : Function.Bijective f) {l : List G}
    (hl : l.Nodup ∧ ∀ x, x ∈ l) : (l.map f).Nodup ∧ ∀ x, x ∈ l.map f := by
  refine ⟨hl.1.map hf.1, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact List.mem_map_of_mem (hl.2 x)

/-- Atom `grp.foundations.translations-are-bijections-finite.proof-by-specialisation`. The general
theorem gives the two bijections, and these carry a list of all the elements, each once, to another
such list. -/
theorem finite_translations_by_specialisation (G : Type*) [Group G] [Finite G] :
    TranslationsPermute G ∧
      ∀ (a : G) (l : List G), (l.Nodup ∧ ∀ x, x ∈ l) →
        ((l.map fun x => a * x).Nodup ∧ ∀ x, x ∈ l.map fun x => a * x) ∧
        ((l.map fun x => x * a).Nodup ∧ ∀ x, x ∈ l.map fun x => x * a) := by
  have h : TranslationsPermute G := fun a =>
    ⟨(translations_by_inverse_map a).1.1, (translations_by_inverse_map a).2.1⟩
  exact ⟨h, fun a l hl => ⟨list_once (h a).1 hl, list_once (h a).2 hl⟩⟩

/-- An injective map of a finite set to itself is onto: its image has as many elements as the whole
set. -/
theorem onto_by_counting {X : Type*} [Finite X] {f : X → X} (hf : Function.Injective f) :
    Function.Surjective f := by
  classical
  have := Fintype.ofFinite X
  have hcard : (Finset.univ.image f).card = (Finset.univ : Finset X).card :=
    Finset.card_image_of_injective _ hf
  have hall : Finset.univ.image f = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
  intro y
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hall ▸ Finset.mem_univ y)
  exact ⟨x, hx⟩

/-- Atom `grp.foundations.translations-are-bijections.proof-injective-and-count`. Cancellation makes
the translations injective, and the image of an injective map has `n` elements, so it is all of the
`n`-element set `G`. -/
theorem finite_translations_by_counting (G : Type*) [Group G] [Finite G] :
    TranslationsPermute G := by
  intro a
  have hl : Function.Injective fun x : G => a * x := fun _ _ h => mul_left_cancel h
  have hr : Function.Injective fun x : G => x * a := fun _ _ h => mul_right_cancel h
  exact ⟨⟨hl, onto_by_counting hl⟩, ⟨hr, onto_by_counting hr⟩⟩

/-! ### Transport of structure -/

/-- The operation `x ∗ y = f (f⁻¹ x · f⁻¹ y)` on `X`. -/
def star {G X : Type*} [Group G] (f : G ≃ X) (x y : X) : X := f (f.symm x * f.symm y)

section
variable {G X : Type*} [Group G] (f : G ≃ X)

/-- The rule (†): `f⁻¹ (x ∗ y) = f⁻¹ x · f⁻¹ y`. -/
theorem symm_star (x y : X) : f.symm (star f x y) = f.symm x * f.symm y :=
  f.symm_apply_apply _

theorem star_assoc (x y z : X) : star f (star f x y) z = star f x (star f y z) := by
  change f (f.symm (star f x y) * f.symm z) = f (f.symm x * f.symm (star f y z))
  rw [symm_star, symm_star, mul_assoc]

theorem one_star (x : X) : star f (f 1) x = x := by
  apply f.symm.injective
  rw [symm_star, f.symm_apply_apply, one_mul]

theorem star_one (x : X) : star f x (f 1) = x := by
  apply f.symm.injective
  rw [symm_star, f.symm_apply_apply, mul_one]

theorem inv_star (x : X) : star f (f (f.symm x)⁻¹) x = f 1 := by
  apply f.symm.injective
  rw [symm_star, f.symm_apply_apply, f.symm_apply_apply, inv_mul_cancel]

theorem star_inv (x : X) : star f x (f (f.symm x)⁻¹) = f 1 := by
  apply f.symm.injective
  rw [symm_star, f.symm_apply_apply, f.symm_apply_apply, mul_inv_cancel]

/-- The transported group. -/
@[reducible] def transported : Group X where
  mul := star f
  mul_assoc := star_assoc f
  one := f 1
  one_mul := one_star f
  mul_one := star_one f
  inv x := f (f.symm x)⁻¹
  inv_mul_cancel := inv_star f

/-- Statement 2. -/
theorem map_mul_star (a b : G) : f (a * b) = star f (f a) (f b) := by
  unfold star
  rw [f.symm_apply_apply, f.symm_apply_apply]
end

/-- Atom `grp.foundations.transport-of-structure.proof-pull-each-axiom-back`. Each group law for `∗`
is pulled back to `G` by the rule (†). Statements 2 to 4 follow the prose, and for a finite set with
a chosen element `x₀` addition of residues is transported along a bijection sending `[0]` to
`x₀`. -/
theorem transport_of_structure :
    (∀ {G X : Type*} [Group G] (f : G ≃ X),
      (∃ I : Group X, (∀ x y, I.mul x y = f (f.symm x * f.symm y)) ∧ I.one = f 1 ∧
        ∀ x, I.inv x = f (f.symm x)⁻¹) ∧
      (∀ a b : G, f (a * b) = star f (f a) (f b)) ∧
      ((∀ x y : X, star f x y = star f y x) ↔ ∀ a b : G, a * b = b * a) ∧
      ∀ op : X → X → X, (∀ a b : G, f (a * b) = op (f a) (f b)) →
        ∀ x y, op x y = f (f.symm x * f.symm y)) ∧
    ∀ {X : Type*} [Finite X] (x₀ : X), ∃ I : Group X, I.one = x₀ := by
  constructor
  · intro G X _ f
    refine ⟨⟨transported f, fun _ _ => rfl, rfl, fun _ => rfl⟩, map_mul_star f, ⟨?_, ?_⟩, ?_⟩
    · intro h a b
      apply f.injective
      rw [map_mul_star, map_mul_star, h]
    · intro h x y
      obtain ⟨a, rfl⟩ := f.surjective x
      obtain ⟨b, rfl⟩ := f.surjective y
      rw [← map_mul_star, ← map_mul_star, h]
    · intro op hop x y
      have := hop (f.symm x) (f.symm y)
      rw [f.apply_symm_apply, f.apply_symm_apply] at this
      exact this.symm
  · intro X _ x₀
    classical
    have : Nonempty X := ⟨x₀⟩
    have : NeZero (Nat.card X) := ⟨Nat.card_pos.ne'⟩
    have hc : Nat.card (Multiplicative (ZMod (Nat.card X))) = Nat.card X :=
      Nat.card_zmod _
    have : Finite (Multiplicative (ZMod (Nat.card X))) :=
      Nat.finite_of_card_ne_zero (hc ▸ Nat.card_pos.ne')
    obtain ⟨e⟩ : Nonempty (Multiplicative (ZMod (Nat.card X)) ≃ X) := Finite.card_eq.mp hc
    let f := e.trans (Equiv.swap (e 1) x₀)
    exact ⟨transported f, Equiv.swap_apply_left _ _⟩

end Arche.Lessons.GroupProofs.Foundations.TranslationsAndTransport
