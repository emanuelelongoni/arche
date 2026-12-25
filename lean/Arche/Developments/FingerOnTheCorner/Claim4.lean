import Arche.Developments.FingerOnTheCorner.Claim1
import Arche.Lessons.First.W1Types.Groupoids

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.logic.objects.identity.finger-on-the-corner`, stated in the
problem "Two ways of joining". The first two parts are about a set with two operations. For the third
part the second way of joining proofs, side by side, is defined for the type `a ≐ b` of `Claim1`, whose
elements are used only through the recursor `J`.
-/

namespace Arche.Developments.FingerOnTheCorner.Claim4
open Arche.Lessons.First.W1Types Paths Claim1

universe u v

/-- Eckmann and Hilton, by the two substitutions of the page -/
theorem eckmann_hilton {M : Type u} (dot circ : M → M → M) (e : M)
    (d1 : ∀ x, dot e x = x) (d2 : ∀ x, dot x e = x) (c1 : ∀ x, circ e x = x)
    (c2 : ∀ x, circ x e = x)
    (ex : ∀ x y z w, circ (dot x y) (dot z w) = dot (circ x z) (circ y w)) :
    (∀ x y, circ x y = dot x y) ∧ ∀ x y, dot x y = dot y x := by
  have h1 : ∀ x w, circ x w = dot x w := fun x w => by
    have h := ex x e e w
    rwa [d2, d1, c2, c1] at h
  have h2 : ∀ y z, circ y z = dot z y := fun y z => by
    have h := ex e y z e
    rwa [d1, d2, c1, c2] at h
  exact ⟨h1, fun x y => (h1 x y).symm.trans (h2 x y)⟩

noncomputable section

/-- `F x y = F x' y'` from `x = x'` and `y = y'` -/
def ap₂ {M : Type u} (F : M → M → M) {x x' y y' : M} (p : x ≐ x') (q : y ≐ y') : F x y ≐ F x' y' :=
  comp (ap (fun x => F x y) p) (ap (F x') q)

section
variable {A : Type u} {a b c : A}

/-- Joining side by side: from `α : p = p'` and `β : q = q'` an element of `p · q = p' · q'` -/
def side {p p' : a ≐ b} {q q' : b ≐ c} (α : p ≐ p') (β : q ≐ q') : comp p q ≐ comp p' q' :=
  J (C := fun p p' _ => comp p q ≐ comp p' q')
    (fun p => J (C := fun q q' _ => comp p q ≐ comp p q') (fun q => refl (comp p q)) β) α

/-- The exchange law -/
def exchange {p p' p'' : a ≐ b} {q q' q'' : b ≐ c} (α : p ≐ p') (β : p' ≐ p'') (γ : q ≐ q')
    (δ : q' ≐ q'') : side (comp α β) (comp γ δ) ≐ comp (side α γ) (side β δ) :=
  J (C := fun _ p' α => ∀ β : p' ≐ p'',
      side (comp α β) (comp γ δ) ≐ comp (side α γ) (side β δ))
    (fun p β => J (C := fun _ q' γ => ∀ δ : q' ≐ q'',
        side β (comp γ δ) ≐ comp (side (refl p) γ) (side β δ))
      (fun _ δ => refl (side β δ)) γ δ) α β

/-- `refl_(refl_a)` changes nothing on the left. -/
def reflSide {q q' : a ≐ c} (β : q ≐ q') : side (refl (refl a)) β ≐ β :=
  J (C := fun _ _ β => side (refl (refl a)) β ≐ β) (fun q => refl (refl q)) β

/-- On the right it changes nothing up to the law `p · refl_b = p`. -/
def sideRefl {p p' : a ≐ b} (α : p ≐ p') :
    comp (side α (refl (refl b))) (compRefl p') ≐ comp (compRefl p) α :=
  J (C := fun p p' α => comp (side α (refl (refl b))) (compRefl p') ≐ comp (compRefl p) α)
    (fun p => inv (compRefl (compRefl p))) α

/-- For `p = p' = refl_a` it changes nothing. -/
def loopSideRefl (α : refl a ≐ refl a) : side α (refl (refl a)) ≐ α :=
  comp (inv (compRefl (side α (refl (refl a))))) (sideRefl α)

/-- The first substitution, `y = z = e` -/
def sideIsComp (x w : refl a ≐ refl a) : side x w ≐ comp x w :=
  comp (inv (ap₂ (fun s t : refl a ≐ refl a => (side s t : refl a ≐ refl a)) (compRefl x)
      (refl w)))
    (comp (exchange x (refl (refl a)) (refl (refl a)) w)
      (ap₂ (fun s t : refl a ≐ refl a => comp s t) (loopSideRefl x) (reflSide w)))

/-- The second substitution, `x = w = e` -/
def sideIsCompBack (y z : refl a ≐ refl a) : side y z ≐ comp z y :=
  comp (inv (ap₂ (fun s t : refl a ≐ refl a => (side s t : refl a ≐ refl a)) (refl y)
      (compRefl z)))
    (comp (exchange (refl (refl a)) y z (refl (refl a)))
      (ap₂ (fun s t : refl a ≐ refl a => comp s t) (reflSide z) (loopSideRefl y)))

/-- An element of `x · y = y · x` for `x, y : refl_a = refl_a` -/
def commute (x y : refl a ≐ refl a) : comp x y ≐ comp y x :=
  comp (inv (sideIsComp x y)) (sideIsCompBack x y)

end

open CategoryTheory Groupoids

/-- The claim `m4`. -/
theorem certificate :
    -- two operations with the same neutral element and the exchange law are equal and commutative
    (∀ (M : Type u) (dot circ : M → M → M) (e : M),
      (∀ x, dot e x = x ∧ dot x e = x) → (∀ x, circ e x = x ∧ circ x e = x) →
      (∀ x y z w, circ (dot x y) (dot z w) = dot (circ x z) (circ y w)) →
      (∀ x y, circ x y = dot x y) ∧ ∀ x y, dot x y = dot y x) ∧
    -- the elements of `refl_a = refl_a` have a second way of joining, with the same neutral element
    -- and the exchange law; so the two ways are equal, and any two elements can be exchanged
    (∀ (A : Type u) (a : A), ∃ circ : (refl a ≐ refl a) → (refl a ≐ refl a) → (refl a ≐ refl a),
      (circ = fun x y => side x y) ∧
      Nonempty (∀ x, circ (refl (refl a)) x ≐ x) ∧ Nonempty (∀ x, circ x (refl (refl a)) ≐ x) ∧
      Nonempty (∀ x y z w, circ (comp x y) (comp z w) ≐ comp (circ x z) (circ y w)) ∧
      Nonempty (∀ x y, circ x y ≐ comp x y) ∧
      Nonempty (∀ x y : refl a ≐ refl a, comp x y ≐ comp y x)) ∧
    -- there is a group in which `x y` is not `y x`
    (∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x) ∧
    -- each such group is the group of the arrows of a world with one thing, and there the order matters
    (∀ (G : Type v) [Group G], (∃ x y : G, x * y ≠ y * x) →
      (∀ x : Pt.{v, u} G, x = .star) ∧
      (∃ e : ((Pt.star : Pt.{v, u} G) ⟶ .star) ≃ G,
        e (𝟙 _) = 1 ∧ ∀ a b, e (a ≫ b) = e b * e a) ∧
      ∃ p q : (Pt.star : Pt.{v, u} G) ⟶ .star, p ≫ q ≠ q ≫ p) := by
  refine ⟨fun M dot circ e hd hc ex => eckmann_hilton dot circ e (fun x => (hd x).1)
      (fun x => (hd x).2) (fun x => (hc x).1) (fun x => (hc x).2) ex,
    fun A a => ⟨fun x y => side x y, rfl, ⟨reflSide⟩, ⟨loopSideRefl⟩, ⟨exchange⟩, ⟨sideIsComp⟩,
      ⟨commute⟩⟩, by decide, fun G _ ⟨x, y, h⟩ => ⟨fun x => by cases x; rfl,
      ⟨Equiv.refl G, rfl, fun _ _ => rfl⟩, y, x, h⟩⟩

end

end Arche.Developments.FingerOnTheCorner.Claim4
