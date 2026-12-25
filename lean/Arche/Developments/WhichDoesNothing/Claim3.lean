import Arche.Lessons.First.W3Maps.Groupoids

set_option autoImplicit false

namespace Arche.Developments.WhichDoesNothing.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.maps.isomorphisms-torsor.which-does-nothing`, stated in the
section "The reasons why two points belong together".

`Point G X` is the action groupoid of `Arche.Lessons.First.W3Maps.Groupoids`: its objects are the points of
`X`, and its arrows from `x` to `y` are the triples `(y, g, x)` with `g · x = y`. `Arrows` are all arrows.
-/

open CategoryTheory
open Arche.Lessons.First.W3Maps.Groupoids

universe u v

/-- In the action groupoid the arrows from `x` to `y` match the `g` with `g · x = y`. -/
def homEquiv {G : Type u} {X : Type v} [Group G] [MulAction G X] (x y : Point G X) :
    (x ⟶ y) ≃ {g : G // g • x.pt = y.pt} where
  toFun f := ⟨Triple.el f, Triple.carries f⟩
  invFun g := Triple.mk' g.1 g.2
  left_inv _ := Triple.ext_el rfl
  right_inv _ := rfl

/-- There is one arrow for every `g` in `G` and every `x` in `X`. -/
theorem card_arrows (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    Nat.card (Arrows (Point G X)) = Nat.card G * Nat.card X := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun f => (Triple.el f.2, f.1.1.pt)) ⟨?_, ?_⟩)
  · rintro ⟨⟨⟨x⟩, ⟨y⟩⟩, f⟩ ⟨⟨⟨x'⟩, ⟨y'⟩⟩, f'⟩ h
    obtain ⟨hg, hx⟩ := Prod.mk.inj h
    dsimp only at hg hx
    subst hx
    obtain rfl : y = y' := by
      have a := Triple.carries f
      have b := Triple.carries f'
      exact a.symm.trans ((congrArg (· • x) hg).trans b)
    rw [Triple.ext_el hg]
  · rintro ⟨g, x⟩
    exact ⟨⟨(⟨x⟩, ⟨g • x⟩), Triple.mk' g rfl⟩, rfl⟩

/-- Claim `m3`, for any three things and for any action of any group. -/
theorem certificate :
    (∀ T : Type u, Nat.card T = 3 →
      Nat.card (Arrows (Point (Equiv.Perm T) T)) = 18 ∧
      ∀ x y : Point (Equiv.Perm T) T, Nat.card (x ⟶ y) = 2) ∧
    ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (k : G) (x : X),
      (MulAction.stabilizer G (k • x) : Set G) = {g | ∃ s ∈ MulAction.stabilizer G x, g = k * s * k⁻¹} := by
  classical
  refine ⟨fun T hT => ?_, fun G X _ _ k x => Set.ext (conj_by_arrow x k).2⟩
  have : Finite T := Nat.finite_of_card_ne_zero (by omega)
  have all : Nat.card (Arrows (Point (Equiv.Perm T) T)) = 18 := by
    rw [card_arrows, Nat.card_perm, hT]
    rfl
  refine ⟨all, fun x y => ?_⟩
  have conn (x y : Point (Equiv.Perm T) T) : Nonempty (x ⟶ y) :=
    ⟨Triple.mk' (Equiv.swap x.pt y.pt) (Equiv.swap_apply_left _ _)⟩
  have objects : Nat.card (Point (Equiv.Perm T) T) = 3 :=
    (Nat.card_congr ⟨Point.pt, Point.mk, fun _ => rfl, fun _ => rfl⟩).trans hT
  have : Finite (Point (Equiv.Perm T) T) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (Arrows (Point (Equiv.Perm T) T)) := Nat.finite_of_card_ne_zero (by omega)
  have := finite_hom x x
  have fin : Finite (Aut x) := .of_equiv _ (Aut.isoEquiv.trans (Groupoid.isoEquivHom x x)).symm
  have count := (connected_count conn x).2.1
  have torsor := ((isomorphisms_torsor x y).2.2 ((conn x y).map fun f => asIso f) fin).2.2.1
  rw [all, objects] at count
  rw [← card_iso, ← torsor]
  omega

end Arche.Developments.WhichDoesNothing.Claim3
