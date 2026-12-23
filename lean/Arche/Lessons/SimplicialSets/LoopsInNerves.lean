import Arche.Lessons.SimplicialSets.LoopGroup
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Tactic

/-!
# Triangles in a nerve

In a nerve `(f, g, h) ∈ T` means `h = gf`. This is the second half of step 5 of
`cat.simplicial.fundamental-group.proof`.
-/

universe u v

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.LoopsInNerves

open Horns LoopGroup

variable {C : Type u} [Category.{v} C] {c : C}

/-- The object `c` as a corner of the nerve. -/
abbrev corner (c : C) : (nerve C) _⦋0⦌ := ComposableArrows.mk₀ c

theorem corner_ext {y : ComposableArrows C 0} (h : y.obj 0 = c) : y = corner c :=
  ComposableArrows.ext₀ h

/-- An arrow `f : c → c` as a loop of the nerve. -/
def loopOf (f : c ⟶ c) : Loop (nerve C) (corner c) where
  edge := ComposableArrows.mk₁ f
  d0 := corner_ext rfl
  d1 := corner_ext rfl

theorem mk₁_injective {a b : C} {f g : a ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  have := Functor.congr_hom h (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  simpa using this

/-- Every loop of the nerve is an arrow. -/
theorem exists_arrow (l : Loop (nerve C) (corner c)) : ∃ f : c ⟶ c, loopOf f = l := by
  obtain ⟨e, h0, h1⟩ := l
  have h1' : ComposableArrows.obj' (n := 1) e 1 = c :=
    congrArg (fun y : ComposableArrows C 0 => y.obj 0) h0
  have h0' : ComposableArrows.obj' (n := 1) e 0 = c :=
    congrArg (fun y : ComposableArrows C 0 => y.obj 0) h1
  refine ⟨eqToHom h0'.symm ≫ ComposableArrows.map' (n := 1) e 0 1 ≫ eqToHom h1', Loop.ext ?_⟩
  refine ComposableArrows.ext₁ h0'.symm h1'.symm ?_
  simp [loopOf, ComposableArrows.hom]

/-- The identity of `c` is the loop `1`. -/
theorem loopOf_id : loopOf (𝟙 c) = Loop.one (corner c) :=
  Loop.ext (nerve.σ₀_mk₀_eq c).symm

/-- In a nerve `(f, g, h) ∈ T` means `h = gf`, that is `f` first and then `g`. -/
theorem T_iff {f g h : c ⟶ c} : T (loopOf f) (loopOf g) (loopOf h) ↔ h = f ≫ g := by
  constructor
  · rintro ⟨τ, h2, h0, h1⟩
    let t : ComposableArrows C 2 := τ
    have e01 := Functor.congr_hom (F := (nerve C).δ 2 τ) (G := ComposableArrows.mk₁ f) h2
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have e12 := Functor.congr_hom (F := (nerve C).δ 0 τ) (G := ComposableArrows.mk₁ g) h0
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have e02 := Functor.congr_hom (F := (nerve C).δ 1 τ) (G := ComposableArrows.mk₁ h) h1
      (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have c0 : t.obj 0 = c := Functor.congr_obj (F := (nerve C).δ 2 τ) h2 0
    have c1 : t.obj 1 = c := Functor.congr_obj (F := (nerve C).δ 2 τ) h2 1
    have c2 : t.obj 2 = c := Functor.congr_obj (F := (nerve C).δ 0 τ) h0 1
    have f01 : t.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
        eqToHom c0 ≫ f ≫ eqToHom c1.symm := e01
    have f12 : t.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        eqToHom c1 ≫ g ≫ eqToHom c2.symm := e12
    have f02 : t.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
        eqToHom c0 ≫ h ≫ eqToHom c2.symm := e02
    have hc : t.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
        t.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
          t.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := by
      rw [← t.map_comp]; rfl
    rw [f01, f12, f02] at hc
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      cancel_epi] at hc
    rw [← Category.assoc, cancel_mono] at hc
    exact hc
  · rintro rfl
    exact ⟨ComposableArrows.mk₂ f g, nerve.δ₂_mk₂_eq f g, nerve.δ₀_mk₂_eq f g, nerve.δ₁_mk₂_eq f g⟩

end Arche.Lessons.SimplicialSets.LoopsInNerves
