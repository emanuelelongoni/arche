import Arche.Lessons.Next.N6Looks.Spaces
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Opposites

/-! The category of topological spaces is not equivalent to its opposite (`cat.mirror.spaces`).
The two parts of `cat.looks.spaces` are used from its certificate. -/

namespace Arche.Lessons.Next.N6Mirror.Spaces

open CategoryTheory Opposite
open Arche.Lessons.Next.N6Looks.Spaces (S I)

universe u

/-- A homeomorphism is the same as an isomorphism of the category of spaces. -/
theorem homeo_iff_iso {X Y : TopCat.{u}} (f : X ⟶ Y) : IsHomeomorph f.hom ↔ IsIso f := by
  constructor
  · intro h
    exact (TopCat.isoOfHomeo h.homeomorph).isIso_hom
  · intro h
    exact (TopCat.homeoOfIso (asIso f)).isHomeomorph

/-- The two test spaces of part (b). -/
def test : ULift.{u} Bool → TopCat.{u}
  | ⟨true⟩ => TopCat.of S
  | ⟨false⟩ => TopCat.of I

/-- Part (a) of `cat.looks.spaces`, for the set of the two spaces `D(S)` and `D(I)`: there is an
arrow `f`, not an isomorphism, for which `s ↦ f ∘ s` is a bijection on the arrows from both. -/
theorem from_inside (Q : ULift.{u} Bool → TopCat.{u}) :
    ∃ (X Y : TopCat.{u}) (f : X ⟶ Y), ¬ IsIso f ∧
      ∀ t, Function.Bijective fun s : Q t ⟶ X => s ≫ f := by
  obtain ⟨X, Y, _, _, f, -, hf, h⟩ :=
    N6Looks.Spaces.spaces.{u, u, u}.1 (ULift.{u} Bool) (fun t => Q t)
  refine ⟨TopCat.of X, TopCat.of Y, TopCat.ofHom f, fun hi => hf ((homeo_iff_iso _).2 hi),
    fun t => ⟨fun s s' hs => ?_, fun g => ?_⟩⟩
  · have hs' : s ≫ TopCat.ofHom f = s' ≫ TopCat.ofHom f := hs
    exact TopCat.hom_ext ((h t (s' ≫ TopCat.ofHom f).hom).unique
      (congrArg TopCat.Hom.hom hs') rfl)
  · obtain ⟨s, hs, -⟩ := h t g.hom
    exact ⟨TopCat.ofHom s, TopCat.hom_ext hs⟩

/-- Part (b) of `cat.looks.spaces`: if `k ↦ k ∘ g` is a bijection on the arrows to `S` and to `I`,
then `g` is an isomorphism. -/
theorem from_outside {Y' X' : TopCat.{u}} (g : Y' ⟶ X')
    (h : ∀ t, Function.Bijective fun k : X' ⟶ test t => g ≫ k) : IsIso g := by
  have key : ∀ t (k : C(Y', test t)), ∃! l : C(X', test t), l.comp g.hom = k := fun t k => by
    obtain ⟨l, hl⟩ := (h t).2 (TopCat.ofHom k)
    exact ⟨l.hom, congrArg TopCat.Hom.hom hl, fun l' hl' =>
      congrArg TopCat.Hom.hom ((h t).1 (a₁ := TopCat.ofHom l') (a₂ := l)
        ((TopCat.hom_ext hl' : g ≫ TopCat.ofHom l' = TopCat.ofHom k).trans hl.symm))⟩
  exact (homeo_iff_iso g).1
    ((N6Looks.Spaces.spaces.{u, u, u}.2 _ _ g.hom).2 ⟨key ⟨true⟩, key ⟨false⟩⟩)

/-- Step 1. An equivalence `D` would give an arrow `g : Y' → X'` that is not a homeomorphism, for
which `s ↦ D(g) ∘ s` is a bijection on the arrows from `D(S)` and from `D(I)`. -/
theorem step1 (D : TopCat.{u}ᵒᵖ ≌ TopCat.{u}) :
    ∃ (X' Y' : TopCat.{u}) (g : Y' ⟶ X'), ¬ IsIso g ∧
      ∀ t, Function.Bijective
        fun s : D.functor.obj (op (test t)) ⟶ D.functor.obj (op X') => s ≫ D.functor.map g.op := by
  obtain ⟨X, Y, f, hf, hb⟩ := from_inside fun t => D.functor.obj (op (test t))
  -- `D` reaches `X` and `Y` up to isomorphism
  let a : D.functor.obj (D.functor.objPreimage X) ≅ X := D.functor.objObjPreimageIso X
  let b : D.functor.obj (D.functor.objPreimage Y) ≅ Y := D.functor.objObjPreimageIso Y
  -- with these isomorphisms `f` becomes `D(g)`
  obtain ⟨g', hg'⟩ := D.functor.map_surjective (a.hom ≫ f ≫ b.inv)
  refine ⟨(D.functor.objPreimage X).unop, (D.functor.objPreimage Y).unop, g'.unop,
    fun hg => hf ?_, fun t => ?_⟩
  · have h1 : IsIso g' := (isIso_unop_iff g').1 hg
    have h2 : IsIso (a.hom ≫ f ≫ b.inv) := hg' ▸ inferInstance
    have h3 : f = a.inv ≫ (a.hom ≫ f ≫ b.inv) ≫ b.hom := by simp
    rw [h3]
    infer_instance
  · change Function.Bijective fun s => s ≫ D.functor.map g'
    rw [hg']
    constructor
    · intro s s' hs
      have hs' : s ≫ a.hom ≫ f ≫ b.inv = s' ≫ a.hom ≫ f ≫ b.inv := hs
      have : (s ≫ a.hom) ≫ f = (s' ≫ a.hom) ≫ f := by
        rw [← cancel_mono b.inv]
        simpa using hs'
      exact (cancel_mono a.hom).1 ((hb t).1 this)
    · intro r
      obtain ⟨s, hs⟩ := (hb t).2 (r ≫ b.hom)
      have hs' : s ≫ f = r ≫ b.hom := hs
      refine ⟨s ≫ a.inv, ?_⟩
      change (s ≫ a.inv) ≫ a.hom ≫ f ≫ b.inv = r
      simp [reassoc_of% hs']

/-- Step 2. Such a `g` is a homeomorphism: the arrows `D(T) → D(X')` are the `D(k)`, each for
exactly one `k`, and `D(g) ∘ D(k) = D(k ∘ g)`. -/
theorem step2 (D : TopCat.{u}ᵒᵖ ≌ TopCat.{u}) {X' Y' : TopCat.{u}} (g : Y' ⟶ X')
    (h : ∀ t, Function.Bijective
      fun s : D.functor.obj (op (test t)) ⟶ D.functor.obj (op X') => s ≫ D.functor.map g.op) :
    IsIso g := by
  refine from_outside g fun t => ⟨fun k k' hk => ?_, fun m => ?_⟩
  · have hk' : g ≫ k = g ≫ k' := hk
    have : D.functor.map k.op ≫ D.functor.map g.op = D.functor.map k'.op ≫ D.functor.map g.op := by
      rw [← D.functor.map_comp, ← D.functor.map_comp, ← op_comp, ← op_comp, hk']
    exact Quiver.Hom.op_inj (D.functor.map_injective ((h t).1 this))
  · obtain ⟨s, hs⟩ := (h t).2 (D.functor.map m.op)
    obtain ⟨k, rfl⟩ := D.functor.map_surjective s
    have hs' : D.functor.map k ≫ D.functor.map g.op = D.functor.map m.op := hs
    rw [← D.functor.map_comp] at hs'
    exact ⟨k.unop, Quiver.Hom.op_inj (D.functor.map_injective hs')⟩

/-- `cat.mirror.spaces.proof-two-test-spaces`. The category of topological spaces and continuous maps is not
equivalent to its opposite category. -/
theorem spaces : IsEmpty (TopCat.{u}ᵒᵖ ≌ TopCat.{u}) :=
  ⟨fun D => by
    obtain ⟨_, _, g, hg, h⟩ := step1 D
    exact hg (step2 D g h)⟩

end Arche.Lessons.Next.N6Mirror.Spaces
