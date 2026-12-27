import Arche.Lessons.Cells.CubeSphere
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Equiv

/-! Homotopy equivalences become invertible upon inverting weak equivalences.
For the cylinder projection, choose the section through the given basepoint.
The straight-line deformation then fixes that basepoint throughout. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.CatModelLTopologyCategories1.Inversion

open CategoryTheory ContinuousMap Arche.Lessons.Cells.CubeSphere
open scoped unitInterval
universe u

def Weak : MorphismProperty TopCat.{u} := fun _ _ f => WeakEquiv f.hom

section
variable {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

private theorem components_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    onComponents (f ≫ g).hom = onComponents g.hom ∘ onComponents f.hom := by
  funext a
  induction a using Quotient.ind with | _ x => rfl

private theorem groups_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : X) :
    induced (f ≫ g).hom n x = induced g.hom n (f.hom x) ∘ induced f.hom n x := by
  funext a
  induction a using Quotient.ind with | _ q => rfl

theorem weak_comp (hf : Weak f) (hg : Weak g) : Weak (f ≫ g) := by
  change WeakEquiv f.hom at hf
  change WeakEquiv g.hom at hg
  constructor
  · rw [components_comp]
    exact hg.components.comp hf.components
  · intro n hn x
    rw [groups_comp]
    exact (hg.groups n hn (f.hom x)).comp (hf.groups n hn x)

theorem weak_cancel (hfg : Weak (f ≫ g)) (hg : Weak g) : Weak f := by
  change WeakEquiv (f ≫ g).hom at hfg
  change WeakEquiv g.hom at hg
  constructor
  · apply (hg.components.of_comp_iff' _).mp
    rw [← components_comp]
    exact hfg.components
  · intro n hn x
    apply ((hg.groups n hn (f.hom x)).of_comp_iff' _).mp
    rw [← groups_comp]
    exact hfg.groups n hn x

end

private def slice (X : Type u) [TopologicalSpace X] (t : I) : C(X, I × X) :=
  ⟨fun x => (t, x), by fun_prop⟩

theorem projection (X : Type u) [TopologicalSpace X] :
    WeakEquiv (ContinuousMap.snd : C(I × X, X)) := by
  constructor
  · refine Function.bijective_iff_has_inverse.mpr ⟨onComponents (slice X 0), ?_, ?_⟩
    · intro a
      induction a using Quotient.ind with | _ p => ?_
      apply Quotient.sound
      change Joined ((0 : I), p.2) p
      exact Joined.prod ⟨⟨⟨Set.Icc.convexComb 0 p.1, Set.Icc.continuous_convexComb _ _⟩,
        Set.Icc.convexComb_zero _ _, Set.Icc.convexComb_one _ _⟩⟩ (Joined.refl p.2)
    · intro a
      induction a using Quotient.ind with | _ x => rfl
  · intro n _ p
    refine Function.bijective_iff_has_inverse.mpr ⟨induced (slice X p.1) n p.2, ?_, ?_⟩
    · intro a
      induction a using Quotient.ind with | _ q => ?_
      apply Quotient.sound
      change HomotopicRel ((slice X p.1).comp (ContinuousMap.snd.comp q.val)) q.val _
      refine ⟨⟨⟨⟨fun z => (Set.Icc.convexComb p.1 (q.val z.2).1 z.1, (q.val z.2).2),
        by unfold Set.Icc.convexComb; fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
      · intro x
        exact Prod.ext (Set.Icc.convexComb_zero _ _) rfl
      · intro x
        exact Prod.ext (Set.Icc.convexComb_one _ _) rfl
      · intro t x hx
        refine Prod.ext ?_ rfl
        change Set.Icc.convexComb p.1 (q.val x).1 t = p.1
        rw [q.property x hx, Set.Icc.convexComb_eq]
    · intro a
      induction a using Quotient.ind with | _ q => rfl

variable {X Y : TopCat.{u}}

theorem map_eq_of_homotopic (f g : X ⟶ Y) (h : f.hom.Homotopic g.hom) :
    Weak.Q.map f = Weak.Q.map g := by
  obtain ⟨H⟩ := h
  let p : TopCat.of (I × X) ⟶ X := TopCat.ofHom ContinuousMap.snd
  let s : I → (X ⟶ TopCat.of (I × X)) := fun t => TopCat.ofHom (slice X t)
  let k : TopCat.of (I × X) ⟶ Y := TopCat.ofHom H.toContinuousMap
  have : IsIso (Weak.Q.map p) := Weak.Q_inverts p (projection X)
  have hs : Weak.Q.map (s 0) = Weak.Q.map (s 1) := by
    apply (cancel_mono (Weak.Q.map p)).mp
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hf : s 0 ≫ k = f := TopCat.ext H.map_zero_left
  have hg : s 1 ≫ k = g := TopCat.ext H.map_one_left
  rw [← hf, ← hg, Functor.map_comp, Functor.map_comp, hs]

theorem isIso_of_homotopyEquiv (f : X ⟶ Y) (h : ∃ e : X ≃ₕ Y, e.toFun = f.hom) :
    IsIso (Weak.Q.map f) := by
  obtain ⟨e, he⟩ := h
  let g : Y ⟶ X := TopCat.ofHom e.invFun
  refine ⟨⟨Weak.Q.map g, ?_, ?_⟩⟩
  · rw [← Functor.map_comp, ← Weak.Q.map_id X]
    apply map_eq_of_homotopic
    rw [TopCat.hom_comp, ← he]
    exact e.left_inv
  · rw [← Functor.map_comp, ← Weak.Q.map_id Y]
    apply map_eq_of_homotopic
    rw [TopCat.hom_comp, ← he]
    exact e.right_inv

end Arche.Lessons.Astra.CatModelLTopologyCategories1.Inversion
