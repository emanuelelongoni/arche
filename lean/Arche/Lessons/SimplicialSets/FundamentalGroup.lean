import Arche.Lessons.SimplicialSets.LoopsInSpaces
import Arche.Lessons.SimplicialSets.LoopsInNerves
import Arche.Lessons.SimplicialSets.Nerve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Tactic

/-!
# The group of loops in a Kan complex and its two examples

Steps 1 to 4 of `cat.simplicial.fundamental-group.proof` are in `LoopGroup.lean`. Step 5 reads the
triangles of `Sing S` as deformations of paths (`LoopsInSpaces.lean`) and those of a nerve as
compositions (`LoopsInNerves.lean`). Here the two groups are compared. That `Sing S` and the nerve of
a groupoid are Kan complexes is `cat.simplicial.realisation` (b) and `cat.simplicial.nerve` (c).
-/

universe u v

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.FundamentalGroup

open Horns LoopGroup

section Space

open Realisation LoopsInSpaces

variable (S : Type u) [TopologicalSpace S] (t : S)

/-- The class of a closed path as a class of loops in `Sing S`. -/
def ofPath : Path.Homotopic.Quotient t t → Pi1 (sing_isKan S) (point t) :=
  Quotient.lift (s := Path.Homotopic.setoid t t) (fun p => Pi1.mk _ (loopOf p))
    fun _ _ h => (mk_eq_iff _).2 (sim_of_homotopic h)

theorem ofPath_mk (p : Path t t) :
    ofPath S t (Path.Homotopic.Quotient.mk p) = Pi1.mk _ (loopOf p) := rfl

theorem ofPath_bijective : Function.Bijective (ofPath S t) := by
  constructor
  · intro a b
    induction a using Path.Homotopic.Quotient.ind with | mk p
    induction b using Path.Homotopic.Quotient.ind with | mk q
    intro h
    exact Path.Homotopic.Quotient.eq.2 (homotopic_of_sim ((mk_eq_iff _).1 h))
  · intro a
    obtain ⟨f, rfl⟩ := mk_surjective _ a
    obtain ⟨p, rfl⟩ := exists_path f
    exact ⟨Path.Homotopic.Quotient.mk p, rfl⟩

theorem ofPath_trans (a b : Path.Homotopic.Quotient t t) :
    ofPath S t (a.trans b) = ofPath S t a * ofPath S t b := by
  induction a using Path.Homotopic.Quotient.ind with | mk p
  induction b using Path.Homotopic.Quotient.ind with | mk q
  exact ((mk_mul_mk_iff _).2 (T_iff.2 (Path.Homotopic.refl _))).symm

/-- The same map on Mathlib's fundamental group. -/
def ofGroup (a : (FundamentalGroup S t)ᵐᵒᵖ) : Pi1 (sing_isKan S) (point t) :=
  ofPath S t a.unop.toPath

theorem ofGroup_mul (a b : (FundamentalGroup S t)ᵐᵒᵖ) :
    ofGroup S t (a * b) = ofGroup S t a * ofGroup S t b :=
  ofPath_trans S t a.unop.toPath b.unop.toPath

theorem ofGroup_bijective : Function.Bijective (ofGroup S t) := by
  constructor
  · intro a b h
    exact MulOpposite.unop_injective (End.ext ((ofPath_bijective S t).1 h))
  · intro a
    obtain ⟨p, rfl⟩ := (ofPath_bijective S t).2 a
    exact ⟨MulOpposite.op (FundamentalGroup.fromPath p), rfl⟩

/-- `π₁(Sing S, t)` is the fundamental group of the space `S` at `t`. In that group `[p][q]` is the
class of `p` followed by `q`. Mathlib multiplies in the other order, hence the `ᵐᵒᵖ`. -/
noncomputable def spaceEquiv :
    (FundamentalGroup S t)ᵐᵒᵖ ≃* Pi1 (sing_isKan S) (point t) :=
  MulEquiv.ofBijective (MulHom.mk (ofGroup S t) (ofGroup_mul S t)) (ofGroup_bijective S t)

end Space

section Nerve

open LoopsInNerves

variable (C : Type u) [Groupoid.{v} C] (c : C)

/-- The nerve of a groupoid is a Kan complex. -/
theorem nerve_groupoid_isKan : IsKan (CategoryTheory.nerve C) :=
  Nerve.kan_of_iso fun _ _ _ => inferInstance

/-- An automorphism of `c` as a class of loops. -/
def ofAut (f : (Aut c)ᵐᵒᵖ) : Pi1 (nerve_groupoid_isKan C) (corner c) := Pi1.mk _ (loopOf f.unop.asIso.hom)

theorem ofAut_mul (f g : (Aut c)ᵐᵒᵖ) : ofAut C c (f * g) = ofAut C c f * ofAut C c g :=
  ((mk_mul_mk_iff _).2 (T_iff.2 rfl)).symm

theorem ofAut_bijective : Function.Bijective (ofAut C c) := by
  constructor
  · intro f g h
    -- `(f, 1, g) ∈ T` means `g = f`
    have h1 := (mk_eq_iff _).1 h
    rw [Sim, ← loopOf_id, T_iff, Category.comp_id] at h1
    exact MulOpposite.unop_injective (Aut.ext (Iso.ext h1.symm))
  · intro a
    obtain ⟨l, rfl⟩ := mk_surjective _ a
    obtain ⟨f, rfl⟩ := exists_arrow l
    exact ⟨MulOpposite.op (Aut.of (asIso f)), rfl⟩

/-- `π₁(NC, c)` is the group of the automorphisms of `c` with the opposite order of composition. -/
noncomputable def nerveEquiv : (Aut c)ᵐᵒᵖ ≃* Pi1 (nerve_groupoid_isKan C) (corner c) :=
  MulEquiv.ofBijective (MulHom.mk (ofAut C c) (ofAut_mul C c)) (ofAut_bijective C c)

end Nerve

/-- `cat.simplicial.fundamental-group.proof`.
(a) In a Kan complex `X` the relation `∼` on the loops at `x` is an equivalence relation, and its
classes form a group with `[f][g] = [h]` for `(f, g, h) ∈ T`; the neutral element is the class of
`1 = s_0 x`.
(b) For `X = Sing S` a triangle with the sides `p, q, r` exists exactly if `p` followed by `q` can be
deformed into `r` with fixed ends, and `[p] ↦ [p]` is an isomorphism with the fundamental group of
`S` at `t`, in which `[p][q]` is the class of `p` followed by `q`. For the nerve of a groupoid
`(f, g, h) ∈ T` means `h = gf`, and `f ↦ [f]` is an isomorphism with the group of the automorphisms
of `c` with the opposite order of composition. -/
theorem fundamentalGroup :
    (∀ (X : SSet.{u}) (hX : IsKan X) (x : X _⦋0⦌),
      Equivalence (Sim (X := X) (x := x)) ∧
      (∀ f g : Loop X x, Pi1.mk hX f = Pi1.mk hX g ↔ Sim f g) ∧
      (∀ f g : Loop X x, ∃ h, T f g h) ∧
      (∀ f g h : Loop X x, Pi1.mk hX f * Pi1.mk hX g = Pi1.mk hX h ↔ T f g h) ∧
      (1 : Pi1 hX x) = Pi1.mk hX (Loop.one x)) ∧
    (∀ (S : Type u) [TopologicalSpace S] (t : S),
      (∀ p q r : Path t t, T (LoopsInSpaces.loopOf p) (LoopsInSpaces.loopOf q)
        (LoopsInSpaces.loopOf r) ↔ (p.trans q).Homotopic r) ∧
      (∃ e : Path.Homotopic.Quotient t t ≃ Pi1 (Realisation.sing_isKan S) (LoopsInSpaces.point t),
        (∀ p, e (Path.Homotopic.Quotient.mk p) = Pi1.mk _ (LoopsInSpaces.loopOf p)) ∧
        ∀ a b, e (a.trans b) = e a * e b) ∧
      ∃ e : (FundamentalGroup S t)ᵐᵒᵖ ≃* Pi1 (Realisation.sing_isKan S) (LoopsInSpaces.point t),
        ∀ p, e (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
          Pi1.mk _ (LoopsInSpaces.loopOf p)) ∧
    ∀ (C : Type u) [Groupoid.{v} C] (c : C),
      (∀ f g h : c ⟶ c, T (LoopsInNerves.loopOf f) (LoopsInNerves.loopOf g)
        (LoopsInNerves.loopOf h) ↔ h = f ≫ g) ∧
      ∃ e : (Aut c)ᵐᵒᵖ ≃* Pi1 (nerve_groupoid_isKan C) (LoopsInNerves.corner c),
        ∀ f : Aut c, e (MulOpposite.op f) = Pi1.mk _ (LoopsInNerves.loopOf f.asIso.hom) :=
  ⟨fun _ hX x => ⟨sim_equivalence hX x, fun _ _ => mk_eq_iff hX, exists_mul hX,
      fun _ _ _ => mk_mul_mk_iff hX, one_eq hX x⟩,
    fun S _ t => ⟨fun _ _ _ => LoopsInSpaces.T_iff,
      ⟨Equiv.ofBijective _ (ofPath_bijective S t), ofPath_mk S t, ofPath_trans S t⟩,
      ⟨spaceEquiv S t, ofPath_mk S t⟩⟩,
    fun C _ c => ⟨fun _ _ _ => LoopsInNerves.T_iff, nerveEquiv C c, fun _ => rfl⟩⟩

end Arche.Lessons.SimplicialSets.FundamentalGroup
