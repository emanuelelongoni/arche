import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Compare

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.SpunPlane
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Core Fibres Borders Paths Posts

theorem connected (n : ℕ) : PathConnectedSpace (body n) := by
  obtain ⟨H⟩ := insert_shrink (n := n)
  have toBase (z : body n) : Joined (Face.origin n) z := by
    obtain ⟨p,_⟩ := connector z
    obtain ⟨q⟩ := Tree.all_reached (Ladder.frame n) (shrink n (down n z))
    let u : Path (atBase n) (down n z) :=
      (q.map (insertCore n).continuous).trans (H.evalAt (down n z)).symm
    exact ⟨(u.map (up n).continuous).trans p.symm⟩
  exact ⟨⟨Face.origin n⟩,fun x y => (toBase x).symm.trans (toBase y)⟩

/-- Inclusion q ↦ (q,e). Its effect is the product isomorphism followed
by the inclusion of the product (Step 5 in cube coordinates). -/
def sectionMap (n : ℕ) : C(core n,body n) :=
  (Inclusion.includeProduct n).comp
    ((ContinuousMap.id (core n)).prodMk (ContinuousMap.const (core n) north))

def sectionIso (n : ℕ) :
    FundamentalGroup (core n) (start n) ≃* FundamentalGroup (body n) (Face.origin n) :=
  MulEquiv.ofBijective (FundamentalGroup.map (sectionMap n) (start n))
    (Inclusion.iso_comp _ _ _ (Inclusion.product _ _) (Inclusion.cube_side n))

/-- The j+1-st polygon at height e. -/
def lifted (j : Fin n) : Path (Face.origin n) (Face.origin n) :=
  (Ladder.polygon j).map (sectionMap n).continuous

def planar (j : Fin n) : Path base base :=
  let l := (j.val:ℝ)+1/6
  let r := (j.val:ℝ)+5/6
  (((Path.segment base (l,-1/4)).trans (Path.segment (l,-1/4) (l,5/6))).trans
    (Path.segment (l,5/6) (r,5/6))).trans
    ((Path.segment base (r,-1/4)).trans (Path.segment (r,-1/4) (r,5/6))).symm

theorem lifted_eval (j : Fin n) (t : unitInterval) :
    (lifted j t).val = (planar j t,pole) := by
  have h : (Ladder.polygon j).map continuous_subtypeVal = planar j := by
    unfold Ladder.polygon leg Posts.cross
    rw [Path.map_trans,Path.map_trans,Path.map_trans,← Path.map_symm,Path.map_trans]
    rfl
  exact Prod.ext (congrArg (fun p => (p : Path base base) t) h) rfl

def basis (n : ℕ) : FreeGroup (Fin n) ≃* FundamentalGroup (body n) (Face.origin n) :=
  ((Grid.basis n).trans (Compare.fromGraph n)).trans (sectionIso n)

theorem basis_of (j : Fin n) :
    basis n (FreeGroup.of j) = FundamentalGroup.fromArrow (arr (lifted j)) := by
  rw [basis,MulEquiv.trans_apply,MulEquiv.trans_apply,Grid.basis_of,Compare.same_class]
  rfl

/-- Step 6 includes the segment case: there is then only the empty word. -/
theorem no_holes (g : FundamentalGroup (body 0) (Face.origin 0)) : g = 1 := by
  obtain ⟨w,rfl⟩ := (basis 0).surjective g
  have h : w = 1 := Subsingleton.elim _ _
  rw [h,map_one]

/-- Both assertions, with the original face coordinates, base point and
polygons. The isomorphism specifies the image of every free generator. -/
theorem certificate (n : ℕ) :
    IsCompact (body n) ∧ PathConnectedSpace (body n) ∧
    (∃ a : ChartedSpace (Vec 4) (body n), letI := a
      IsManifold 𝓘(ℝ,Vec 4) ∞ (body n) ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ,Plane × Plane) 𝓘(ℝ,Vec 4) (Plane × Plane) (body n) ∞,
        e.source = faceDomain n ∧ ∀ x ∈ faceDomain n, (e x).val = face x) ∧
    ∃ b : FreeGroup (Fin n) ≃* FundamentalGroup (body n) (Face.origin n),
      ∀ j, b (FreeGroup.of j) = FundamentalGroup.fromArrow (arr (lifted j)) ∧
        ∀ t, (lifted j t).val = (planar j t,pole) :=
  ⟨compact_body n,connected n,Face.atlas n,basis n,fun j => ⟨basis_of j,lifted_eval j⟩⟩

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.SpunPlane
