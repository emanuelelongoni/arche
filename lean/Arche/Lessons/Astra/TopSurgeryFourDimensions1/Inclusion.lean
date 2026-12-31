import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Core
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Fibres

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Inclusion
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Core Fibres Borders Round Equation Rays Parametrize Paths

section Groups
variable {A Y Z : Type} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace Z]

lemma composition (f : C(A,Y)) (g : C(Y,Z)) (x : A) :
    ⇑(FundamentalGroup.map (g.comp f) x) =
    (FundamentalGroup.map g (f x)) ∘ (FundamentalGroup.map f x) := by
  funext u
  obtain ⟨p,rfl⟩ := represent u
  rfl

lemma iso_comp (f : C(A,Y)) (g : C(Y,Z)) (x : A)
    (a : Bijective (FundamentalGroup.map f x)) (b : Bijective (FundamentalGroup.map g (f x))) :
    Bijective (FundamentalGroup.map (g.comp f) x) := by
  rw [composition]
  exact b.comp a

lemma iso_homeo (e : A ≃ₜ Y) (x : A) :
    Bijective (FundamentalGroup.map e.toContinuousMap x) := by
  exact retract_group e.toContinuousMap e.symm.toContinuousMap e.symm_apply_apply
    { toFun := Prod.snd
      continuous_toFun := continuous_snd
      map_zero_left := fun _ => rfl
      map_one_left := fun y => (e.apply_symm_apply y).symm } x (fun _ => rfl)

lemma product [SimplyConnectedSpace Y] (x : A) (y : Y) :
    Bijective (FundamentalGroup.map
      ((ContinuousMap.id A).prodMk (ContinuousMap.const A y)) x) := by
  let f := (ContinuousMap.id A).prodMk (ContinuousMap.const A y)
  let r : C(A × Y,A) := ⟨Prod.fst,continuous_fst⟩
  let s : C(A × Y,Y) := ⟨Prod.snd,continuous_snd⟩
  constructor
  · apply LeftInverse.injective (g := FundamentalGroup.map r (x,y))
    intro u
    obtain ⟨p,rfl⟩ := represent u
    rfl
  · intro u
    obtain ⟨p,rfl⟩ := represent u
    let q := (p.map r.continuous).map f.continuous
    have e := paired q p r s rfl (eq_iff.mpr (SimplyConnectedSpace.paths_homotopic _ _))
    exact ⟨FundamentalGroup.fromArrow (arr (p.map r.continuous)),
      congrArg FundamentalGroup.fromArrow e⟩

lemma cancel_right (f : C(A,Y)) (g : C(Y,Z)) (x : A)
    (a : Bijective (FundamentalGroup.map f x))
    (b : Bijective (FundamentalGroup.map (g.comp f) x)) :
    Bijective (FundamentalGroup.map g (f x)) := by
  rw [composition] at b
  constructor
  · intro u v e
    obtain ⟨u,rfl⟩ := a.2 u
    obtain ⟨v,rfl⟩ := a.2 v
    exact congrArg _ (b.1 e)
  · intro u
    obtain ⟨v,hv⟩ := b.2 u
    exact ⟨_,hv⟩

end Groups

def includeProduct (n : ℕ) : C(core n × S,body n) :=
  ⟨fun x => ⟨(x.1.val,x.2.val),.inl ⟨core_P n x.1.property,
    (cube_frontier _).mpr (unit_norm _)⟩⟩,by fun_prop⟩

theorem cube_side (n : ℕ) :
    Bijective (FundamentalGroup.map (includeProduct n) (start n,north)) := by
  let e := (ContinuousMap.id (core n)).prodMk (ContinuousMap.const (core n) north)
  apply cancel_right e (includeProduct n) (start n) (product _ _)
  exact iso_comp (insertCore n) (up n) (start n) (coreEquiv n).bijective
    (sectionEquiv n).bijective

abbrev Sphere2 := {w : Space | Shared.sq w = 1}

def euclid : S ≃ₜ Sphere2 := by
  let g : S → Sphere2 := fun w => ⟨ballImage 1 w,image_sq zero_le_one w⟩
  have b : Bijective g := by
    refine ⟨fun w v e => image_inj zero_lt_one (congrArg Subtype.val e),?_⟩
    intro w
    obtain ⟨v,hv⟩ := polar w.val
    refine ⟨v,Subtype.ext ?_⟩
    change ballImage 1 v = w.val
    have h : Shared.sq (scaled ‖w.val‖ v) = 1 := by rw [hv,w.property]
    rw [ballImage,← h,stretch_eq (norm_nonneg w.val),hv]
  have h : Continuous g := (ball_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let e := Equiv.ofBijective g b
  exact (show Continuous e from h).homeoOfEquivCompactToT2

/-- Literal inclusion over the core, where h = 1. -/
def inclusion (n : ℕ) : C(core n × Sphere2,level n) :=
  ⟨fun x => ⟨(x.1.val,x.2.val),(level_iff _).mpr
    (x.2.property.trans (on_core x.1.val x.1.property).symm)⟩,by fun_prop⟩

theorem step_five (n : ℕ) :
    Bijective (FundamentalGroup.map (inclusion n) (start n,euclid north)) := by
  obtain ⟨θ,hθ,_⟩ := Gluing.homeo n
  let e := (Homeomorph.refl (core n)).prodCongr euclid
  apply cancel_right e.toContinuousMap (inclusion n) (start n,north) (iso_homeo e _)
  have he : (inclusion n).comp e.toContinuousMap = θ.toContinuousMap.comp (includeProduct n) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (z.1.val,ballImage 1 z.2) = (θ (includeProduct n z)).val
    exact (congrArg (fun w : Space => (z.1.val,w)) (image_unit z.2)).trans
      (hθ (includeProduct n z) z.1.property).symm
  rw [he]
  exact iso_comp _ _ _ (cube_side n) (iso_homeo θ _)

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Inclusion
