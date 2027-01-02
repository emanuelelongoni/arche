import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations2.Shared

namespace Arche.Lessons.Astra.FreePresentations1.Largest

open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Subgroup
variable {X G : Type*} [Group G]

theorem generate (R : Set (Word X)) : closure (Set.range (gen R)) = ⊤ := by
  let π := PresentedGroup.mk (FreeGroup.mk '' R)
  change closure (Set.range (π ∘ FreeGroup.of)) = ⊤
  rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (PresentedGroup.mk_surjective _)

theorem holds {R : Set (Word X)} {r : Word X} (hr : r ∈ R) : bar R r = 1 :=
  bar_eq_one.mpr (subset_normalClosure ⟨r,hr,rfl⟩)

theorem onto {R : Set (Word X)} (φ : X → G)
    (full : closure (Set.range φ) = ⊤) (h : ∀ r ∈ R, val φ r = 1) :
    ∃ f : Pres R →* G, (∀ x, f (gen R x) = φ x) ∧ Function.Surjective f ∧
      ∀ g : Pres R →* G, (∀ x, g (gen R x) = φ x) → g = f := by
  let l := FreeGroup.lift φ
  have sub : normalClosure (FreeGroup.mk '' R) ≤ l.ker := by
    apply normalClosure_le_normal
    rintro _ ⟨r,hr,rfl⟩
    exact MonoidHom.mem_ker.mpr ((val_eq_lift φ r).symm.trans (h r hr))
  let f : Pres R →* G := QuotientGroup.lift _ l sub
  have fac (w : FreeGroup X) : f (PresentedGroup.mk _ w) = l w := rfl
  have on (x) : f (gen R x) = φ x := (fac (FreeGroup.of x)).trans FreeGroup.lift_apply_of
  refine ⟨f,on,?_,fun g hg => hom_ext fun x => (hg x).trans (on x).symm⟩
  intro y
  obtain ⟨w,hw⟩ := (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr full) y
  exact ⟨_,(fac w).trans hw⟩

theorem extend {R : Set (Word X)} (φ : X → G) (h : ∀ r ∈ R, val φ r = 1) :
    ∃! f : Pres R →* G, ∀ x, f (gen R x) = φ x := by
  let H := closure (Set.range φ)
  let ψ : X → H := fun x => ⟨φ x,subset_closure ⟨x,rfl⟩⟩
  have full : closure (Set.range ψ) = ⊤ := by
    apply Subgroup.map_injective H.subtype_injective
    rw [Subgroup.map_top,Subgroup.range_subtype,MonoidHom.map_closure, ← Set.range_comp]
    rfl
  have rel (r) (hr : r ∈ R) : val ψ r = 1 := by
    apply H.subtype_injective
    rw [map_val,map_one]
    exact h r hr
  obtain ⟨f,hf,_⟩ := onto ψ full rel
  have eq (x) : (H.subtype.comp f) (gen R x) = φ x := by rw [MonoidHom.comp_apply,hf]; rfl
  exact ⟨_,eq,fun g hg => hom_ext fun x => (hg x).trans (eq x).symm⟩

theorem largest (R : Set (Word X)) (G : Type*) [Group G] :
    closure (Set.range (gen R)) = ⊤ ∧ (∀ r ∈ R, bar R r = 1) ∧
    (∀ φ : X → G, closure (Set.range φ) = ⊤ → (∀ r ∈ R, val φ r = 1) →
      ∃ f : Pres R →* G, (∀ x, f (gen R x) = φ x) ∧ Function.Surjective f ∧
        ∀ g : Pres R →* G, (∀ x, g (gen R x) = φ x) → g = f) ∧
    (∀ φ : X → G, (∀ r ∈ R, val φ r = 1) → ∃! f : Pres R →* G, ∀ x, f (gen R x) = φ x) ∧
    (∀ (φ : X → G) (u v : Word X), val φ u = val φ v ↔ val φ (u ++ FreeGroup.invRev v) = 1) :=
  ⟨generate R,fun _ => holds,onto,extend,fun φ u v => by
    rw [val_append,val_invRev,mul_inv_eq_one]⟩

end Arche.Lessons.Astra.FreePresentations1.Largest
