import Arche.Lessons.Astra.GrpCrystalPatterns1.Papers
import Arche.Lessons.Coverings.FreeQuotient

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Fundamental
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Papers Lattices Rows
open Arche.Lessons.Coverings FreeQuotient
open Metric CategoryTheory MulOpposite

lemma covering (t : Bool) : IsQuotientCoveringMap (fold (plane t)) (plane t) where
  toIsQuotientMap := fold_quot _
  continuous_const_smul g := (g:Motion).continuous
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint z := by
    refine ⟨ball z (1/4),ball_mem_nhds z (by norm_num),?_⟩
    rintro g ⟨_,⟨x,h,rfl⟩,k⟩
    by_contra e
    have d := moves (t := t) g.2 (fun p => e (Subtype.ext p)) x
    have l := dist_triangle_right ((g:Motion) x) x z
    have a : dist x z < 1/4 := h
    have b : dist ((g:Motion) x) z < 1/4 := k
    linarith

lemma abelian (a b : p1) : a*b = b*a := by
  apply Subtype.ext
  obtain ⟨f,_⟩ := (form (t := false) a.2).resolve_right (by simp)
  obtain ⟨g,_⟩ := (form (t := false) b.2).resolve_right (by simp)
  change (a:Motion)*(b:Motion) = (b:Motion)*(a:Motion)
  rw [eq_tr f,eq_tr g,tr_mul,tr_mul,add_comm]

lemma nonabelian : ¬ ∀ a b : pg, a*b = b*a := by
  intro e
  have g : mirrorLift κ (1/2) ∈ pg := by rw [Models.pg_eq]; exact Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.rev_mem _ _ _ _
  have f : tr Complex.I ∈ pg := by change Complex.I ∈ lattice (plane true); rw [lat]; exact sqI
  have u := congrArg (fun r : pg => (r:Motion) 0) (e ⟨_,g⟩ ⟨_,f⟩)
  change (mirrorLift κ (1/2) * tr Complex.I) 0 = (tr Complex.I * mirrorLift κ (1/2)) 0 at u
  rw [Count.mul_app',Count.mul_app',tr_apply,add_zero,mirror_apply,κ_apply,Complex.conj_I,
    mirror_zero,tr_apply] at u
  have q := congrArg Complex.im u
  norm_num at q

lemma injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Injective (FundamentalGroup.map e.toContinuousMap x) := by
  have inv : e.symm.toContinuousMap.comp e.toContinuousMap = ContinuousMap.id X := by
    ext z; exact e.symm_apply_apply z
  have faithful : (FundamentalGroupoid.map e.toContinuousMap).Faithful := by
    apply Functor.Faithful.of_comp_eq (G := FundamentalGroupoid.map e.symm.toContinuousMap)
      (H := 𝟭 _)
    rw [← FundamentalGroupoid.map_comp,inv,FundamentalGroupoid.map_id]
  intro a b h
  exact CategoryTheory.End.ext ((FundamentalGroupoid.map e.toContinuousMap).map_injective (congrArg CategoryTheory.End.asHom h))

lemma same_comm {G H : Type} [Group G] [Group H] (i : Gᵐᵒᵖ ≃* H) :
    (∀ a b : G, a*b = b*a) ↔ ∀ a b : H, a*b = b*a := by
  constructor
  · intro a x y
    obtain ⟨v,rfl⟩ := i.surjective x
    obtain ⟨w,rfl⟩ := i.surjective y
    rw [← map_mul,← map_mul]
    exact congrArg i (unop_injective (by rw [unop_mul,unop_mul,a]))
  · intro a x y
    apply op_injective
    apply i.injective
    rw [op_mul,op_mul,map_mul,map_mul,a]

/-- At every base point the fundamental group, with travel-order
multiplication, is the group acting on the plane. -/
lemma π₁ (t : Bool) (x : Paper (plane t)) :
    Nonempty ((FundamentalGroup (Paper (plane t)) x)ᵐᵒᵖ ≃* plane t) := by
  obtain ⟨z,rfl⟩ := fold_surj _ x
  obtain ⟨e,_⟩ := endpointIso (covering t) z
  exact ⟨e⟩

theorem distinct : ¬Nonempty (Paper p1 ≃ₜ Paper pg) := by
  rintro ⟨e⟩
  let f : Paper (plane true) ≃ₜ Paper (plane false) := e.symm
  let u := fold (plane true) 0
  obtain ⟨i⟩ := π₁ false (f u)
  obtain ⟨j⟩ := π₁ true u
  have a := (same_comm i).mpr abelian
  apply nonabelian
  apply (same_comm j).mp
  intro x y
  apply injective f u
  rw [map_mul,map_mul]
  exact a _ _

end Arche.Lessons.Astra.GrpCrystalPatterns1.Fundamental
