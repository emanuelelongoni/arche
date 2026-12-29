import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Paths
import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Together

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Counts
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Exchanges
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Paths Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Projection
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1


/-- Count a residue by forgetting one of the two remaining components.
Every fibre consists of a flag and its exchange. -/
theorem double {S T U : Type*} [Finite S] [Finite U] (X : S → T) (Y : S → U)
    (b : Flip S) (x : S) (A : Set U)
    (valid : ∀ z, X z = X x → Y z ∈ A)
    (onto : ∀ i ∈ A, ∃ z, X z = X x ∧ Y z = i)
    (keepX : ∀ z, X (b z) = X z) (keepY : ∀ z, Y (b z) = Y z)
    (two : ∀ z w, X w = X z → Y w = Y z → w = z ∨ w = b z) :
    Nat.card (fibre X x) = 2 * A.ncard := by
  let f : fibre X x → A := fun z => ⟨Y z.val, valid _ z.property⟩
  have surj : Surjective f := by
    rintro ⟨i,hi⟩
    obtain ⟨z,h,k⟩ := onto i hi
    exact ⟨⟨z,h⟩,Subtype.ext k⟩
  have card (z : fibre X x) : Nat.card (fibre f z) = 2 := by
    let u : fibre f z := ⟨z,rfl⟩
    let v : fibre f z := ⟨⟨b z.val,(keepX _).trans z.property⟩,Subtype.ext (keepY _)⟩
    refine Nat.card_eq_two_iff.mpr ⟨u,v,?_,eq_univ_of_forall ?_⟩
    · exact fun h => b.move z.val (congrArg (fun w : fibre f z => w.val.val) h.symm)
    · intro w
      exact (mem_insert_iff).mpr ((two z.val w.val.val (w.val.property.trans z.property.symm)
        (congrArg Subtype.val w.property)).imp (fun h => Subtype.ext (Subtype.ext h))
          (fun h => mem_singleton_iff.mpr (Subtype.ext (Subtype.ext h))))
  rw [count_fibres surj card, Nat.card_coe_set_eq, mul_comm]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {P : Solid W}

theorem at_v (x : Flag P) :
    Nat.card (fibre Flag.v x) = 2 * (through x.v).ncard := by
  apply double Flag.v Flag.f (b P) x _ _ _ (fun _ => rfl) (fun _ => rfl) by_b
  · intro z hz
    exact hz ▸ z.vf
  · exact choose_vf x.v

theorem at_e (x : Flag P) :
    Nat.card (fibre Flag.e x) = 2 * 2 := by
  have size := double Flag.e Flag.v (c P) x (verts x.e)
    (fun z hz => hz ▸ z.ve)
    (fun i hi => by
      obtain ⟨z,h,k⟩ := choose_ve i x.e hi
      exact ⟨z,k,h⟩)
    (fun _ => rfl) (fun _ => rfl) (fun u v h k => by_c u v k h)
  rwa [ends] at size

theorem at_f (x : Flag P) :
    Nat.card (fibre Flag.f x) = 2 * (verts x.f).ncard := by
  apply double Flag.f Flag.v (b P) x _ _ _ (fun _ => rfl) (fun _ => rfl)
    (fun u v h k => by_b u v k h)
  · intro z hz
    exact hz ▸ z.vf
  · intro i hi
    obtain ⟨z,h,k⟩ := choose_vf i x.f hi
    exact ⟨z,k,h⟩

theorem shape {p q : ℕ} (h : Kind P p q) : Shape (flags P) p q :=
  ⟨period _ _ lab_v (fun x => (at_v x).trans (congrArg (2 * ·) (h.2 _))),
    period _ _ lab_e at_e,
    period _ _ lab_f (fun x => (at_f x).trans (congrArg (2 * ·) (h.1 _)))⟩

theorem euler (P : Solid W) : Euler (flags P) := by
  let x := Classical.arbitrary (Flag P)
  have he := (EulerSweep.euler P.poly ⟨_,x.v.property.1⟩).2.2 P.three
  rw [vertex_number P.poly] at he
  unfold Euler Tree.Vtx Tree.Side Tree.E
  rw [(lab_v (P := P)).card, (lab_e (P := P)).card, (lab_f (P := P)).card]
  have v : Nat.card (Vertex P) = (P.body.extremePoints ℝ).ncard := Nat.card_coe_set_eq _
  have f (i : ℕ) : Nat.card (Face P i) = faceNumber P.body i :=
    Nat.card_coe_set_eq {K | IsFace P.body K ∧ dim K = i}
  rw [v, f 1, f 2]
  omega
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Counts

