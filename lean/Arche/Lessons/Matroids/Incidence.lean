import Mathlib
import Arche.Lessons.Matroids.Rado

/-!
The incidence vectors `e_{a(e)} - e_{b(e)}` of the edges of a finite graph over a field: the dimension of
their span and the number of components add up to the number of vertices, a set of edges is independent
exactly when it is a forest, and the dimension over `ℚ` is a rank function.
-/

namespace Arche.Lessons.Matroids.Incidence
open Finset Module Submodule
open Rado (Rank)

section
variable {Edge Vertex : Type} [Fintype Vertex] [DecidableEq Vertex]
  (a b : Edge → Vertex) (Y : Finset Edge)

def edgeRel (x y : Vertex) := ∃ e ∈ Y, a e = x ∧ b e = y
abbrev Comp := Quotient (Relation.EqvGen.setoid (edgeRel a b Y))
def label (x : Vertex) : Comp a b Y := Quotient.mk _ x
noncomputable def cc := Nat.card (Comp a b Y)

omit [Fintype Vertex] [DecidableEq Vertex] in
lemma same (e) (he : e ∈ Y) : label a b Y (a e) = label a b Y (b e) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩)

omit [Fintype Vertex] [DecidableEq Vertex] in
lemma constant {D : Type} (p : Vertex → D) (h : ∀ e ∈ Y, p (a e) = p (b e))
    {x y} (eq : label a b Y x = label a b Y y) : p x = p y := by
  have r : Relation.EqvGen (edgeRel a b Y) x y := Quotient.exact eq
  clear eq
  induction r with
  | rel x y he => obtain ⟨e,hy,rfl,rfl⟩ := he; exact h e hy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

variable (L : Type) [Field L]
def edgeVec (e : Edge) : Vertex → L := Pi.single (a e) 1 - Pi.single (b e) 1
noncomputable def dim := finrank L (span L (edgeVec a b L '' (↑Y : Set Edge)))

lemma rankCount : dim a b Y L + cc a b Y = Fintype.card Vertex := by
  classical
  let : Fintype (Comp a b Y) := Fintype.ofFinite _
  let A : Matrix ↥Y Vertex L := Matrix.of fun e => edgeVec a b L e.val
  have ker (f : Vertex → L) : f ∈ A.mulVecLin.ker ↔ ∀ e ∈ Y, f (a e) = f (b e) := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
    change (∀ e : ↥Y, edgeVec a b L e.val ⬝ᵥ f = 0) ↔ _
    simp only [edgeVec,sub_dotProduct,single_dotProduct,one_mul,sub_eq_zero,Subtype.forall]
  let iso : (Comp a b Y → L) ≃ₗ[L] A.mulVecLin.ker :=
    { toFun := fun f => ⟨f ∘ label a b Y,(ker _).mpr fun e he => congrArg f (same a b Y e he)⟩
      invFun := fun f q => f.val q.out
      left_inv := fun f => funext fun q => congrArg f q.out_eq
      right_inv := fun f => Subtype.ext (funext fun x =>
        constant a b Y f.val ((ker _).mp f.property) (label a b Y x).out_eq)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,← Matrix.finrank_span_range_row,
      ← iso.finrank_eq,finrank_pi,finrank_pi] at h
  unfold dim cc
  rw [Set.image_eq_range,Nat.card_eq_fintype_card]
  exact h

lemma forest : LinearIndepOn L (edgeVec a b L) (↑Y : Set Edge) ↔
    Y.card + cc a b Y = Fintype.card Vertex := by
  rw [← rankCount a b Y L,Nat.add_right_cancel_iff]
  unfold LinearIndepOn dim
  rw [linearIndependent_iff_card_eq_finrank_span,Set.image_eq_range]
  simp [Set.finrank]

end

variable {Edge Vertex : Type} [DecidableEq Edge] [Fintype Vertex] [DecidableEq Vertex]
  (a b : Edge → Vertex)

/-- The rank function of the graph: the dimension over `ℚ` of the span of the incidence vectors. -/
noncomputable def graphicRank : Rank Edge where
  r Y := dim a b Y ℚ
  bound Y := by
    unfold dim
    rw [Set.image_eq_range]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_coe _)
  mono h := Submodule.finrank_mono (span_mono (Set.image_mono (coe_subset.mpr h)))
  sub X Y := by
    unfold dim
    rw [coe_union,Set.image_union,span_union,← Submodule.finrank_sup_add_finrank_inf_eq
      (span ℚ (edgeVec a b ℚ '' (↑X : Set Edge))) (span ℚ (edgeVec a b ℚ '' (↑Y : Set Edge)))]
    apply Nat.add_le_add_left
    exact Submodule.finrank_mono (le_inf
      (span_mono (Set.image_mono (coe_subset.mpr inter_subset_left)))
      (span_mono (Set.image_mono (coe_subset.mpr inter_subset_right))))

end Arche.Lessons.Matroids.Incidence
