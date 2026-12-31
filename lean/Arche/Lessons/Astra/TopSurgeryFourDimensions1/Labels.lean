import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Labels
noncomputable section

open Set Metric Filter Function CategoryTheory
open scoped Topology FundamentalGroupoid
open Arche.Lessons.Astra.TopSurgeryFourDimensions1

open Paths Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree
variable {X J : Type} [TopologicalSpace X] (f : Frame X J)

/-- Changes of label count a traversal from left to right with sign +1.
On the strip the label can jump, but on its overlap with T it is
constant along paths. -/
def tag : Option J → X → FreeGroup J
  | none, _ => 1
  | some j, x => if f.side j x then FreeGroup.of j else 1

def words (i : Option J) : FundamentalGroupoid (members f i) ⥤ SingleObj (FreeGroup J) :=
  SingleObj.differenceFunctor (fun a => tag f i a.as.val)

lemma compatible (i j : Option J) :
    FundamentalGroupoid.map (ContinuousMap.inclusion
      (inter_subset_left : members f i ∩ members f j ⊆ members f i)) ⋙ words f i =
    FundamentalGroupoid.map (ContinuousMap.inclusion
      (inter_subset_right : members f i ∩ members f j ⊆ members f j)) ⋙ words f j := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b γ
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    change tag f i b.as.val * (tag f i a.as.val)⁻¹ = tag f j b.as.val * (tag f j a.as.val)⁻¹
    cases i <;> cases j
    · rfl
    · rename_i j
      have h := f.sep j (p.map continuous_subtypeVal) (fun t => (p t).property)
      change f.side j a.as.val = f.side j b.as.val at h
      simp [tag,h]
    · rename_i k
      have h := f.sep k (p.map continuous_subtypeVal) (fun t =>
        ⟨(p t).property.2,(p t).property.1⟩)
      change f.side k a.as.val = f.side k b.as.val at h
      simp [tag,h]
    · rename_i i j
      have e := f.disjoint i j a.as.val a.as.property.1 a.as.property.2
      subst j
      rfl

def glued := TauCeti.FundamentalGroupoid.glue (covers f) (words f) (compatible f)

theorem read_path (i : Option J) {x y : X} (p : Path x y) (hp : stays p (members f i)) :
    (glued f).map (arr p) = (tag f i y * (tag f i x)⁻¹ : FreeGroup J) := by
  obtain ⟨hx,hy⟩ := track p _ hp
  let a : members f i := ⟨x,hx⟩
  let b : members f i := ⟨y,hy⟩
  let q : Path a b := ⟨⟨fun t => ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩
  exact congrArg (fun G : FundamentalGroupoid (members f i) ⥤ SingleObj (FreeGroup J) =>
    (G.map (arr q) : FreeGroup J))
    (TauCeti.FundamentalGroupoid.map_subtypeVal_comp_glue (covers f) (words f) (compatible f) i)

def read : FundamentalGroup X f.o →* FreeGroup J where
  toFun g := (glued f).map g.toArrow
  map_one' := (glued f).map_id _
  map_mul' g h := (glued f).map_comp h.toArrow g.toArrow

theorem read_generator (j : J) : read f (gen f j) = FreeGroup.of j := by
  change (glued f).map (arr (loop f j)) = _
  unfold loop
  rw [arr_trans,arr_trans,Functor.map_comp,Functor.map_comp,SingleObj.comp_as_mul,
    SingleObj.comp_as_mul,read_path f none _ (f.aT j), read_path f (some j) _ (f.crossB j),
    read_path f none _ (reverse_in (f.bT j))]
  simp only [tag,f.left,f.right,Bool.false_eq_true,ite_false,ite_true,inv_one]
  change (1 : FreeGroup J) * (FreeGroup.of j * 1) = _
  simp

theorem independent : Injective (FreeGroup.lift (gen f)) := by
  apply LeftInverse.injective (g := read f)
  intro w
  exact (FreeGroup.lift_unique ((read f).comp (FreeGroup.lift (gen f)))
    (f := FreeGroup.of) (fun j => by simp [read_generator]) (x := w)).trans
      (FreeGroup.lift_of_apply w)

/-- The free group on the edges outside T, with its specified basis. -/
def basis : FreeGroup J ≃* FundamentalGroup X f.o :=
  MulEquiv.ofBijective (FreeGroup.lift (gen f)) ⟨independent f,generate f⟩

theorem basis_of (j : J) : basis f (FreeGroup.of j) = gen f j :=
  FreeGroup.lift_apply_of

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Labels
