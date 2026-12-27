import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Marks
import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Image
import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Darts
import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Hinge


namespace Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Rigidity

open Arche.Lessons.GeoCauchy.Shared
open Arche.Lessons.Polytopes.Shared
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
open Arche.Lessons.GeoCauchy
open Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Shared
open Arche.Lessons.Polytopes.Faces Arche.Lessons.Polytopes.TwoDescriptions
open Equiv
noncomputable section

variable {P : Set E}
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Complete
open Arche.Lessons.Polytopes.Shared2
open Marks

def Cell (S : Set (Vert P)) : Prop :=
  (∃ x y, (edgeGraph P).Adj x y ∧ S = {x,y}) ∨
  ∃ K, Facet P K ∧ S = {v | v.val ∈ K}

lemma large (h : IsPolytope P) {K} (hk : Facet P K) {x y : Vert P} (ne : x ≠ y)
    (e : {v : Vert P | v.val ∈ K} = ({x,y} : Set (Vert P))) : False := by
  have image : K.extremePoints ℝ = Subtype.val '' {v : Vert P | v.val ∈ K} := by
    rw [face_vertices hk.1]
    ext z
    constructor
    · exact fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
  have eq := ((twoDescriptions K).2 (face_polytope h hk.1)).2
  rw [image,e,Set.image_pair,convexHull_pair] at eq
  have d := hk.2
  rw [eq,dim_segment (mt Subtype.ext ne)] at d
  omega

lemma pair (h : IsPolytope P) (x y : Vert P) (ne : x ≠ y) :
    Cell ({x,y} : Set (Vert P)) ↔ (edgeGraph P).Adj x y := by
  refine ⟨?_,fun a => Or.inl ⟨_,_,a,rfl⟩⟩
  rintro (⟨a,b,ab,e⟩|⟨K,hk,e⟩)
  · rcases Set.pair_eq_pair_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ab
    · exact ab.symm
  · exact (large h hk ne e.symm).elim

lemma invariant (hp : IsPolytope P) (dp : dim P = 3) (D : ∀ x : Vert P, Fan x)
    (f : Vert P → E) (hf : Preserves f) (a : Dart P) :
    face D ((rot D * rev P) a) = face D a ∧ mark D f (rev P a) = mark D f a := by
  have hinge := Hinge.hinge hp dp (D a.fst) (D a.snd) (bound D a) (bound D (rev P a))
    (at_ix D a) (at_ix D (rev P a))
  constructor
  · have aux (b : Dart P) : face D (rot D b) = (D b.fst).H (ix D b) := by
      obtain ⟨x,i,hi,rfl⟩ := cases_dart D b
      rw [rot_dart,face]
      change (D x).H (prv (D x).n (ix D (dart (D x) _ (nl hi)))) =
        (D x).H (ix D (dart (D x) i hi))
      rw [ix_dart,ix_dart,show prv (D x).n (nxt (D x).n i) = i by
        unfold nxt; split <;> simp [prv]; omega]
    rw [Perm.mul_apply,aux]
    exact hinge.1.symm
  · unfold mark localMark
    rw [hinge.2 f hf,hinge.2 Subtype.val (fun _ _ _ => rfl)]
    rfl

theorem certificate {Q : Set E} (hp : IsPolytope P) (dp : dim P = 3)
    (hq : IsPolytope Q) (dq : dim Q = 3) (φ : Vert P ≃ Vert Q)
    (inc : ∀ S : Set (Vert P), Cell S ↔ Cell (φ '' S))
    (hf : Preserves (fun x => (φ x).val)) :
    ∃ g : E → E, Isometry g ∧ (∀ x : Vert P, g x.val = (φ x).val) ∧ g '' P = Q := by
  classical
  let : Fintype (Vert P) := ((twoDescriptions P).2 hp).1.fintype
  let D := fun x => (fan hp dp x).some
  let f := fun x => (φ x).val
  have adj (x y : Vert P) : (edgeGraph P).Adj x y ↔ (edgeGraph Q).Adj (φ x) (φ y) := by
    by_cases ne : x = y
    · subst y; simp
    rw [← pair hp x y ne, inc, Set.image_pair, pair hq _ _ (φ.injective.ne ne)]
  have faces (K : Set E) (hk : Facet P K) :
      ∃ L, Facet Q L ∧ ∀ v : Vert P, v.val ∈ K ↔ (φ v).val ∈ L := by
    rcases (inc {v | v.val ∈ K}).mp (.inr ⟨K,hk,rfl⟩) with ⟨x,y,a,e⟩|⟨L,hL,e⟩
    · apply False.elim
      apply large hp hk (φ.symm.injective.ne a.ne)
      rw [← Set.image_pair,← e,φ.symm_image_image]
    · refine ⟨L,hL,fun v => ?_⟩
      change v ∈ {v : Vert P | v.val ∈ K} ↔ φ v ∈ {w : Vert Q | w.val ∈ L}
      rw [← e]; simp
  have iv := invariant hp dp D f hf
  obtain ⟨good,gr⟩ := Darts.good hp dp D (face D) (onto D hp) (fun a => (iv a).1)
  have eq := Marks.equal D good gr f (fun a => (iv a).2)
    (fun x => Image.changes hp dp hq dq φ adj faces hf (D x))
  obtain ⟨g,hg,agree⟩ := (noOpening hp dp D f hf).1 (fun x i hi => (eq x i hi).le)
  refine ⟨g,hg,agree,?_⟩
  have verts : g '' P.extremePoints ℝ = Q.extremePoints ℝ := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [agree ⟨u,hu⟩]
      exact (φ _).property
    · intro hz
      obtain ⟨x,hx⟩ := φ.surjective ⟨z,hz⟩
      exact ⟨_,x.property,(agree x).trans (congrArg Subtype.val hx)⟩
  rw [((twoDescriptions P).2 hp).2,((twoDescriptions Q).2 hq).2,← verts]
  exact hg.affineIsometryOfStrictConvexSpace.toAffineMap.image_convexHull _

end

end Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Rigidity
