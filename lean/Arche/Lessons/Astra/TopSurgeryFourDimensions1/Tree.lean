import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Paths
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Glue
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.FreeGroup.Basic

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree
noncomputable section

open Set Metric Filter Function CategoryTheory
open scoped Topology FundamentalGroupoid
open Arche.Lessons.Astra.TopSurgeryFourDimensions1

open Paths
variable {X J : Type} [TopologicalSpace X]

def stays {x y : X} (p : Path x y) (U : Set X) := ∀ t, p t ∈ U

lemma join_in {x y z : X} {p : Path x y} {q : Path y z} {U : Set X}
    (a : stays p U) (b : stays q U) : stays (p.trans q) U := by
  intro t
  rw [Path.trans_apply]
  split
  · exact a _
  · exact b _

lemma reverse_in {x y : X} {p : Path x y} {U : Set X} (a : stays p U) :
    stays p.symm U := fun _ => a _

/-- An open thickening T of the spanning tree. Each remaining edge
has a neighbourhood B i with two ends in T. The paths in one piece
with given endpoints all agree in the ambient fundamental groupoid. -/
structure Frame (X J : Type) [TopologicalSpace X] where
  o : X
  T : Set X
  B : J → Set X
  oT : o ∈ T
  cover : ∀ x, T ∈ 𝓝 x ∨ ∃ j, B j ∈ 𝓝 x
  disjoint : ∀ j k x, x ∈ B j → x ∈ B k → j = k
  L : J → X
  R : J → X
  a : ∀ j, Path o (L j)
  b : ∀ j, Path o (R j)
  cross : ∀ j, Path (L j) (R j)
  aT : ∀ j, stays (a j) T
  bT : ∀ j, stays (b j) T
  crossB : ∀ j, stays (cross j) (B j)
  side : J → X → Bool
  left : ∀ j, side j (L j) = false
  right : ∀ j, side j (R j) = true
  sep : ∀ j {x y : X} (p : Path x y), stays p (T ∩ B j) → side j x = side j y
  reachT : ∀ x ∈ T, ∃ p : Path o x, stays p T
  reachB : ∀ j x, x ∈ B j → ∃ p : Path (L j) x, stays p (B j)
  overlap : ∀ j x, x ∈ T → x ∈ B j →
    (∃ p : Path (L j) x, stays p (T ∩ B j)) ∨
    (∃ p : Path (R j) x, stays p (T ∩ B j))
  tree : ∀ {x y : X} (p q : Path x y), stays p T → stays q T → arr p = arr q
  strips : ∀ j {x y : X} (p q : Path x y), stays p (B j) → stays q (B j) → arr p = arr q

variable (f : Frame X J)

def loop (j : J) : Path f.o f.o := ((f.a j).trans (f.cross j)).trans (f.b j).symm
def gen (j : J) : FundamentalGroup X f.o := FundamentalGroup.fromArrow (arr (loop f j))
def members (o : Option J) := o.elim f.T f.B
lemma covers : ∀ x, ∃ i, members f i ∈ 𝓝 x := by
  intro x
  rcases f.cover x with m|⟨j,m⟩
  · exact ⟨none,m⟩
  · exact ⟨some j,m⟩

lemma all_reached (x : X) : Nonempty (Path f.o x) := by
  rcases f.cover x with m|⟨j,m⟩
  · obtain ⟨p,_⟩ := f.reachT x (mem_of_mem_nhds m)
    exact ⟨p⟩
  · obtain ⟨p,_⟩ := f.reachB j x (mem_of_mem_nhds m)
    exact ⟨(f.a j).trans p⟩

/-- Access via T, or via T to the left end of a last edge and then
inside the neighbourhood of that edge. -/
inductive Access : ∀ {x : X}, (FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x) → Prop
  | tree {x : X} (p : Path f.o x) (h : stays p f.T) : Access (arr p)
  | edge (j : J) {x : X} (p : Path (f.L j) x) (h : stays p (f.B j)) :
      Access (arr (f.a j) ≫ arr p)

def sameCoset {x : X} (a b : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x) :=
  ∃ g : FreeGroup J, (FreeGroup.lift (gen f) g).toArrow ≫ b = a

variable {f}

lemma same_refl {x : X} (a : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x) :
    sameCoset f a a := by
  refine ⟨1,?_⟩
  rw [map_one]
  exact Category.id_comp _

lemma same_trans {x : X} {a b c : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x}
    (h : sameCoset f a b) (k : sameCoset f b c) : sameCoset f a c := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨v*u,?_⟩
  rw [map_mul]
  change ((FreeGroup.lift (gen f) u).toArrow ≫ (FreeGroup.lift (gen f) v).toArrow) ≫ c = a
  rw [Category.assoc,hv,hu]

lemma same_symm {x : X} {a b : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x}
    (h : sameCoset f a b) : sameCoset f b a := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨u⁻¹,?_⟩
  rw [map_inv]
  change Groupoid.inv (FreeGroup.lift (gen f) u).toArrow ≫ _ = _
  rw [Groupoid.inv_eq_inv,IsIso.inv_hom_id_assoc]

lemma same_post {x y : X} {a b : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x}
    (h : sameCoset f a b) (c : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
    sameCoset f (a ≫ c) (b ≫ c) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,(Category.assoc _ _ _).symm⟩

lemma edge_tree (j : J) {x : X} (p : Path f.o x) (q : Path (f.L j) x)
    (hp : stays p f.T) (hq : stays q (f.B j)) :
    sameCoset f (arr (f.a j) ≫ arr q) (arr p) := by
  rcases f.overlap j x (track p _ hp).2 (track q _ hq).2 with ⟨r,hr⟩|⟨r,hr⟩
  · have u := f.tree ((f.a j).trans r) p
      (join_in (f.aT j) (fun t => (hr t).1)) hp
    have v := f.strips j q r hq (fun t => (hr t).2)
    rw [← u, v, arr_trans]
    exact same_refl _
  · have u := f.tree ((f.b j).trans r) p
      (join_in (f.bT j) (fun t => (hr t).1)) hp
    have v := f.strips j q ((f.cross j).trans r) hq
      (join_in (f.crossB j) (fun t => (hr t).2))
    refine ⟨FreeGroup.of j,?_⟩
    rw [FreeGroup.lift_apply_of]
    change ((arr (f.a j) ≫ arr (f.cross j)) ≫ Groupoid.inv (arr (f.b j))) ≫ arr p = _
    rw [← u, v, arr_trans, arr_trans, Groupoid.inv_eq_inv]
    simp [Category.assoc]

lemma access_eq {x : X} {a b : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x}
    (ha : Access f a) (hb : Access f b) : sameCoset f a b := by
  cases ha with
  | tree p hp =>
    cases hb with
    | tree q hq =>
      rw [f.tree p q hp hq]
      exact same_refl _
    | edge j q hq => exact same_symm (edge_tree j p q hp hq)
  | edge i p hp =>
    cases hb with
    | tree q hq => exact edge_tree i q p hq hp
    | edge j q hq =>
      have e := f.disjoint i j x (track p _ hp).2 (track q _ hq).2
      subst j
      rw [f.strips i p q hp hq]
      exact same_refl _

variable (f)
lemma access_exists (x : X) :
    ∃ a : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x, Access f a := by
  rcases f.cover x with m|⟨j,m⟩
  · obtain ⟨p,hp⟩ := f.reachT x (mem_of_mem_nhds m)
    exact ⟨_,.tree p hp⟩
  · obtain ⟨p,hp⟩ := f.reachB j x (mem_of_mem_nhds m)
    exact ⟨_,.edge j p hp⟩

lemma through {x y : X} (i : Option J) (p : Path x y) (hp : stays p (members f i)) :
    ∃ a : FundamentalGroupoid.mk f.o ⟶ FundamentalGroupoid.mk x,
      Access f a ∧ Access f (a ≫ arr p) := by
  cases i with
  | none =>
    obtain ⟨q,hq⟩ := f.reachT x (track p _ hp).1
    exact ⟨_,.tree q hq,.tree (q.trans p) (join_in hq hp)⟩
  | some j =>
    obtain ⟨q,hq⟩ := f.reachB j x (track p _ hp).1
    refine ⟨_,.edge j q hq,?_⟩
    rw [Category.assoc]
    exact .edge j (q.trans p) (join_in hq hp)

/-- Each piece of a subdivided path costs at most the changes of access
at its two ends. This proves generation even with no edges at all. -/
lemma travel {x y : FundamentalGroupoid X} (g : x ⟶ y) :
    ∀ a b, Access f (x := x.as) a → Access f (x := y.as) b → sameCoset f (a ≫ g) b := by
  refine TauCeti.FundamentalGroupoid.hom_induction (covers f)
    (motive := fun {x y} g => ∀ a b, Access f (x := x.as) a → Access f (x := y.as) b →
      sameCoset f (a ≫ g) b) ?_ ?_ ?_ g
  · intro x y g h a b ha hb
    have k := same_post (same_symm (h b a hb ha)) (Groupoid.inv g)
    rw [Category.assoc,Groupoid.inv_eq_inv,IsIso.hom_inv_id,Category.comp_id] at k
    rwa [Groupoid.inv_eq_inv]
  · intro x y z g k u v a b ha hb
    obtain ⟨c,hc⟩ := access_exists f y.as
    rw [← Category.assoc]
    exact same_trans (same_post (u a c ha hc) k) (v c b hc hb)
  · intro i x y p hp a b ha hb
    obtain ⟨c,hc,hd⟩ := through f i p hp
    exact same_trans (same_post (access_eq ha hc) (arr p)) (access_eq hd hb)

theorem generate : Surjective (FreeGroup.lift (gen f)) := by
  intro g
  have he : Access f (𝟙 (FundamentalGroupoid.mk f.o)) :=
    .tree (Path.refl _) (fun _ => f.oT)
  obtain ⟨w,hw⟩ := travel f g.toArrow _ _ he he
  rw [Category.comp_id,Category.id_comp] at hw
  exact ⟨w,congrArg FundamentalGroup.fromArrow hw⟩

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Tree
