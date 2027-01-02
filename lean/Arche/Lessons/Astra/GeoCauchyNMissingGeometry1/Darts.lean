import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Shared
import Arche.Lessons.GeoCauchy.Count
import Arche.Lessons.Polytopes.Balinski
import Arche.Lessons.Polytopes.Football

namespace Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Darts
open Set Equiv Equiv.Perm
open Arche.Lessons.Graphs.Genus
open Arche.Lessons.GeoCauchy Arche.Lessons.GeoCauchy.Shared
open Arche.Lessons.Polytopes Arche.Lessons.Polytopes.Shared
open Arche.Lessons.Polytopes.Shared2 Arche.Lessons.Polytopes.Faces
open Arche.Lessons.Polytopes.TwoDescriptions
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
open Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Shared

noncomputable section

lemma rep_fixed {A : Type*} (p : Perm A) (a : A) : rep p (rep p a) = rep p a :=
  congrArg Quotient.out (Quotient.out_eq (Quotient.mk (SameCycle.setoid p) a))

-- An invariant surjection assigns at least one cycle to each label.
lemma count {A B : Type*} [Fintype A] [DecidableEq A] (p : Perm A) (f : A → B)
    (S : Set B) (surj : ∀ b ∈ S, ∃ a, f a = b) (inv : ∀ a, f (p a) = f a) :
    S.ncard ≤ z p := by
  let R := Finset.univ.image (rep p)
  have covers : S ⊆ f '' (R : Set A) := by
    intro b hb
    obtain ⟨a,rfl⟩ := surj b hb
    refine ⟨rep p a, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    obtain ⟨n,hn⟩ := ((same p _ _).mp (rep_fixed p a)).symm.exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Perm.mul_apply,inv,ih]
  exact (ncard_le_ncard covers (R.finite_toSet.image f)).trans
    ((ncard_image_le R.finite_toSet).trans (ncard_coe_finset R).le)

variable {P : Set E}

def side (a : Dart P) : Set E := segment ℝ a.fst.val a.snd.val

lemma side_rev (a : Dart P) : side (rev P a) = side a := segment_symm _ _ _

lemma eq_at (a b : Dart P) (e : side a = side b) (h : a.fst = b.fst) : a = b := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext h
  apply Subtype.ext
  have adj : Adj P a.fst.val b.snd.val := by rw [h]; exact b.adj
  exact edge_inj a.snd.property a.adj adj (e.trans (by unfold side; rw [h]))

lemma ends (a b : Dart P) (e : side a = side b) : a = b ∨ a = rev P b := by
  have m : a.fst.val ∈ side b := e ▸ (show a.fst.val ∈ side a from left_mem_segment ℝ _ _)
  rcases (mem_extremePoints_iff_forall_segment.mp a.fst.property).2
    b.fst.val b.fst.property.1 b.snd.val b.snd.property.1 m with h|h
  · exact Or.inl (eq_at a b e (Subtype.ext h.symm))
  · exact Or.inr (eq_at a (rev P b) (e.trans (side_rev b).symm) (Subtype.ext h.symm))

lemma exists_edge (h : IsPolytope P) (K : Set E) (hk : IsFace P K) (e : dim K = 1) :
    ∃ a : Dart P, side a = K := by
  obtain ⟨v,hv,_⟩ := Sections.highest (face_polytope h hk) hk.1 0
  rw [face_vertices hk] at hv
  obtain ⟨w,hw,ne,rfl⟩ := DehnSommerville.edge_ends h hv.1 (K := K) ⟨hk,e,hv.2⟩
  exact ⟨⟨(⟨v,hv.1⟩,⟨w,hw⟩),ne.symm,hk⟩,rfl⟩

lemma graph [Finite (Vert P)] (D : ∀ x : Vert P, Fan x) : Count.IsGraph (rot D) (rev P) := by
  constructor
  · exact fun a h => a.fst_ne_snd ((cycle D _ _).mp h)
  · exact fun a b h k => SimpleGraph.Dart.ext _ _ (Prod.ext ((cycle D _ _).mp h)
      ((cycle D _ _).mp k))

variable [Fintype (Vert P)] [DecidableEq (Vert P)] [DecidableRel (edgeGraph P).Adj]

lemma edges (h : IsPolytope P) : z (rev P) = faceNumber P 1 := by
  unfold z num faceNumber
  rw [← ncard_coe_finset]
  apply Set.ncard_congr (fun a _ => side a)
  · exact fun a _ => ⟨a.adj.2,dim_segment a.adj.1⟩
  · intro a b ha hb e
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    rcases ends _ _ e with eq|eq
    · exact eq
    · have r : (rev P).SameCycle (rep (rev P) a) (rep (rev P) b) := by
        rw [eq]
        exact (SameCycle.refl _ _).apply_left
      simpa only [rep_fixed] using (same _ _ _).mpr r
  · intro K hk
    obtain ⟨a,rfl⟩ := exists_edge h K hk.1 hk.2
    refine ⟨rep (rev P) a, Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩
    obtain ⟨i,hi⟩ := ((same _ _ _).mp (rep_fixed (rev P) a)).symm.exists_nat_pow_eq
    rw [← hi]
    clear hi
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Perm.mul_apply,side_rev,ih]

lemma labels (h : IsPolytope P) (d : dim P = 3) (D : ∀ x : Vert P, Fan x)
    (f : Dart P → Dart P) (fs : ∀ a, f (rot D a) = f a)
    (fa : ∀ a, f (rev P a) = f a) : num f ≤ 1 := by
  have at_vertex (a b : Dart P) (eq : a.fst = b.fst) : f a = f b :=
    invariant fs ((cycle D _ _).mpr eq)
  have along {u v : Vert P} (p : (edgeGraph P).Walk u v) :
      ∀ a b : Dart P, a.fst = u → b.fst = v → f a = f b := by
    induction p with
    | nil => exact fun a b hu hv => at_vertex _ _ (hu.trans hv.symm)
    | @cons x y z e p ih =>
      let c : Dart P := ⟨(x,y),e⟩
      intro a b hu hv
      exact (at_vertex a c hu).trans ((fa c).symm.trans (ih (rev P c) b rfl hv))
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
  have conn := Balinski.balinski h (by omega) ∅ (by simp)
  have r := (conn ⟨a.fst,by simp⟩ ⟨b.fst,by simp⟩).map
    (SimpleGraph.Embedding.induce (∅ : Set (Vert P))ᶜ (G := edgeGraph P)).toHom
  obtain ⟨p⟩ := r
  exact along p a b rfl rfl

theorem good (h : IsPolytope P) (d : dim P = 3) (D : ∀ x : Vert P, Fan x)
    (face : Dart P → Set E) (surj : ∀ K, Facet P K → ∃ a, face a = K)
    (inv : ∀ a, face ((rot D * rev P) a) = face a) :
    Count.Good (rot D) (rev P) ∧ Count.IsGraph (rot D) (rev P) := by
  refine ⟨?_,graph D⟩
  intro f fs fa
  have conn := labels h d D f fs fa
  have ne : P.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, dim, vectorSpan_empty, finrank_bot] at d
    omega
  have eu := (EulerSweep.euler h ne).2.2 d
  have ed := edges h
  have dt := pairs (rev P) (by ext a : 1; rw [pow_two,Perm.mul_apply]; rfl)
    (fun a e => a.snd_ne_fst (congrArg (fun b : Dart P => b.fst) e))
  have verts : faceNumber P 0 ≤ z (rot D) := by
    rw [Football.vertex_number h]
    apply count _ (fun a : Dart P => a.fst.val)
    · intro v hv
      let x : Vert P := ⟨v,hv⟩
      exact ⟨dart (D x) 0 (by have := (D x).three; omega),rfl⟩
    · intro a
      exact congrArg Subtype.val ((cycle D _ _).mp ((SameCycle.refl _ _).apply_left))
  have facets : faceNumber P 2 ≤ z (rot D * rev P) := count _ face _ surj inv
  omega

end
end Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Darts
