import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Orientation
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.NetCycle
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.TwoWinds

/-! Sum the oriented triangles in the incidence complex of a net of strips. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Fans

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Shared MatchEdges Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Orientation NetCycle Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open Arche.Lessons.Simplicial.Chains (vtx word E)
open Arche.Lessons.Singular.Space (sp)
open Arche.Lessons.Singular.Chains (HAbs)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]
variable {V : Type} [Fintype V] [LinearOrder V] {K : Arche.Lessons.Simplicial.Chains.Complex V}
  {dim : V → ℕ} {inc : V → V → Prop}

lemma triangle (N : Links.Net K dim inc) {v e t : V} (ve : inc v e) (et : inc e t) :
    ({t,v,e} : Finset V) ∈ K.faces := by
  apply (N.chains _).mpr
  have := N.trans ve et
  simp only [Finset.mem_insert,Finset.mem_singleton]
  grind

lemma telescope {G : Type} [AddCommGroup G] (s : Band) (C : s.Cuts) (f : ℂ → G) :
    ∑ i : s.Occ C, (f ((s.part C i).line (s.part C i).a) -
      f ((s.part C i).line (s.part C i).b)) = 0 := by
  have each (j : Fin 4) :
      ∑ i : Fin (C j).n, (f (s.pt j ((C j).cut i.val)) - f (s.pt j ((C j).cut (i.val+1)))) =
        f (s.pt j (s.lo j)) - f (s.pt j (s.hi j)) := by
    have e := Finset.sum_range_sub' (fun n => f (s.pt j ((C j).cut n))) (C j).n
    rw [← Fin.sum_univ_eq_sum_range] at e
    simpa only [(C j).start,(C j).stop] using e
  rw [Fintype.sum_sigma]
  change ∑ j : Fin 4, ∑ i : Fin (C j).n,
    (f (s.pt j ((C j).cut i.val)) - f (s.pt j ((C j).cut (i.val+1)))) = 0
  simp_rw [each]
  simp [Fin.sum_univ_four,Band.pt,Band.lo,Band.hi]
  abel

variable {ι : Type} {L : Set S} (A : PullNet.Net S ι V L)
abbrev Occ := Σ i, (A.face i).s.Occ (A.divide i)
abbrev seg (o : Occ A) := (A.face o.1).s.part (A.divide o.1) o.2
def start (o : Occ A) := (A.face o.1).trace (seg A o) (seg A o).a
def stop (o : Occ A) := (A.face o.1).trace (seg A o) (seg A o).b
def mid (o : Occ A) := A.label o.1 o.2

lemma pick [Nonempty ι] : Nonempty (Occ A) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let d := A.divide i 0
  have lt : 0 < d.n := by
    by_contra! h
    have e := d.stop
    rw [Nat.eq_zero_of_le_zero h,d.start] at e
    exact (A.face i).s.ab.ne e
  exact ⟨i,0,⟨0,lt⟩⟩

lemma once {o p : Occ A} (f : o.1 = p.1) (e : mid A o = mid A p) : o = p := by
  rcases o with ⟨i,x⟩
  rcases p with ⟨j,y⟩
  change i = j at f
  subst j
  exact congrArg (Sigma.mk i) (A.once i e)

/-- Each cut is a corner of the original net, incident to the one-cell
whose closure is traced between consecutive cuts. -/
structure Incidences (A : PullNet.Net S {t // dim t = 2} V L) (inc : V → V → Prop)
    (corner : S → V) : Prop where
  labels : ∀ i e, e ∈ range (A.label i) ↔ dim e = 1 ∧ inc e i.val
  ld : ∀ o, dim (corner (start A o)) = 0
  rd : ∀ o, dim (corner (stop A o)) = 0
  ne : ∀ o, corner (start A o) ≠ corner (stop A o)
  left : ∀ o, inc (corner (start A o)) (mid A o)
  right : ∀ o, inc (corner (stop A o)) (mid A o)

variable {A : PullNet.Net S {t // dim t = 2} V L} {corner : S → V}
  {H : StripFields.Immersion S R3} (n : Normal H) (N : Links.Net K dim inc)
  (J : Incidences A inc corner)

def flags (n : Normal H) (N : Links.Net K dim inc) (J : Incidences A inc corner) :
    Flags K (Occ A) where
  dim := dim
  F o := o.1.val
  E := mid A
  L := corner ∘ start A
  R := corner ∘ stop A
  sign o := n.weight (A.face o.1)
  nz _ := n.nonzero_weight _
  face o := o.1.2
  edge o := ((J.labels _ _).mp ⟨o.2,rfl⟩).1
  left := J.ld
  right := J.rd
  ne := J.ne
  unique _ _ e h := once A (Subtype.ext e) h
  fst o := triangle N (J.left o) ((J.labels _ _).mp ⟨o.2,rfl⟩).2
  snd o := triangle N (J.right o) ((J.labels _ _).mp ⟨o.2,rfl⟩).2

lemma closed : ∑ o, (flags n N J).spoke o = 0 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_eq_zero
  intro i _
  let f := vtx ℤ ∘ corner ∘ (A.face i).c.symm
  let s := (A.face i).s
  change ∑ j : s.Occ (A.divide i), n.weight (A.face i) •
    (vtx ℤ i.val * (f ((s.part (A.divide i) j).line (s.part (A.divide i) j).a) -
    f ((s.part (A.divide i) j).line (s.part (A.divide i) j).b))) = 0
  rw [← Finset.smul_sum,← Finset.mul_sum,telescope,mul_zero,smul_zero]

lemma cancel {o p : Occ A} (h : o.1 ≠ p.1) (e : mid A o = mid A p) :
    (flags n N J).base o + (flags n N J).base p = 0 := by
  have eq := A.agree _ _ _ _ e
  have alt :
      (n.weight (A.face o.1) = n.weight (A.face p.1) ∧ start A o = stop A p ∧ stop A o = start A p) ∨
      (n.weight (A.face o.1) = -n.weight (A.face p.1) ∧ start A o = start A p ∧ stop A o = stop A p) :=
    n.opposite eq (A.dis _ _ h)
  simp only [Flags.base,flags,Function.comp_apply,e]
  rcases alt with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · rw [a,b,c,← smul_add,sub_add_sub_cancel,sub_self,smul_zero]
  · rw [a,b,c,neg_smul,neg_add_cancel]

variable [T2Space S] [CompactSpace S] [SecondCountableTopology S]

/-- Supply both the geometry and the incidence information of strips.
No choice of orientation, permutation of edges or fundamental class is
part of this input. -/
def Strips (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :=
  ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (K : Arche.Lessons.Simplicial.Chains.Complex V)
    (dim : V → ℕ) (inc : V → V → Prop) (D : Nudge.Drawing (𝓡 2) S)
    (A : PullNet.Net S {t // dim t = 2} V D.lines) (corner : S → V),
    Links.Net K dim inc ∧ Nonempty (sp K ≃ₜ S) ∧ Incidences A inc corner ∧
    ∀ x : S, ∃ i, x ∈ (A.face i).closed

include n in
theorem fundamental [Nonempty S] (strips : Strips S) : Nontrivial (HAbs ℤ S 2) := by
  obtain ⟨V,ft,ord,K,dim,inc,D,A,v,N,⟨f⟩,J,cover⟩ := strips
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨i,_⟩ := cover x
  have : Nonempty {t // dim t = 2} := ⟨i⟩
  have : Nonempty (Occ A) := pick A
  have pl : LinksLocal.Plane (sp K) := by
    intro z
    obtain ⟨U,op,hz,⟨u⟩⟩ := Smooth.plane S (f z)
    exact ⟨f.symm '' U,f.symm.isOpenMap U op,⟨_,hz,f.symm_apply_apply z⟩,
      ⟨(f.symm.image U).symm.trans u⟩⟩
  obtain ⟨sw,inv,h⟩ := StripFields.twins A.label A.once
    (TwoWinds.faces (D := D) A N f J.labels)
  refine (flags n N J).homology ?_ (fun _ hs => LinksRanks.bound pl hs) f
  exact (flags n N J).cycle sw inv (fun o e => (h o).1 (congrArg Sigma.fst e.symm))
    (fun o => cancel n N J (h o).1 (h o).2) (closed n N J)

theorem triangles (strips : Strips S) : Smooth.Triangles S := by
  obtain ⟨V,ft,ord,K,dim,inc,D,A,v,N,⟨f⟩,J,cover⟩ := strips
  refine Smooth.of_strips ⟨V,ft,ord,K,?_,⟨f⟩⟩ (Smooth.plane S)
  intro x
  simp [N.chains]

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Fans
