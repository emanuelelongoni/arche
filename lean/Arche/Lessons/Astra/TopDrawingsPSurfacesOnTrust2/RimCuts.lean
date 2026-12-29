import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.SheetDisc

/-! Division of the boundary of an actual strip at a finite set of vertices. Each nondegenerate interval is traversed once, even when one or both of the vertical sides collapse. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RimCuts

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves MatchEdges Shared Windows SheetDisc Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]
  (T : Sheet M) (V : Set M)

def mark (j : Fin 4) (t : ℝ) := T.c.symm (T.s.pt j t)
def interval (j : Fin 4) := Icc (T.s.lo j) (T.s.hi j)

lemma inj (j : Fin 4) : InjOn (mark T j) (interval T j) := by
  intro t ht u hu e
  have eq := T.c.symm.injOn (T.target (T.s.along _ ht).1) (T.target (T.s.along _ hu).1) e
  exact (T.s.read j t).symm.trans ((congrArg (Band.param j) eq).trans (T.s.read j u))

def Tips := ∀ j, mark T j (T.s.lo j) ∈ V ∧ mark T j (T.s.hi j) ∈ V
def Clean (p : T.s.Segment) :=
  T.trace p p.a ∈ V ∧ T.trace p p.b ∈ V ∧ ∀ t ∈ Ioo p.a p.b, T.trace p t ∉ V
def Divides (C : T.s.Cuts) := ∀ i, Clean T V (T.s.part C i)

lemma split (fin : V.Finite) (tips : Tips T V) : ∃ C, Divides T V C := by
  have one (j : Fin 4) :
      ∃ D : T.s.Division j, (∀ i ≤ D.n, mark T j (D.cut i) ∈ V) ∧
        ∀ i < D.n, ∀ t ∈ Ioo (D.cut i) (D.cut (i+1)), mark T j t ∉ V := by
    let S := interval T j ∩ mark T j ⁻¹' V
    have fs : S.Finite := (fin.subset (show mark T j '' S ⊆ V by
      rintro _ ⟨_,h,rfl⟩; exact h.2)).of_finite_image ((inj T j).mono inter_subset_left)
    have l : IsLeast S (T.s.lo j) :=
      ⟨⟨left_mem_Icc.mpr (T.s.order _),(tips _).1⟩,fun _ h => h.1.1⟩
    have r : IsGreatest S (T.s.hi j) :=
      ⟨⟨right_mem_Icc.mpr (T.s.order _),(tips _).2⟩,fun _ h => h.1.2⟩
    obtain ⟨n,u,a,b,m,h⟩ := Window.sorted fs l r
    refine ⟨⟨n,u,a,b,fun i hi => (h i hi).1⟩,fun i hi => (m i hi).2,?_⟩
    intro i hi t ht e
    exact (h i hi).2 t ht ⟨⟨(m i (Nat.le_of_lt hi)).1.1.trans ht.1.le,
      ht.2.le.trans (m (i+1) hi).1.2⟩,e⟩
  choose C mem gap using one
  exact ⟨C,fun ⟨j,i⟩ => ⟨mem j _ i.isLt.le,mem j _ i.isLt,gap j _ i.isLt⟩⟩

lemma between (s : Band) {j : Fin 4} (D : s.Division j) {t : ℝ}
    (ht : t ∈ Ioo (s.lo j) (s.hi j)) :
    ∃ i : Fin D.n, t ∈ Icc (D.cut i.val) (D.cut (i.val+1)) := by
  have hi : ∃ k, k ≤ D.n ∧ t < D.cut k := ⟨_,le_rfl,by rw [D.stop]; exact ht.2⟩
  obtain ⟨le,lt⟩ := Nat.find_spec hi
  cases e : Nat.find hi with
  | zero =>
    rw [e,D.start] at lt
    exact (lt.asymm ht.1).elim
  | succ i =>
    rw [e] at le lt
    refine ⟨⟨i,le⟩,le_of_not_gt (fun h => ?_),lt.le⟩
    exact Nat.find_min hi (show i < Nat.find hi by rw [e]; omega) ⟨by omega,h⟩

lemma edge_at {C : T.s.Cuts} (tips : Tips T V) {x} (hx : x ∈ rimSet T) (out : x ∉ V) :
    ∃ i, x ∈ T.edge (T.s.part C i) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨j,t,ht,rfl⟩ := SheetDisc.rim _ hz
  have lt : t ∈ Ioo (T.s.lo j) (T.s.hi j) := by
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_,lt_of_le_of_ne ht.2 fun e => ?_⟩
    · subst t; exact out (tips j).1
    · subst t; exact out (tips j).2
  obtain ⟨i,m⟩ := between _ (C j) lt
  exact ⟨⟨j,i⟩,t,m,rfl⟩

def which (s : Band) (z : ℂ) : Fin 4 :=
  if z.re = s.a then 3 else if z.re = s.b then 1 else if z.im = s.l z.re then 0 else 2

lemma read_side (s : Band) {j : Fin 4} {t : ℝ} (h : t ∈ Ioo (s.lo j) (s.hi j)) :
    which s (s.pt j t) = j := by
  fin_cases j
  · have m : t ∈ Ioo s.a s.b := h
    simp [which,Band.pt,m.1.ne',m.2.ne]
  · simp [which,Band.pt,s.ab.ne']
  · have m : -t ∈ Ioo s.a s.b := ⟨lt_neg.mp h.2,neg_lt.mp h.1⟩
    simp [which,Band.pt,m.1.ne',m.2.ne,(s.gap _ m).ne']
  · simp [which,Band.pt]

lemma order {s : Band} {j} (D : s.Division j) (i k : Fin D.n)
    {t : ℝ} (a : t ∈ Ioo (D.cut i.val) (D.cut (i.val+1)))
    (b : t ∈ Ioo (D.cut k.val) (D.cut (k.val+1))) : i = k := by
  apply Fin.ext
  rcases lt_trichotomy i.val k.val with l|e|l
  · exact (a.2.not_ge ((D.mono.monotoneOn i.isLt k.isLt.le l).trans b.1.le)).elim
  · exact e
  · exact (b.2.not_ge ((D.mono.monotoneOn k.isLt i.isLt.le l).trans a.1.le)).elim

lemma unmarked {p : T.s.Segment} (h : Clean T V p) {x : M}
    (m : x ∈ T.edge p) (e : x ∉ V) :
    ∃ t ∈ Ioo p.a p.b, T.trace p t = x := by
  rcases m with ⟨t,ht,rfl⟩
  refine ⟨t,⟨lt_of_le_of_ne ht.1 fun b => ?_,lt_of_le_of_ne ht.2 fun b => ?_⟩,rfl⟩
  · subst t; exact e h.1
  · subst t; exact e h.2.1

variable [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M]

lemma once {C : T.s.Cuts} (cuts : Divides T V C) :
    Injective (fun i => T.edge (T.s.part C i)) := by
  intro i j e
  let p := T.s.part C i
  let q := T.s.part C j
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr p.ab
  have m : T.trace p t ∈ T.edge q := e.subset (show T.trace p t ∈ T.edge p from
    ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
  obtain ⟨u,hu,eq⟩ := unmarked T V (cuts j) m ((cuts i).2.2 t ht)
  have f : q.line u = p.line t := T.c.symm.injOn
    (T.at_edge (Ioo_subset_Icc_self hu)) (T.at_edge (Ioo_subset_Icc_self ht)) eq
  have a : j.1 = i.1 := (read_side _ (q.regular hu)).symm.trans
    ((congrArg (which T.s) f).trans (read_side _ (p.regular ht)))
  have b : u = t := by
    have r := congrArg (Band.param j.1) f
    change Band.param j.1 (T.s.pt j.1 u) = Band.param j.1 (p.line t) at r
    rw [T.s.read,a] at r
    exact r.trans (p.read _)
  subst u
  change t ∈ Ioo ((C i.1).cut i.2.val) ((C i.1).cut (i.2.val+1)) at ht
  change t ∈ Ioo ((C j.1).cut j.2.val) ((C j.1).cut (j.2.val+1)) at hu
  rcases i with ⟨k,i⟩
  rcases j with ⟨l,j⟩
  change l = k at a
  subst l
  exact congrArg (Sigma.mk k) (order (C k) _ _ ht hu)

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RimCuts
