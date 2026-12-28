import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeCells
import Arche.Lessons.SurfaceWords.SidePaths

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeGraph
noncomputable section

open Edge EdgeGeometry EdgeTree EdgeAttach EdgeCells
open Quiver (HasInvolutiveReverse)
open Arche.Lessons.SurfaceWords.VanKampen Arche.Lessons.SurfaceWords.PathValues
open Arche.Lessons.SurfaceWords.SideGraph Arche.Lessons.SurfaceWords.SidePaths
open Arche.Lessons.SurfaceWords.DiscAttached Arche.Lessons.SurfaceWords.Discs
open Arche.Lessons.Cells.Complex (CW)
open MulOpposite
open scoped unitInterval

variable {V : Type} [Quiver.{1} V] [HasInvolutiveReverse V]
variable {v : V} {S : Type} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Label (v : V) (S : Type) := {a // a ≠ v} ⊕ S
abbrev Branch (v : V) := ∀ a : {a // a ≠ v}, Σ b : V, b ⟶ a.val

def dart (T : Tree v S) (B : Branch v) : Label v S → Dart V
  | .inl a => ⟨(B a).1,a.val,(B a).2⟩
  | .inr i => T.chord i

def arcs (T : Tree v S) (B : Branch v) (g : Drawing V X) (p : Label v S × I) : X :=
  g.edge (dart T B p.1).2.2 p.2

/-- Geometric graph data only: orient each tree edge towards its child.
The lines with those labels and the chords give the quotient topology
and meet only at endpoints. Include the graph with just one point. -/
def Realizes (T : Tree v S) (g : Drawing V X) : Prop :=
  letI : TopologicalSpace (Label v S) := ⊥
  Function.Injective g.pt ∧ ∃ B : Branch v,
    (∀ a, (T.t (B a).1).cons (B a).2 = T.t a.val) ∧
    ((Edges (arcs T B g) ∧ g.pt v ∈ verts (arcs T B g)) ∨
      (IsEmpty (Label v S) ∧ Subsingleton X))

def letter : Label v S → (FreeGroup S)ᵐᵒᵖ
  | .inl _ => 1
  | .inr i => op (FreeGroup.of i)

lemma around_path (T : Tree v S) (g : Drawing V X) (d : Dart V) :
    g.loop (around T.t d) =
      cls ((g.run (T.t d.1)).trans ((g.edge d.2.2).trans (g.run (T.t d.2.1)).symm)) := by
  apply congrArg FundamentalGroup.fromPath
  change g.read (around T.t d) = _
  rw [around, wrap, g.read_comp, g.read_comp, g.read_edge, g.read_rev]
  rfl

/-- Use path values on the graph to verify the free-basis input of
Step 3. In one direction read chords and ignore tree edges. In the
other compare rules on paths by comparing them on all edges. -/
theorem graph_free [PathConnectedSpace X] {T : Tree v S} {g : Drawing V X}
    (h : Realizes T g) : T.GraphFree g := by
  classical
  let : TopologicalSpace (Label v S) := ⊥
  let : DiscreteTopology (Label v S) := ⟨rfl⟩
  obtain ⟨inj,B,ext,geom⟩ := h
  obtain ⟨Φ, phi⟩ : ∃ Φ : Val X (FreeGroup S)ᵐᵒᵖ,
      ∀ a, Φ.val (g.edge (dart T B a).2.2) = letter a := by
    rcases geom with ⟨geom,_⟩ | ⟨empty,_⟩
    · obtain ⟨Ψ,hΨ⟩ := exists_val geom letter
      exact ⟨Ψ, fun a => (Ψ.congr (p := g.edge (dart T B a).2.2) (q := edge geom.quot.continuous a) (fun _ => rfl)).trans (hΨ a)⟩
    · exact ⟨cob 1, fun a => (empty.false a).elim⟩
  have flat (a : V) : Φ.val (g.run (T.t a)) = 1 := by
    induction a using (measure fun x => (T.t x).length).wf.induction with
    | h a ih =>
      by_cases ha : a = v
      · rw [ha,T.root,Drawing.run,Φ.refl]
      let y : {x // x ≠ v} := ⟨a, ha⟩
      have step : (T.t (B y).1).cons (B y).2 = T.t a := ext y
      have smaller : (T.t (B y).1).length < (T.t a).length := by
        rw [← step, Quiver.Path.length_cons]; exact Nat.lt_succ_self _
      have plain : Φ.val (g.edge (B y).2) = 1 := phi (.inl y)
      rw [← step,Drawing.run,Φ.trans,ih _ smaller,plain,one_mul]
  let read := homOf Φ (g.pt v)
  let gen := FreeGroup.lift fun i => g.loop (T.basic i)
  have read_gen (i : S) : read (g.loop (T.basic i)) = FreeGroup.of i := by
    have ch : Φ.val (g.edge (T.chord i).2.2) = op (FreeGroup.of i) := phi (.inr i)
    unfold read Tree.basic
    rw [around_path, homOf_cls, Φ.trans, Φ.trans, Φ.symm, flat, flat, ch]
    simp
  obtain ⟨d,hd⟩ := exists_ways (g.pt v)
  let D := valOf d (MonoidHom.id _)
  have eval (p : Path (g.pt v) (g.pt v)) : D.val p = op (cls p) :=
    valOf_loop d hd _ p
  let z : X → (FundamentalGroup X (g.pt v))ᵐᵒᵖ :=
    Function.extend g.pt (fun a => D.val (g.run (T.t a))) 1
  have zv (a : V) : z (g.pt a) = D.val (g.run (T.t a)) := inj.extend_apply _ _ _
  let M : Val X (FundamentalGroup X (g.pt v))ᵐᵒᵖ :=
    { val p := op (gen (unop (Φ.val p)))
      homotopic k := by rw [Φ.homotopic k]
      trans p q := by rw [Φ.trans, unop_mul, map_mul, op_mul] }
  have same (a : Label v S) :
      M.val (g.edge (dart T B a).2.2) = (gauge D z).val (g.edge (dart T B a).2.2) := by
    have rhs (e : Dart V) : (gauge D z).val (g.edge e.2.2) = op (g.loop (around T.t e)) := by
      rw [around_path, ← eval, D.trans, D.trans, D.symm]
      simp only [Arche.Lessons.SurfaceWords.SidePaths.gauge,zv,mul_assoc]
    rw [rhs]
    change op (gen (unop (Φ.val _))) = _
    rw [phi]
    cases a with
    | inr i => exact congrArg op (FreeGroup.lift_apply_of)
    | inl a =>
      have trivial : g.loop (around T.t (dart T B (.inl a))) = 1 :=
        congrArg (g.send (F := []) (by simp [Drawing.Kills]) v) (T.branch _ (ext a))
      rw [trivial]
      exact congrArg op (map_one gen)
  have inv (p : Path (g.pt v) (g.pt v)) : gen (read (cls p)) = cls p := by
    have h : M.val p = (gauge D z).val p := by
      rcases geom with ⟨geom,m⟩ | ⟨_,sub⟩
      · refine val_unique geom (fun a => ?_) m m p
        exact (M.congr (p := edge geom.quot.continuous a) (q := g.edge (dart T B a).2.2) (fun _ => rfl)).trans
          ((same a).trans ((gauge D z).congr (q := edge geom.quot.continuous a) (fun _ => rfl)))
      · rw [M.const p (g.pt v) (fun _ => sub.elim _ _),
          (gauge D z).const p (g.pt v) (fun _ => sub.elim _ _)]
    have base : z (g.pt v) = 1 := by rw [zv,T.root,Drawing.run,D.refl]
    apply op_injective
    change M.val p = _
    rw [h]
    simp only [Arche.Lessons.SurfaceWords.SidePaths.gauge,base,eval,one_mul,inv_one,mul_one]
  refine ⟨MonoidHom.toMulEquiv read gen ?_ ?_, read_gen⟩
  · refine MonoidHom.ext fun x => ?_
    obtain ⟨p,rfl⟩ := cls_surj x
    exact inv p
  · refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply]
    unfold gen
    rw [FreeGroup.lift_apply_of]
    exact read_gen i

/-- The actual geometry for the two cases of the theorem, with a choice
of spanning tree. Each stage attaches a closed disc along a listed word. -/
inductive Gluing (T : Tree v S) :
    ∀ {X : Type} [TopologicalSpace X], Drawing V X → List (Face V) → Prop
  | graph {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (g : Drawing V X) :
      Realizes T g → Gluing T g []
  | attach {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
      {g : Drawing V Y} {F : List (Face V)} {a : V} (w : Walk a a)
      {i : Y → X} {Φ : Disc → X} {p : Path (g.pt a) (g.pt a)}
      (same : p.Homotopic (g.run w)) (h : Attached p i Φ) :
      Gluing T g F → Gluing T (g.map ⟨i,h.ci⟩) (⟨a,w⟩::F)

lemma built {T : Tree v S} {g : Drawing V X} {F : List (Face V)} (b : Gluing T g F) :
    Built T g F := by
  induction b with
  | graph g h => exact .graph g (graph_free h)
  | attach w same h _ ih => exact .attach w same h ih

/-- For triangles we can even restrict the two-for-one move to the
first two sides of the listed word, leaving the other moves derivable. -/
inductive Short (F : List (Face V)) : ∀ {a b : V}, Walk a b → Walk a b → Prop
  | refl {a b : V} (p : Walk a b) : Short F p p
  | symm {a b : V} {p q : Walk a b} : Short F p q → Short F q p
  | trans {a b : V} {p q r : Walk a b} : Short F p q → Short F q r → Short F p r
  | comp {a b c : V} {p q : Walk a b} {r s : Walk b c} :
      Short F p q → Short F r s → Short F (p.comp r) (q.comp s)
  | A {a b : V} (e : a ⟶ b) : Short F (e.toPath.comp (Quiver.reverse e).toPath) .nil
  | triangle {a b : V} (p : Walk a b) (e : b ⟶ a) :
      p.length = 2 → (⟨a,p.cons e⟩ : Face V) ∈ F → Short F p (Quiver.reverse e).toPath

variable {F : List (Face V)} {a b : V}

lemma Short.cancel (p : Walk a b) : Short F (p.comp p.reverse) .nil := by
  induction p with
  | nil => exact .refl _
  | cons p e ih =>
    change Short F ((p.comp e.toPath).comp ((Quiver.reverse e).toPath.comp p.reverse)) _
    rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_assoc p]
    exact (((Short.refl p).comp (.A e)).comp (.refl _)).trans ih

lemma Short.cancel' (p : Walk a b) : Short F (p.reverse.comp p) .nil := by
  simpa only [Quiver.Path.reverse_reverse] using (Short.cancel (F := F) p.reverse)

lemma Short.erase (tri : ∀ w ∈ F, w.2.length = 3) (w : Walk a a)
    (hw : (⟨a,w⟩ : Face V) ∈ F) : Short F w .nil := by
  have len : w.length = 3 := tri _ hw
  cases w with
  | nil => exact .refl _
  | cons p e =>
    rw [Quiver.Path.length_cons] at len
    have finish := Short.A (F := F) (Quiver.reverse e)
    rw [Quiver.reverse_reverse] at finish
    exact ((Short.triangle p e (by omega) hw).comp (.refl e.toPath)).trans finish

lemma Short.split {p : Walk a b} {q : Walk b a} (h : Short F (p.comp q) .nil) :
    Short F p q.reverse := by
  have k := ((Short.refl p).comp (Short.cancel (F := F) q).symm)
  rw [← Quiver.Path.comp_assoc] at k
  simpa only [Quiver.Path.nil_comp,Quiver.Path.comp_nil] using k.trans (h.comp (.refl _))

theorem triangles (tri : ∀ w ∈ F, w.2.length = 3) (p q : Walk a b) :
    Steps F p q ↔ Short F p q := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact ih.comp ih'
    | A => exact .A _
    | B l r u v mem eq =>
      have k := (Short.erase tri (l.comp r) mem).split
      have m := ((Short.refl r).comp k).trans (Short.cancel r)
      rw [eq] at m
      simpa only [Quiver.Path.reverse_reverse] using m.split
  · intro h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact ih.comp ih'
    | A => exact .A _
    | triangle p e _ mem =>
      exact .B .nil (p.cons e) _ _ (by simpa using mem) (by
        rw [Quiver.Path.comp_nil,Quiver.Path.reverse_toPath,Quiver.reverse_reverse]; rfl)

/-- All three conclusions. The first applies directly to a graph with
discs and the second to any CW realization whose two-skeleton has this
description, in particular the simplices of dimension at most two with
the triangular face words. Complete gives surjectivity on paths and the
two-way homotopy criterion for every pair of vertices. -/
theorem certificate (T : Tree v S) (X : Type) [TopologicalSpace X] :
    (∀ (g : Drawing V X) (F : List (Face V)), Gluing T g F → g.Complete F) ∧
    ∀ (C : CW.{0,0} X) (g : Drawing V (C.sk 3)) (F : List (Face V)),
      Gluing T g F →
        let G := g.map (EdgeCells.incl (C.sk 3))
        G.Complete F ∧ ((∀ w ∈ F, w.2.length = 3) →
          ∀ a b (p q : Walk a b), (G.run p).Homotopic (G.run q) ↔ Short F p q) := by
  refine ⟨fun _ _ h => edge_paths (built h), fun C _ _ h => ?_⟩
  have full := simplicial C (built h)
  exact ⟨full, fun tri a b p q => (full.2 a b p q).trans (triangles tri p q)⟩

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeGraph
