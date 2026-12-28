import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Edge

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeGeometry
noncomputable section

open Edge
open Quiver (HasInvolutiveReverse reverse)
open Arche.Lessons.SurfaceWords.VanKampen
open Path.Homotopic.Quotient

variable {V : Type} [Quiver.{1} V] [HasInvolutiveReverse V]
variable {a b c d : V} {F : List (Face V)}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A geometric realization of the graph in a space. -/
structure Drawing (V : Type) [Quiver.{1} V] [HasInvolutiveReverse V]
    (X : Type) [TopologicalSpace X] where
  pt : V → X
  edge : ∀ {a b : V}, (a ⟶ b) → Path (pt a) (pt b)
  rev : ∀ {a b : V} (e : a ⟶ b), edge (reverse e) = (edge e).symm

namespace Drawing

variable (g : Drawing V X)

def run {a : V} : ∀ {b : V}, Walk a b → Path (g.pt a) (g.pt b)
  | _, .nil => Path.refl _
  | _, .cons p e => (run p).trans (g.edge e)

def read (p : Walk a b) := Path.Homotopic.Quotient.mk (g.run p)
def loop (p : Walk a a) := cls (g.run p)

lemma read_nil : g.read (.nil : Walk a a) = Path.Homotopic.Quotient.refl (g.pt a) := rfl
lemma read_cons (p : Walk a b) (e : b ⟶ c) :
    g.read (p.cons e) = (g.read p).trans (Path.Homotopic.Quotient.mk (g.edge e)) := rfl
lemma read_edge (e : a ⟶ b) : g.read e.toPath = Path.Homotopic.Quotient.mk (g.edge e) := by
  rw [Quiver.Hom.toPath, read_cons, read_nil, refl_trans]

lemma read_comp (p : Walk a b) (q : Walk b c) :
    g.read (p.comp q) = (g.read p).trans (g.read q) := by
  induction q with
  | nil => simp [read_nil]
  | cons q e ih => rw [Quiver.Path.comp_cons, read_cons, ih, read_cons, trans_assoc]

lemma read_rev (p : Walk a b) : g.read p.reverse = (g.read p).symm := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [Quiver.Path.reverse, read_comp, read_edge, g.rev, ih]
    unfold read
    rw [run, ← mk_symm, ← mk_symm, Path.trans_symm]
    rfl

lemma loop_comp (p q : Walk a a) : g.loop (p.comp q) = g.loop q * g.loop p :=
  congrArg FundamentalGroup.fromPath (g.read_comp p q)
lemma loop_rev (p : Walk a a) : g.loop p.reverse = (g.loop p)⁻¹ :=
  congrArg FundamentalGroup.fromPath (g.read_rev p)

def map (f : C(X,Y)) : Drawing V Y where
  pt := f ∘ g.pt
  edge e := (g.edge e).map f.continuous
  rev e := by rw [g.rev]; rfl

lemma run_map (f : C(X,Y)) (p : Walk a b) :
    (g.map f).run p = (g.run p).map f.continuous := by
  induction p with
  | nil => rfl
  | cons p e ih => rw [run, run, ih, Path.map_trans]; rfl

lemma loop_map (f : C(X,Y)) (p : Walk a a) :
    (g.map f).loop p = FundamentalGroup.map f _ (g.loop p) := by
  unfold loop
  rw [run_map, map_cls]
  rfl

/-- Attaching relations, at their own basepoints. -/
def Kills (F : List (Face V)) := ∀ w ∈ F, g.loop w.2 = 1

/-- Step 2. A disc kills its boundary. Cyclically changing its start and
splitting it into two complementary arcs gives exactly the B move. -/
theorem sound (kill : g.Kills F) {p q : Walk a b} (h : Steps F p q) :
    g.read p = g.read q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => rw [read_comp, read_comp, ih, ih']
  | A e =>
    rw [read_comp, read_edge, read_edge, g.rev, mk_symm, trans_symm, read_nil]
  | B l r u v mem eq =>
    have h : g.read (l.comp r) = Path.Homotopic.Quotient.refl _ :=
      congrArg FundamentalGroup.toPath (kill _ mem)
    rw [read_comp] at h
    have e : g.read r = (g.read l).symm := by
      have hh := congrArg (fun w => (g.read l).symm.trans w) h
      simpa only [← trans_assoc, symm_trans, refl_trans, trans_refl] using hh
    have k : g.read (u.comp v.reverse) = Path.Homotopic.Quotient.refl _ := by
      rw [← eq, read_comp, e, symm_trans]
    rw [read_comp, read_rev] at k
    have k' := congrArg (fun w => w.trans (g.read v)) k
    simpa only [trans_assoc, symm_trans, refl_trans, trans_refl] using k'

/-- The actual map from edge loops modulo the moves to the fundamental group. -/
def send (kill : g.Kills F) (a : V) : Loops F a →* FundamentalGroup X (g.pt a) where
  toFun := Quotient.lift g.loop fun _ _ h => congrArg FundamentalGroup.fromPath (g.sound kill h)
  map_one' := rfl
  map_mul' := by rintro ⟨p⟩ ⟨q⟩; exact g.loop_comp q p

lemma send_word (kill : g.Kills F) (p : Walk a a) : g.send kill a (word F p) = g.loop p := rfl

def Complete (F : List (Face V)) :=
  (∀ a b (p : Path (g.pt a) (g.pt b)), ∃ w : Walk a b, (g.run w).Homotopic p) ∧
  ∀ a b (p q : Walk a b), (g.run p).Homotopic (g.run q) ↔ Steps F p q

end Drawing

/-- Join arbitrary ends to a common base. -/
def wrap (l : Walk d a) (p : Walk a b) (r : Walk d b) := l.comp (p.comp r.reverse)

theorem undo (l : Walk d a) (p : Walk a b) (r : Walk d b) :
    Steps F (l.reverse.comp ((wrap l p r).comp r)) p := by
  unfold wrap
  rw [Quiver.Path.comp_assoc, ← Quiver.Path.comp_assoc l.reverse,
    Quiver.Path.comp_assoc p]
  have h := (Steps.cancel' (F := F) l).comp ((Steps.refl p).comp (Steps.cancel' r))
  simpa only [Quiver.Path.nil_comp, Quiver.Path.comp_nil] using h

/-- Steps 1 and 5. Representability and faithfulness for based loops
extend to all pairs of endpoints by tree paths and cancellation. -/
theorem fromBase (g : Drawing V X) (kill : g.Kills F) (v : V)
    (t : ∀ x, Walk v x) (h : Function.Bijective (g.send kill v)) :
    g.Complete F := by
  constructor
  · intro a b p
    let x := (g.read (t a)).trans ((mk p).trans (g.read (t b)).symm)
    obtain ⟨⟨w⟩, hw⟩ := h.2 (FundamentalGroup.fromPath x)
    have hw' : g.read w = x := congrArg FundamentalGroup.toPath hw
    refine ⟨(t a).reverse.comp (w.comp (t b)), Path.Homotopic.Quotient.eq.mp ?_⟩
    change g.read _ = mk p
    rw [g.read_comp, g.read_comp, g.read_rev, hw']
    unfold x
    rw [trans_assoc, trans_assoc, symm_trans, trans_refl, ← trans_assoc, symm_trans, refl_trans]
  · intro a b p q
    refine ⟨fun hp => ?_, fun hq => Path.Homotopic.Quotient.eq.mp (g.sound kill hq)⟩
    have ep : g.read p = g.read q := Path.Homotopic.Quotient.eq.mpr hp
    have he : Steps F (wrap (t a) p (t b)) (wrap (t a) q (t b)) := by
      apply word_eq.mp
      apply h.1
      rw [g.send_word, g.send_word]
      apply congrArg FundamentalGroup.fromPath
      change g.read _ = g.read _
      simp only [wrap, g.read_comp, ep]
    exact (undo (t a) p (t b)).symm.trans
      (((Steps.refl _).comp (he.comp (.refl _))).trans (undo _ _ _))

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeGeometry
