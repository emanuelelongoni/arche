import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Frameworks (geo.rigidity.framework) and Laman graphs (geo.rigidity.laman-graph).
Points of `ℝ^d` are functions `Fin d → ℝ` with the dot product. -/

open Matrix
open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Shared

universe u
variable {V : Type u} {d : ℕ}

/-- The edge `xy` as an element of the edge set. -/
abbrev rod {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : G.edgeSet :=
  ⟨s(x, y), G.mem_edgeSet.2 h⟩

/-- The infinitesimal motions of the framework `(G,p)`. -/
def motions (G : SimpleGraph V) (p : V → Fin d → ℝ) : Submodule ℝ (V → Fin d → ℝ) where
  carrier := {u | ∀ x y, G.Adj x y → (p x - p y) ⬝ᵥ (u x - u y) = 0}
  zero_mem' := by intro x y _; simp
  add_mem' := by
    intro u v hu hv x y h
    have : (u + v) x - (u + v) y = (u x - u y) + (v x - v y) := by simp; abel
    rw [this, dotProduct_add, hu x y h, hv x y h, add_zero]
  smul_mem' := by
    intro c u hu x y h
    have : (c • u) x - (c • u) y = c • (u x - u y) := by simp [smul_sub]
    rw [this, dotProduct_smul, hu x y h, smul_zero]

/-- The trivial motions: `u(x) = A p(x) + b` with a skew matrix `A` and a vector `b`. -/
def IsTrivial (p u : V → Fin d → ℝ) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℝ, Aᵀ = -A ∧ ∃ b : Fin d → ℝ, ∀ x, u x = A *ᵥ p x + b

/-- All infinitesimal motions are trivial. -/
def InfRigid (G : SimpleGraph V) (p : V → Fin d → ℝ) : Prop :=
  ∀ u ∈ motions G p, IsTrivial p u

/-- The sum of the forces at the joint `x`. -/
def force [Fintype V] (G : SimpleGraph V) (p : V → Fin d → ℝ) (ω : G.edgeSet → ℝ) (x : V) :
    Fin d → ℝ :=
  ∑ y, if h : G.Adj x y then ω (rod h) • (p x - p y) else 0

/-- The stresses of the framework `(G,p)`: functions on the edges in balance at each joint. -/
def stresses [Fintype V] (G : SimpleGraph V) (p : V → Fin d → ℝ) :
    Submodule ℝ (G.edgeSet → ℝ) where
  carrier := {ω | ∀ x, force G p ω x = 0}
  zero_mem' := by intro x; simp [force]
  add_mem' := by
    intro ω η h k x
    have : force G p (ω + η) x = force G p ω x + force G p η x := by
      simp only [force, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split <;> simp [add_smul]
    rw [this, h x, k x, add_zero]
  smul_mem' := by
    intro c ω h x
    have : force G p (c • ω) x = c • force G p ω x := by
      simp only [force, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split <;> simp [mul_smul]
    rw [this, h x, smul_zero]

/-- A stress may be given as a symmetric function on pairs that vanishes off the edges. -/
structure IsStressFun [Fintype V] (G : SimpleGraph V) (p : V → Fin d → ℝ) (w : V → V → ℝ) :
    Prop where
  symm : ∀ x y, w x y = w y x
  off : ∀ x y, ¬ G.Adj x y → w x y = 0
  balance : ∀ x, ∑ y, w x y • (p x - p y) = 0

/-- The two descriptions of a stress agree. -/
lemma stresses_eq_bot_iff [Fintype V] (G : SimpleGraph V) (p : V → Fin d → ℝ) :
    stresses G p = ⊥ ↔ ∀ w, IsStressFun G p w → ∀ x y, w x y = 0 := by
  constructor
  · intro h w hw x y
    by_cases hxy : G.Adj x y
    · let ω : G.edgeSet → ℝ := fun e => Sym2.lift ⟨w, hw.symm⟩ e.1
      have hω : ω ∈ stresses G p := by
        intro z
        rw [← hw.balance z]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with ht
        · simp [ω]
        · simp [hw.off _ _ ht]
      rw [h, Submodule.mem_bot] at hω
      simpa [ω] using congrFun hω (rod hxy)
    · exact hw.off x y hxy
  · intro h
    rw [eq_bot_iff]
    intro ω hω
    let w : V → V → ℝ := fun x y => if h : G.Adj x y then ω (rod h) else 0
    have hw : IsStressFun G p w := by
      refine ⟨fun x y => ?_, fun x y hxy => by simp [w, hxy], fun x => ?_⟩
      · by_cases hxy : G.Adj x y
        · simp only [w, hxy, hxy.symm, dite_true]
          exact congrArg ω (Subtype.ext Sym2.eq_swap)
        · have : ¬ G.Adj y x := fun k => hxy k.symm
          simp [w, hxy, this]
      · rw [← hω x]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : G.Adj x y <;> simp [w, hxy]
    rw [Submodule.mem_bot]
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have he' : G.Adj x y := he
      simpa [w, he'] using h w hw x y

/-- The matrix with one row for each rod and one column for each coordinate of each joint. -/
def rigidityMatrix {R : Type*} [CommRing R] (G : SimpleGraph V) (p : V → Fin d → R) :
    Matrix G.edgeSet (V × Fin d) R := Matrix.of fun e c =>
  Sym2.lift ⟨fun x y => (p x c.2 - p y c.2) *
    ((if c.1 = x then 1 else 0) - (if c.1 = y then 1 else 0)), fun x y => by ring⟩ e.1

lemma rigidityMatrix_apply {R : Type*} [CommRing R] (G : SimpleGraph V) (p : V → Fin d → R)
    {x y : V} (h : G.Adj x y) (c : V × Fin d) :
    rigidityMatrix G p (rod h) c = (p x c.2 - p y c.2) *
      ((if c.1 = x then 1 else 0) - (if c.1 = y then 1 else 0)) := rfl

/-- The entry of `R u` for the edge `xy` is `⟨p(x)-p(y), u(x)-u(y)⟩`. -/
lemma rigidityMatrix_mulVec [Fintype V] (G : SimpleGraph V) (p u : V → Fin d → ℝ)
    {x y : V} (h : G.Adj x y) :
    (rigidityMatrix G p *ᵥ fun c => u c.1 c.2) (rod h) = (p x - p y) ⬝ᵥ (u x - u y) := by
  simp only [mulVec, dotProduct, rigidityMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- The transposed matrix maps `ω` to the forces at the joints. -/
lemma vecMul_rigidityMatrix [Fintype V] (G : SimpleGraph V) (p : V → Fin d → ℝ)
    (ω : G.edgeSet → ℝ) (x : V) (i : Fin d) :
    (ω ᵥ* rigidityMatrix G p) (x, i) = force G p ω x i := by
  have h1 : force G p ω x i =
      ∑ y : {y // G.Adj x y}, ω (rod y.2) * (p x i - p y.1 i) := by
    simp only [force, Finset.sum_apply]
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro y hy
      have : ¬ G.Adj x y := fun h => hy ⟨⟨y, h⟩, rfl⟩
      simp [this]
    · rintro ⟨y, hy⟩
      simp [hy]
  rw [h1]
  symm
  refine Fintype.sum_of_injective (fun y : {y // G.Adj x y} => rod y.2) ?_ _ _ ?_ ?_
  · intro y z h
    have h' : s(x, y.1) = s(x, z.1) := congrArg Subtype.val h
    exact Subtype.ext (Sym2.congr_right.1 h')
  · rintro ⟨e, he⟩ hn
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      have ha : x ≠ a := by
        rintro rfl; exact hn ⟨⟨b, hab⟩, rfl⟩
      have hb : x ≠ b := by
        rintro rfl; exact hn ⟨⟨a, hab.symm⟩, Subtype.ext Sym2.eq_swap⟩
      change ω _ * rigidityMatrix G p (rod hab) (x, i) = 0
      rw [rigidityMatrix_apply]
      simp [ha, hb]
  · rintro ⟨y, hy⟩
    change _ = ω _ * rigidityMatrix G p (rod hy) (x, i)
    rw [rigidityMatrix_apply]
    simp [hy.ne]

/-- The number of edges with both ends in `W`. -/
def inside (G : SimpleGraph V) (W : Finset V) : ℕ :=
  {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ W}.ncard

/-- Counting ordered pairs counts each edge inside `W` twice. -/
lemma two_mul_inside [Fintype V] (G : SimpleGraph V) (W : Finset V) :
    2 * inside G W = ∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then 1 else 0 := by
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ W ∧ y ∈ W
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hH : H.edgeSet = {e ∈ G.edgeSet | ∀ v ∈ e, v ∈ W} := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [H]
  have h := H.sum_degrees_eq_twice_card_edges
  have hc : H.edgeFinset.card = inside G W := by
    rw [inside, ← hH, Set.ncard_eq_toFinset_card']; rfl
  rw [← hc, ← h, ← Finset.sum_subset (Finset.subset_univ W)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext y
    simp [H, hx, and_comm]
  · intro x _ hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext y
    simp [H, hx]

lemma inside_univ [Fintype V] (G : SimpleGraph V) : inside G Finset.univ = G.edgeSet.ncard := by
  simp [inside]

/-- Laman graphs: at least two vertices, exactly `2n-3` edges, and at most `2|W|-3` edges inside
each set `W` of at least two vertices. -/
structure IsLaman (G : SimpleGraph V) : Prop where
  two_le : 2 ≤ Nat.card V
  edges : G.edgeSet.ncard = 2 * Nat.card V - 3
  count : ∀ W : Finset V, 2 ≤ W.card → inside G W ≤ 2 * W.card - 3

/-- Add a new vertex `none` and join it to the vertices in `N`. -/
def addVertex (G : SimpleGraph V) (N : Set V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y ∈ N
    | some x, none => x ∈ N
    | some x, some y => G.Adj x y
  symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | x) h; exacts [h, G.loopless.irrefl x h]⟩

/-- The first Henneberg move: a new vertex joined to `a` and `b`. -/
def firstMove (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) := addVertex G {a, b}

/-- The second Henneberg move: remove `ab` and join a new vertex to `a`, `b` and `c`. -/
def secondMove (G : SimpleGraph V) (a b c : V) : SimpleGraph (Option V) :=
  addVertex (G.deleteEdges {s(a, b)}) {a, b, c}

/-- The graphs that arise, up to isomorphism, from the graph with two vertices and one edge by
finitely many Henneberg moves. -/
inductive Arises : ∀ {V : Type u}, SimpleGraph V → Prop
  | edge {V : Type u} (h : Nat.card V = 2) : Arises (⊤ : SimpleGraph V)
  | first {V : Type u} (G : SimpleGraph V) (a b : V) (hab : a ≠ b) :
      Arises G → Arises (firstMove G a b)
  | second {V : Type u} (G : SimpleGraph V) (a b c : V) (hab : G.Adj a b) (hca : c ≠ a)
      (hcb : c ≠ b) : Arises G → Arises (secondMove G a b c)
  | iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      Arises G → Arises H

end Arche.Lessons.Rigidity.Shared
