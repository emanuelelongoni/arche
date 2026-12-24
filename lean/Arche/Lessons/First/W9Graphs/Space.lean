import Arche.Lessons.First.W9Graphs.Connected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

/-! The space of a graph, as in `top.coverings.graph`: vertices `V`, edges `E`, and each edge `e`
with a beginning `a e` and an end `b e`. -/

namespace Arche.Lessons.First.W9Graphs.Space
open Set Topology
open scoped unitInterval
variable {V E : Type*}

/-- `0` in the copy `[0,1]_e` is glued to `a e`, and `1` to `b e`. -/
inductive Glue (a b : E → V) : V ⊕ E × I → V ⊕ E × I → Prop
  | zero (e : E) : Glue a b (.inr (e, 0)) (.inl (a e))
  | one (e : E) : Glue a b (.inr (e, 1)) (.inl (b e))

/-- The points of the space `Γ`. -/
def Gamma (a b : E → V) : Type _ := Quot (Glue a b)

variable {a b : E → V}

def vertex (a b : E → V) (v : V) : Gamma a b := Quot.mk _ (.inl v)
def edge (a b : E → V) (e : E) (t : I) : Gamma a b := Quot.mk _ (.inr (e, t))

lemma edge_zero (e : E) : edge a b e 0 = vertex a b (a e) := Quot.sound (.zero e)
lemma edge_one (e : E) : edge a b e 1 = vertex a b (b e) := Quot.sound (.one e)

/-- Every point is a vertex or lies in an interval. -/
lemma cases (z : Gamma a b) : (∃ v, z = vertex a b v) ∨ ∃ e t, z = edge a b e t := by
  obtain ⟨v | ⟨e, t⟩⟩ := z
  · exact .inl ⟨v, rfl⟩
  · exact .inr ⟨e, t, rfl⟩

/-- A set is open if its inverse image in each interval is open. -/
instance : TopologicalSpace (Gamma a b) := ⨆ e, .coinduced (edge a b e) inferInstance

lemma open_iff (S : Set (Gamma a b)) : IsOpen S ↔ ∀ e, IsOpen (edge a b e ⁻¹' S) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A space is connected if it is not empty and is not the union of two disjoint nonempty open
subsets. -/
def Conn (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ¬∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧
    U ∪ W = univ

/-- Step 1. If `Γ` is the union of two disjoint open sets, each interval lies in one of them: the
function that is `0` on the part in `U` and `1` on the part in `W` is continuous. -/
lemma interval {U W : Set (Gamma a b)} (hU : IsOpen U) (hW : IsOpen W) (dis : Disjoint U W)
    (all : U ∪ W = univ) (e : E) : (∀ t, edge a b e t ∈ U) ∨ ∀ t, edge a b e t ∈ W := by
  classical
  have other (z : Gamma a b) : z ∉ U ↔ z ∈ W :=
    ⟨(show z ∈ U ∪ W from all ▸ mem_univ z).resolve_left, fun h k => disjoint_left.mp dis k h⟩
  let f (t : I) : ℝ := if edge a b e t ∈ U then 0 else 1
  have cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h : edge a b e t ∈ U
    · have near : f =ᶠ[𝓝 t] fun _ => 0 :=
        Filter.eventually_of_mem (((open_iff U).mp hU e).mem_nhds h) fun s hs => ite_eq_left hs
      exact continuousAt_const.congr near.symm
    · have near : f =ᶠ[𝓝 t] fun _ => 1 :=
        Filter.eventually_of_mem (((open_iff W).mp hW e).mem_nhds ((other _).mp h))
          fun s hs => ite_eq_right ((other _).mpr hs)
      exact continuousAt_const.congr near.symm
  have noHalf (t : I) : f t ≠ 1 / 2 := by
    by_cases h : edge a b e t ∈ U <;> simp [f, h]
  by_contra h
  push Not at h
  obtain ⟨⟨s, hs⟩, t, ht⟩ := h
  have fs : f s = 1 := ite_eq_right hs
  have ft : f t = 0 := ite_eq_left (not_not.mp fun k => ht ((other _).mp k))
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge cont
    ⟨t, show f t ≤ 1 / 2 by rw [ft]; norm_num⟩ ⟨s, show 1 / 2 ≤ f s by rw [fs]; norm_num⟩
  exact noHalf r hr

/-- The edges of `G` with their ends named `a e` and `b e` in one of the two orders. -/
def Names (G : SimpleGraph V) (a b : G.edgeSet → V) : Prop :=
  ∀ e : G.edgeSet, (e : Sym2 V) = s(a e, b e)

variable {G : SimpleGraph V} {a b : G.edgeSet → V}

lemma Names.adj (names : Names G a b) (e : G.edgeSet) : G.Adj (a e) (b e) := by
  rw [← SimpleGraph.mem_edgeSet, ← names e]
  exact e.2

/-- Step 2. If one part of an open division contains a vertex, it contains everything. -/
lemma whole (names : Names G a b) (cut : Connected.NoCut G) {U W : Set (Gamma a b)}
    (hU : IsOpen U) (hW : IsOpen W) (dis : Disjoint U W) (all : U ∪ W = univ) :
    U = ∅ ∨ W = ∅ := by
  have ends (x y : V) (h : G.Adj x y) (hx : vertex a b x ∈ U) (hy : vertex a b y ∈ W) : False := by
    let e : G.edgeSet := ⟨s(x, y), h⟩
    have name : s(x, y) = s(a e, b e) := names e
    have in0 := edge_zero (a := a) (b := b) e
    have in1 := edge_one (a := a) (b := b) e
    rcases interval hU hW dis all e with k | k
    · have ha := in0 ▸ k 0
      have hb := in1 ▸ k 1
      rcases Sym2.eq_iff.mp name with ⟨-, q⟩ | ⟨-, q⟩
      · exact disjoint_left.mp dis (q ▸ hb) hy
      · exact disjoint_left.mp dis (q ▸ ha) hy
    · have ha := in0 ▸ k 0
      have hb := in1 ▸ k 1
      rcases Sym2.eq_iff.mp name with ⟨q, -⟩ | ⟨q, -⟩
      · exact disjoint_left.mp dis hx (q ▸ ha)
      · exact disjoint_left.mp dis hx (q ▸ hb)
  -- A part without vertices is empty, since each interval contains a vertex.
  have empty (S T : Set (Gamma a b)) (st : ∀ e, (∀ t, edge a b e t ∈ S) ∨ ∀ t, edge a b e t ∈ T)
      (d : Disjoint S T) (no : ∀ v, vertex a b v ∉ S) : S = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    rcases cases z with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact no v hz
    · rcases st e with k | k
      · exact no _ (edge_zero (a := a) (b := b) e ▸ k 0)
      · exact disjoint_left.mp d hz (k t)
  by_contra h
  push Not at h
  have vU : (vertex a b ⁻¹' U).Nonempty := by
    by_contra no
    exact h.1.ne_empty (empty U W (interval hU hW dis all) dis fun v hv => no ⟨v, hv⟩)
  have vW : (vertex a b ⁻¹' W).Nonempty := by
    by_contra no
    exact h.2.ne_empty (empty W U (fun e => (interval hU hW dis all e).symm) dis.symm
      fun v hv => no ⟨v, hv⟩)
  obtain ⟨x, hx, y, hy, e⟩ := cut _ _ vU vW (dis.preimage _) (by rw [← preimage_union, all]; rfl)
  exact ends x y e hx hy

/-- Step 2. If `G` is connected, then `Γ` is connected. -/
lemma forward [Nonempty V] (names : Names G a b) (con : G.Connected) : Conn (Gamma a b) := by
  refine ⟨⟨vertex a b (Classical.arbitrary V)⟩, ?_⟩
  rintro ⟨U, W, hU, hW, nU, nW, dis, all⟩
  rcases whole names (Connected.noCut (Connected.constant.{_, 0} con)) hU hW dis all with h | h
  · exact nU.ne_empty h
  · exact nW.ne_empty h

/-- The set of the vertices in `A` and of the intervals with their beginning in `A`. If no edge has
one end in `A` and one outside, these are the intervals with both ends in `A`. -/
def part (A : Set V) (closed : ∀ e, a e ∈ A ↔ b e ∈ A) : Set (Gamma a b) :=
  {z | Quot.lift (fun z : V ⊕ G.edgeSet × I => Sum.elim (· ∈ A) (fun p => a p.1 ∈ A) z)
    (by
      rintro _ _ (e | e)
      · rfl
      · exact propext (closed e)) z}

/-- In each interval the set is everything or nothing, so it is open. -/
lemma part_open (A : Set V) (closed : ∀ e, a e ∈ A ↔ b e ∈ A) :
    IsOpen (part (a := a) (b := b) A closed) := by
  rw [open_iff]
  intro e
  exact isOpen_const (p := a e ∈ A)

/-- Step 3. If `G` is not connected, then `Γ` is not connected. -/
lemma backward [Nonempty V] (names : Names G a b) (not : ¬G.Connected) : ¬Conn (Gamma a b) := by
  have cut : ¬Connected.NoCut G := fun h => not (Connected.connected h)
  simp only [Connected.NoCut] at cut
  push Not at cut
  obtain ⟨A, B, ⟨x, hx⟩, ⟨y, hy⟩, dis, all, none⟩ := cut
  have inB (v : V) (h : v ∉ A) : v ∈ B :=
    (show v ∈ A ∪ B from all ▸ mem_univ v).resolve_left h
  have closedA (e : G.edgeSet) : a e ∈ A ↔ b e ∈ A := by
    constructor <;> intro h <;> by_contra k
    · exact none _ h _ (inB _ k) (names.adj e)
    · exact none _ h _ (inB _ k) (names.adj e).symm
  have closedB (e : G.edgeSet) : a e ∈ B ↔ b e ∈ B := by
    constructor <;> intro h <;> by_contra k
    · exact none _ (not_not.mp fun l => k (inB _ l)) _ h (names.adj e).symm
    · exact none _ (not_not.mp fun l => k (inB _ l)) _ h (names.adj e)
  rintro ⟨-, connected⟩
  have openA := part_open (a := a) (b := b) A closedA
  have openB := part_open (a := a) (b := b) B closedB
  refine connected ⟨part A closedA, part B closedB, openA, openB,
    ⟨vertex a b x, hx⟩, ⟨vertex a b y, hy⟩, ?_, ?_⟩
  · rw [disjoint_left]
    rintro ⟨v | ⟨e, t⟩⟩ h k
    · exact disjoint_left.mp dis h k
    · exact disjoint_left.mp dis (show a e ∈ A from h) k
  · refine eq_univ_of_forall ?_
    rintro ⟨v | ⟨e, t⟩⟩
    · exact (show v ∈ A ∪ B from all ▸ mem_univ v)
    · exact (show a e ∈ A ∪ B from all ▸ mem_univ _)

/-- `comb.walks.space.proof`. The space does not depend on which end of an edge is named first, and
the theorem holds for every choice. -/
theorem space [Nonempty V] (G : SimpleGraph V) (a b : G.edgeSet → V) (names : Names G a b) :
    Conn (Gamma a b) ↔ G.Connected :=
  ⟨fun h => by_contra fun k => backward names k h, forward names⟩

/-- Such names of the ends exist for every graph. -/
theorem names_exist (G : SimpleGraph V) : ∃ a b : G.edgeSet → V, Names G a b := by
  have h (e : G.edgeSet) : ∃ p : V × V, (e : Sym2 V) = s(p.1, p.2) := by
    obtain ⟨⟨x, y⟩⟩ := e
    exact ⟨(x, y), rfl⟩
  choose p hp using h
  exact ⟨fun e => (p e).1, fun e => (p e).2, hp⟩

end Arche.Lessons.First.W9Graphs.Space
