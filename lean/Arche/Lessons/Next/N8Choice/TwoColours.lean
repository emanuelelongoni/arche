import Arche.Lessons.Graphs.Bipartite
import Arche.Lessons.Next.N8Choice.PairsToFour

/-! `x.set.choice.two-colours.solution`: every component has two colourings. The colours are the
two values `true` (red) and `false` (blue). The graphs may be infinite. -/

namespace Arche.Lessons.Next.N8Choice.TwoColours

open SmallSets SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Neighbours have different colours. -/
def Good (G : SimpleGraph V) (c : V → Bool) : Prop := ∀ x y, G.Adj x y → c x ≠ c y

/-- There is no cycle of odd length. -/
def NoOddCycle (G : SimpleGraph V) : Prop := ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even p.length

/-- The statement of the problem, for all graphs of one universe. -/
def TwoColour : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), NoOddCycle G → ∃ c, Good G c

/-! ### Step 1: where a choice is made -/

/-- The colour of `x` by the parity of walks from `a`. -/
noncomputable def parity (G : SimpleGraph V) (a x : V) : Bool :=
  @decide (∃ p : G.Walk a x, Even p.length) (Classical.propDecidable _)

/-- Without odd cycles the parity is the same for all walks from `a` to `x`. -/
lemma parity_eq (h : NoOddCycle G) {a x : V} (p : G.Walk a x) :
    parity G a x = true ↔ Even p.length := by
  refine (@decide_eq_true_iff _ (Classical.propDecidable _)).trans ?_
  refine ⟨?_, fun e => ⟨p, e⟩⟩
  rintro ⟨q, hq⟩
  have := Graphs.Bipartite.closedEven h a (q.append p.reverse)
  rw [Walk.length_append, Walk.length_reverse, Nat.even_add] at this
  exact this.mp hq

/-- Neighbours that can be reached from `a` get different colours. -/
lemma parity_ne (h : NoOddCycle G) {a x y : V} (hx : G.Reachable a x) (e : G.Adj x y) :
    parity G a x ≠ parity G a y := by
  obtain ⟨p⟩ := hx
  have h1 := parity_eq h p
  have h2 := parity_eq h (p.concat e)
  rw [Walk.length_concat, Nat.even_add_one, ← h1] at h2
  intro same
  rw [same] at h2
  tauto

/-- Step 1. For one component one vertex is enough, and no choice function is needed. -/
theorem coloured_by_one (h : NoOddCycle G) (conn : G.Connected) (a : V) : Good G (parity G a) :=
  fun x _ e => parity_ne h (conn.preconnected a x) e

/-- Step 1. The usual proof takes a choice function `a` for the components, and nothing else is
chosen: the colour of `x` is the parity of walks from the vertex of its component. -/
theorem coloured_by_roots (h : NoOddCycle G) (a : ∀ K : G.ConnectedComponent, {x // x ∈ K.supp}) :
    Good G fun x => parity G (a (G.connectedComponentMk x)).1 x := by
  intro x y e
  have same : G.connectedComponentMk x = G.connectedComponentMk y := ConnectedComponent.sound e.reachable
  have reach : G.Reachable (a (G.connectedComponentMk x)).1 x :=
    ConnectedComponent.exact (a (G.connectedComponentMk x)).2
  have := parity_ne h reach e
  change parity G _ x ≠ parity G _ y
  rwa [← same]

/-! ### Step 2: from colours to choices -/

/-- The graph of a family: join two different pairs `(i, x)` and `(i, y)`. -/
def pairGraph {I : Type u} (X : I → Type u) : SimpleGraph (Σ i, X i) where
  Adj p q := p.1 = q.1 ∧ p ≠ q
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- In a set with two elements two elements that differ from `x` are equal. -/
lemma other_eq {X : Type u} (hX : Nat.card X = 2) {x y z : X} (hy : y ≠ x) (hz : z ≠ x) : y = z := by
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite X
  by_contra ne
  have three : ({x, y, z} : Finset X).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hy.symm, hz.symm, ne, rfl⟩
  have := Finset.card_le_univ ({x, y, z} : Finset X)
  rw [three, ← Nat.card_eq_fintype_card, hX] at this
  omega

/-- If all `X i` have two elements, the graph has no cycle at all: a cycle would have two different
neighbours of one vertex. -/
lemma pairGraph_acyclic {I : Type u} (X : I → Type u) (hX : ∀ i, Nat.card (X i) = 2) :
    (pairGraph X).IsAcyclic := by
  rintro ⟨i, x⟩ p hp
  apply hp.snd_ne_penultimate
  have h1 := p.adj_snd hp.not_nil
  have h2 := (p.adj_penultimate hp.not_nil).symm
  revert h1 h2
  generalize p.snd = q
  generalize p.penultimate = r
  obtain ⟨j, y⟩ := q
  obtain ⟨k, z⟩ := r
  rintro ⟨e1, n1⟩ ⟨e2, n2⟩
  obtain rfl : i = j := e1
  obtain rfl : i = k := e2
  rw [other_eq (hX i) (x := x) (y := y) (z := z) (by rintro rfl; exact n1 rfl)
    (by rintro rfl; exact n2 rfl)]

/-- Step 2. A good colouring makes exactly one element of each `X i` red. -/
theorem two_of_colour (h : TwoColour.{u}) : Choose.{u} 2 := by
  intro I X hX
  obtain ⟨c, hc⟩ := h _ (pairGraph X) fun x p hp => (pairGraph_acyclic X hX p hp).elim
  have red : ∀ i, ∃! x, c ⟨i, x⟩ = true := by
    intro i
    obtain ⟨a, b, ne, -⟩ := Nat.card_eq_two_iff.mp (hX i)
    have differ : ∀ x y : X i, x ≠ y → c ⟨i, x⟩ ≠ c ⟨i, y⟩ := fun x y hxy =>
      hc _ _ ⟨rfl, fun e => hxy (by simpa using e)⟩
    have one : ∀ x y : X i, c ⟨i, x⟩ = true → c ⟨i, y⟩ = true → y = x := fun x y hx hy => by
      by_contra hxy
      exact differ y x hxy (hy.trans hx.symm)
    cases ha : c ⟨i, a⟩ with
    | true => exact ⟨a, ha, fun y hy => one a y ha hy⟩
    | false =>
      have hb : c ⟨i, b⟩ = true := by
        have := differ a b ne
        rw [ha] at this
        exact (Bool.eq_true_of_not_eq_false this.symm)
      exact ⟨b, hb, fun y hy => one b y hb hy⟩
  exact ⟨fun i => (red i).choose⟩

/-! ### Step 3: from choices to colours -/

/-- The set `F_K` of the good colourings of a component `K`. -/
abbrev Colourings (K : G.ConnectedComponent) : Type u := {c : K → Bool // Good K.toSimpleGraph c}

/-- Step 3. `F_K` has exactly two elements: the colour of one vertex `a` decides all others, and both
colours of `a` occur. -/
lemma two_colourings (h : NoOddCycle G) (K : G.ConnectedComponent) :
    Nat.card (Colourings K) = 2 := by
  obtain ⟨a⟩ : Nonempty K := K.nonempty_supp.to_subtype
  have conn : K.toSimpleGraph.Connected := K.connected_toSimpleGraph
  have hK : NoOddCycle K.toSimpleGraph := by
    intro x p hp
    have := h _ _ (hp.map (f := K.toSimpleGraph_hom) Subtype.val_injective)
    rwa [Walk.length_map] at this
  have inj : Function.Injective fun c : Colourings K => c.1 a := by
    intro c d (e : c.1 a = d.1 a)
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨p⟩ := conn.preconnected a x
    have hc := Graphs.Bipartite.alternate c.1 c.2 p
    have hd := Graphs.Bipartite.alternate d.1 d.2 p
    rw [← hd, e] at hc
    cases h1 : c.1 x <;> cases h2 : d.1 x <;> cases h3 : d.1 a <;> simp_all
  have surj : Function.Surjective fun c : Colourings K => c.1 a := by
    intro b
    have pa : parity K.toSimpleGraph a a = true := (parity_eq hK Walk.nil).mpr (by simp)
    refine ⟨⟨fun x => if parity K.toSimpleGraph a x = true then b else !b, fun x y e => ?_⟩, ?_⟩
    · have := parity_ne hK (conn.preconnected a x) e
      cases h1 : parity K.toSimpleGraph a x <;> cases h2 : parity K.toSimpleGraph a y <;>
        cases b <;> simp_all
    · simp [pa]
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨inj, surj⟩)]
  simp

/-- Step 3. One colouring is chosen from every `F_K`; together they colour the graph. -/
theorem colour_of_two (h : Choose.{u} 2) : TwoColour.{u} := by
  intro V G hG
  obtain ⟨f⟩ := h G.ConnectedComponent (fun K => Colourings K) (two_colourings hG)
  let c : V → Bool := fun x => (f (G.connectedComponentMk x)).1 ⟨x, rfl⟩
  have read : ∀ x K (hx : G.connectedComponentMk x = K), c x = (f K).1 ⟨x, hx⟩ := by
    rintro x _ rfl
    rfl
  refine ⟨c, fun x y e => ?_⟩
  have hy : G.connectedComponentMk y = G.connectedComponentMk x :=
    (ConnectedComponent.sound e.reachable).symm
  rw [read x _ rfl, read y _ hy]
  exact (f _).2 ⟨x, rfl⟩ ⟨y, hy⟩ e

/-- `x.set.choice.two-colours.solution`. (a) The usual proof colours a graph from a choice of one
vertex in every component; for a connected graph one vertex is enough. (b) The statement about colourings holds if and only if every family of
sets with two elements has a choice function. (c) So it gives choices from sets of four. -/
theorem two_colours :
    (∀ (V : Type u) (G : SimpleGraph V), NoOddCycle G →
      ∀ a : ∀ K : G.ConnectedComponent, {x // x ∈ K.supp},
        Good G fun x => parity G (a (G.connectedComponentMk x)).1 x) ∧
    (∀ (V : Type u) (G : SimpleGraph V), NoOddCycle G → G.Connected → ∀ a, Good G (parity G a)) ∧
    (TwoColour.{u} ↔ Choose.{u} 2) ∧
    (TwoColour.{u} → Choose.{u} 4) :=
  ⟨fun _ _ h a => coloured_by_roots h a, fun _ _ => coloured_by_one, ⟨two_of_colour, colour_of_two⟩,
    fun h => PairsToFour.pairs_to_four.1 (two_of_colour h)⟩

end Arche.Lessons.Next.N8Choice.TwoColours
