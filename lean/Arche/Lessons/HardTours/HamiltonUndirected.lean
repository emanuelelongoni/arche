import Arche.Lessons.HardTours.HamiltonDirected

/-!
# Hamilton cycles

Part (b) of `logic.complexity.hamilton-cycle`: each vertex of a directed graph is replaced by three
vertices (Step 5 of the proof). At the end stands the theorem with both parts.
-/

namespace Arche.Lessons.HardTours.HamiltonUndirected

open Function TauCeti.Computability
open Arche.Lessons.Complexity Shared
open Arche.Lessons.Complexity.Loops (Word)
open GraphsCode HamiltonDirected

/-! ### Step 5 for finite types -/

section Triples
variable {V : Type} (D : V → V → Prop)

/-- The edges `x₀x₁`, `x₁x₂`, and `x₂y₀` for each arc `x → y`, in this direction. -/
def Edge (x y : V × Fin 3) : Prop :=
  (x.1 = y.1 ∧ ((x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 2))) ∨ (x.2 = 2 ∧ y.2 = 0 ∧ D x.1 y.1)

/-- Two vertices of the graph `G` are joined. -/
def Joined (x y : V × Fin 3) : Prop := Edge D x y ∨ Edge D y x

variable {D}

lemma joined_one {v : V} {y : V × Fin 3} (h : Joined D (v, 1) y) : y = (v, 0) ∨ y = (v, 2) := by
  obtain ⟨w, i⟩ := y
  simp only [Joined, Edge] at h
  rcases h with (⟨rfl, h⟩ | h) | ⟨rfl, h⟩ | h <;> fin_cases i <;> simp_all

lemma joined_two {v : V} {y : V × Fin 3} (h : Joined D (v, 2) y) :
    y = (v, 1) ∨ ∃ w, y = (w, 0) ∧ D v w := by
  obtain ⟨w, i⟩ := y
  simp only [Joined, Edge] at h
  rcases h with (⟨rfl, h⟩ | h) | ⟨rfl, h⟩ | h <;> fin_cases i <;> simp_all

/-- The order `0, 1, 2` in one place is the order everywhere, and a Hamilton cycle of `D` arises. -/
theorem cycle_of_direction [Finite V] {g : V × Fin 3 → V × Fin 3} (hg : Round g)
    (hJ : ∀ x, Joined D x (g x)) (nb : ∀ x, g (g x) ≠ x) {v₀ : V}
    (h₀ : g (v₀, 0) = (v₀, 1) ∧ g (v₀, 1) = (v₀, 2)) : ∃ f : V → V, Round f ∧ ∀ x, D x (f x) := by
  -- after `x₀, x₁, x₂` comes `y₀` with an arc `x → y`, and then `y₁` and `y₂`
  have after (x : V) (h : g (x, 1) = (x, 2)) : ∃ y, g (x, 2) = (y, 0) ∧ D x y := by
    refine (joined_two (hJ (x, 2))).resolve_left fun e => nb (x, 1) (by rw [h, e])
  have turn (x y : V) (h : g (x, 2) = (y, 0)) : g (y, 0) = (y, 1) ∧ g (y, 1) = (y, 2) := by
    have h₁ : g (y, 1) = (y, 2) := (joined_one (hJ (y, 1))).resolve_left fun e => by
      have := hg.injective (h.trans e.symm)
      simp at this
    refine ⟨?_, h₁⟩
    obtain ⟨z, hz⟩ := hg.surjective (y, 1)
    have := hJ z
    rw [hz] at this
    rcases joined_one this.symm with rfl | rfl
    · exact hz
    · exact absurd (by rw [h₁, hz]) (nb (y, 1))
  let P (x : V) : Prop := g (x, 0) = (x, 1) ∧ g (x, 1) = (x, 2)
  have all (z : V × Fin 3) (h : Reach g (v₀, 0) z) : P z.1 := by
    induction h with
    | refl => exact h₀
    | @tail z _ _ e ih =>
      subst e
      obtain ⟨x, i⟩ := z
      fin_cases i
      · change P (g (x, 0)).1; rw [ih.1]; exact ih
      · change P (g (x, 1)).1; rw [ih.2]; exact ih
      · obtain ⟨y, hy, -⟩ := after x ih.2
        change P (g (x, 2)).1; rw [hy]; exact turn x y hy
  choose f hf hD using fun x => after x (all (x, 0) (hg _ _)).2
  refine ⟨f, fun x y => ?_, hD⟩
  have key (z w) (h : Reach g z w) : Reach f z.1 w.1 := by
    induction h with
    | refl => exact .refl
    | @tail z _ _ e ih =>
      subst e
      obtain ⟨x, i⟩ := z
      have hx := all (x, 0) (hg _ _)
      fin_cases i
      · change Reach f _ (g (x, 0)).1; rw [hx.1]; exact ih
      · change Reach f _ (g (x, 1)).1; rw [hx.2]; exact ih
      · change Reach f _ (g (x, 2)).1; rw [hf]; exact ih.tail rfl
  exact key (x, 0) (y, 0) (hg _ _)

/-- Step 5. `D` has a Hamilton cycle if and only if `G` has one. -/
theorem step_five [Finite V] [Nonempty V] : HamCycle D ↔ HamCycle (Joined D) := by
  rw [hamCycle_iff, hamCycle_iff]
  constructor
  · -- replace each `x` by `x₀, x₁, x₂`
    rintro ⟨f, hf, h⟩
    let g (x : V × Fin 3) : V × Fin 3 :=
      if x.2 = 0 then (x.1, 1) else if x.2 = 1 then (x.1, 2) else (f x.1, 0)
    have g₀ (x) : g (x, 0) = (x, 1) := rfl
    have g₁ (x) : g (x, 1) = (x, 2) := rfl
    have g₂ (x) : g (x, 2) = (f x, 0) := rfl
    have up (x) (i : Fin 3) : Reach g (x, 0) (x, i) := by
      fin_cases i
      exacts [.refl, .single (g₀ x), Relation.ReflTransGen.tail (.single (g₀ x)) (g₁ x)]
    have down (x) (i : Fin 3) : Reach g (x, i) (f x, 0) := by
      fin_cases i
      exacts [(up x 2).tail (g₂ x), .head (g₁ x) (.single (g₂ x)), .single (g₂ x)]
    have run (x y) (h : Reach f x y) : Reach g (x, 0) (y, 0) := by
      induction h with
      | refl => exact .refl
      | tail _ e ih => exact e ▸ ih.trans (down _ 0)
    refine ⟨g, fun ⟨x, i⟩ ⟨y, j⟩ => (down x i).trans ((run _ _ (hf _ _)).trans (up y j)), ?_⟩
    rintro ⟨x, i⟩
    fin_cases i
    · exact .inl (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)
    · exact .inl (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
    · exact .inl (.inr ⟨rfl, rfl, h x⟩)
  · rintro ⟨g, hg, hJ⟩
    have nb {g : V × Fin 3 → V × Fin 3} (hg : Round g) (x) : g (g x) ≠ x := fun e => by
      have h₀ := hg.back e (x.1, 0)
      have h₁ := hg.back e (x.1, 1)
      have h₂ := hg.back e (x.1, 2)
      rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        first
          | (have := h₀.trans h₁.symm; simp at this)
          | (have := h₀.trans h₂.symm; simp at this)
          | (have := h₁.trans h₂.symm; simp at this)
    let v := Classical.arbitrary V
    -- choose the direction
    rcases joined_one (hJ (v, 1)) with h | h
    · obtain ⟨g', hg', e⟩ := hg.reverse
      have e' (x) : g' (g x) = x := hg.injective (e _)
      have hJ' (x) : Joined D x (g' x) := by
        have := hJ (g' x); rw [e] at this; exact this.symm
      have h₁ : g' (v, 0) = (v, 1) := by rw [← h, e']
      refine cycle_of_direction hg' hJ' (nb hg') (v₀ := v) ⟨h₁, ?_⟩
      exact (joined_one (hJ' (v, 1))).resolve_left fun e => nb hg' (v, 0) (by rw [h₁, e])
    · refine cycle_of_direction hg hJ (nb hg) (v₀ := v) ⟨?_, h⟩
      obtain ⟨z, hz⟩ := hg.surjective (v, 1)
      have := hJ z
      rw [hz] at this
      rcases joined_one this.symm with rfl | rfl
      exacts [hz, absurd (by rw [h, hz]) (nb hg (v, 1))]

end Triples

/-! ### The problem -/

/-- The words of the graphs with at least three vertices that have a Hamilton cycle. -/
def hamUndirected : Language Bool :=
  {x | ∃ (N : ℕ) (G : SimpleGraph (Fin N)), 3 ≤ N ∧ x = graphWord G ∧ HamCycle G.Adj}

/-- A word is the code of a graph with at least three vertices. -/
def isGraph (x : Word) : Bool :=
  decide (([true, true, true] : Word).length ≤ (List.replicate (readList x).length true).length) &&
    decide (rewrite (readList x) = x)

section
variable {N : ℕ} {G : SimpleGraph (Fin N)}

lemma isGraph_graphWord (hN : 3 ≤ N) : isGraph (graphWord G) = true := by
  simp only [isGraph, readList_graphWord, rewrite_matrix, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by simpa [GraphsCode.matrix] using hN, trivial⟩

lemma ham_graph : HamCycle G.Adj ↔ ∃ L, tourCheck (range (GraphsCode.matrix G)) L = true ∧
    ((steps L).all fun p => joined (GraphsCode.matrix G) p.1 p.2) = true :=
  ham_code (range_nodup _) (code := fun i : Fin N => ones i) (fun i j h => Fin.ext (ones_inj h))
    (fun b => by simp [GraphsCode.range_matrix, List.mem_ofFn]) fun i j => (joined_matrix G i j).symm
end

theorem mem_hamUndirected {x : Word} : x ∈ hamUndirected ↔ isGraph x = true ∧
    ∃ L, tourCheck (range (readList x)) L = true ∧
      ((steps L).all fun p => joined (readList x) p.1 p.2) = true := by
  constructor
  · rintro ⟨N, G, hN, rfl, h⟩
    exact ⟨isGraph_graphWord hN, by rw [readList_graphWord]; exact ham_graph.mp h⟩
  · rintro ⟨h, h'⟩
    simp only [isGraph, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, readGraph (readList x), by simpa [range_eq] using h.1,
      by rw [graphWord_readGraph, h.2], (ham_self (range_nodup _) _).mpr h'⟩

theorem mem_graphWord {N : ℕ} {G : SimpleGraph (Fin N)} (hN : 3 ≤ N) :
    graphWord G ∈ hamUndirected ↔ HamCycle G.Adj := by
  refine ⟨fun h => ?_, fun h => ⟨N, G, hN, rfl, h⟩⟩
  rw [mem_hamUndirected, readList_graphWord] at h
  exact ham_graph.mpr h.2

lemma poly_isGraph : Poly isGraph :=
  (Poly.lengthLE (Poly.ones (by fun_prop)) (.const _)).and
    (Poly.eq (Poly.rewrite (by fun_prop)) .id)

/-- The cyclic order is a certificate. -/
theorem hamUndirected_inNP : InNP hamUndirected :=
  inNP_of_tour poly_isGraph (V := fun x => range (readList x)) (Poly.range (by fun_prop))
    (fun _ => range_nodup _) (good := fun x L => (steps L).all fun p => joined (readList x) p.1 p.2)
    (Poly.all (α := Word × List Word) (l := fun q => steps q.2) (Poly.steps (by fun_prop))
      (f := fun q p => joined (readList q.1) p.1 p.2)
      (Poly.joined (M := fun q : (Word × List Word) × Word × Word => readList q.1.1)
        (by fun_prop) (by fun_prop) (by fun_prop))) fun _ => mem_hamUndirected

/-! ### The reduction on the machine -/

/-- Three vertices for each vertex of the directed graph. -/
def triples (M : List Word) : List (Word × Fin 3) :=
  (range M).flatMap fun u => [(u, 0), (u, 1), (u, 2)]

/-- The edges, in one direction. -/
def edge (M : List Word) (x y : Word × Fin 3) : Bool :=
  (decide (x.1 = y.1) && ((decide (x.2 = 0) && decide (y.2 = 1)) ||
    (decide (x.2 = 1) && decide (y.2 = 2)))) ||
    (decide (x.2 = 2) && (decide (y.2 = 0) && arcs M x.1 y.1))

def link (M : List Word) (x y : Word × Fin 3) : Bool := edge M x y || edge M y x

lemma link_symm (M : List Word) (x y) : link M x y = link M y x := Bool.or_comm _ _

lemma link_irrefl (M : List Word) (x) : link M x x = false := by
  obtain ⟨u, i⟩ := x
  fin_cases i <;> simp [link, edge]

lemma mem_triples {M : List Word} {b : Word × Fin 3} :
    b ∈ triples M ↔ ∃ w : Fin (range M).length × Fin 3, ((range M)[w.1], w.2) = b := by
  obtain ⟨u, i⟩ := b
  simp only [triples, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu, h⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    refine ⟨(⟨k, hk⟩, i), ?_, rfl⟩
    rcases h with h | h | h <;> exact h.1.symm
  · rintro ⟨⟨k, j⟩, rfl, rfl⟩
    refine ⟨_, List.getElem_mem k.2, ?_⟩
    dsimp only
    fin_cases j <;> simp

lemma triples_nodup (M : List Word) : (triples M).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun u _ => by simp, ?_⟩
  refine (range_nodup M).imp fun {a b} hne x hx hy => hne ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  have h₁ : x.1 = a := by rcases hx with rfl | rfl | rfl <;> rfl
  have h₂ : x.1 = b := by rcases hy with rfl | rfl | rfl <;> rfl
  exact h₁.symm.trans h₂

/-- The word of the graph `G`; words that are no directed graph go to three vertices without
edges. -/
noncomputable def reduction (x : Word) : Word :=
  if isDigraph x then listWord (table (triples (readList x)) (link (readList x)))
  else graphWord (⊥ : SimpleGraph (Fin 3))

theorem reduction_iff (x : Word) : x ∈ hamDirected ↔ reduction x ∈ hamUndirected := by
  rw [mem_hamDirected, reduction]
  split
  · next h =>
    have two : 2 ≤ (range (readList x)).length := by
      simp only [isDigraph, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa [range_eq] using h.1
    have : Nonempty (Fin (range (readList x)).length) := ⟨⟨0, by omega⟩⟩
    have three : 3 ≤ (triples (readList x)).length := by simp [triples]; omega
    rw [and_iff_right h, ← ham_self (range_nodup _), step_five,
      ← graphWord_listGraph _ _ (link_symm _) (link_irrefl _), mem_graphWord three]
    refine ham_places (triples_nodup _) (code := fun w => ((range (readList x))[w.1], w.2))
      (fun v w e => ?_) (fun _ => mem_triples) fun v w => ?_
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (Fin.ext ((range_nodup _).getElem_inj_iff.mp e.1)) e.2
    · have hi (i j : Fin (range (readList x)).length) :
          (range (readList x))[i] = (range (readList x))[j] ↔ i = j :=
        ⟨fun e => Fin.ext ((range_nodup _).getElem_inj_iff.mp e), fun e => by rw [e]⟩
      simp only [Joined, Edge, link, edge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hi]
  · next h =>
    refine iff_of_false (fun h' => h h'.1) ?_
    rw [mem_graphWord le_rfl, hamCycle_iff]
    rintro ⟨f, -, h⟩
    exact h 0

lemma poly_reduction : Poly reduction := by
  have ht : Poly triples := Poly.flatMap (Poly.range .id)
    (f := fun _ u => [((u, 0) : Word × Fin 3), (u, 1), (u, 2)]) (by fun_prop)
  have he (p q : Word × (Word × Fin 3) × Word × Fin 3 → Word × Fin 3) (hp : Poly p) (hq : Poly q) :
      Poly fun a => edge (readList a.1) (p a) (q a) := by
    have h := Poly.arcs (M := fun a : Word × (Word × Fin 3) × Word × Fin 3 => readList a.1)
      (by fun_prop) hp.fst' hq.fst'
    unfold edge
    fun_prop
  exact poly_isDigraph.ite (Poly.listWord (Poly.table (ht.comp (by fun_prop))
    (r := fun x => link (readList x)) ((he _ _ (by fun_prop) (by fun_prop)).or
      (he _ _ (by fun_prop) (by fun_prop))))) (.const _)

/-- Part (b): it is NP-complete to decide whether a graph has a Hamilton cycle. -/
theorem hamUndirected_complete : NPComplete hamUndirected :=
  NpFacts.complete_of_reducible hamDirected_complete hamUndirected_inNP
    (reducible_iff_poly.mpr ⟨reduction, poly_reduction, reduction_iff⟩)

/-- logic.complexity.hamilton-cycle.proof. The problems of Hamilton cycles in directed graphs and
in graphs are NP-complete. -/
theorem hamilton_cycle : NPComplete hamDirected ∧ NPComplete hamUndirected :=
  ⟨hamDirected_complete, hamUndirected_complete⟩

end Arche.Lessons.HardTours.HamiltonUndirected
