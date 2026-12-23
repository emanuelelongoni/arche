import Mathlib
import Arche.Lessons.RandomGraphs.Shared

/-! Auxiliary for `Giant`: the exploration of a graph vertex by vertex, without probability. The
neighbours of the vertex that is finished in the step `t` are given by a set `R t a`; for a graph this
is the set of the neighbours of `a`, and for independent trials a random set. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Exploration

variable {V : Type} [Fintype V] [Nonempty V]

/-- The active vertices and the vertices not yet found. The other vertices are finished. -/
abbrev State (V : Type) := Finset V × Finset V

/-- The vertex that is finished next: an active one, or, if no vertex is active, an unfound one. -/
def next (σ : State V) : V :=
  if h : σ.1.Nonempty then h.choose else if h : σ.2.Nonempty then h.choose else Classical.arbitrary V

/-- One step: the vertex `a` is finished, and its neighbours among the unfound vertices, given by the
set `M`, become active. -/
def step (M : V → Finset V) (σ : State V) : State V :=
  (σ.1.erase (next σ) ∪ σ.2.erase (next σ) ∩ M (next σ), σ.2.erase (next σ) \ M (next σ))

/-- The state after `t` steps. -/
def run (R : ℕ → V → Finset V) (σ : State V) : ℕ → State V
  | 0 => σ
  | t + 1 => step (R t) (run R σ t)

omit [Fintype V] in
lemma run_succ (R : ℕ → V → Finset V) (σ : State V) (t : ℕ) :
    run R σ (t + 1) = run (fun s => R (s + 1)) (step (R 0) σ) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

omit [Fintype V] in
lemma next_mem {σ : State V} (h : σ.1.Nonempty) : next σ ∈ σ.1 := by
  rw [next, dite_eq_left h]; exact h.choose_spec

omit [Fintype V] in
lemma next_mem_union {σ : State V} (h : (σ.1 ∪ σ.2).Nonempty) : next σ ∈ σ.1 ∪ σ.2 := by
  by_cases h1 : σ.1.Nonempty
  · exact mem_union_left _ (next_mem h1)
  · have h2 : σ.2.Nonempty := by
      rw [not_nonempty_iff_eq_empty] at h1
      rwa [h1, empty_union] at h
    rw [next, dite_eq_right h1, dite_eq_left h2]
    exact mem_union_right _ h2.choose_spec

omit [Fintype V] in
lemma step_union (M : V → Finset V) (σ : State V) :
    (step M σ).1 ∪ (step M σ).2 = (σ.1 ∪ σ.2).erase (next σ) := by
  ext v
  simp only [step, mem_union, mem_erase, mem_inter, Finset.mem_sdiff]
  tauto

/-- The numbers and the sets that the exploration keeps. -/
structure Good (σ : State V) (t : ℕ) (τ : State V) : Prop where
  disjoint : Disjoint τ.1 τ.2
  card : #τ.1 + #τ.2 = #σ.1 + #σ.2 - t

omit [Fintype V] in
/-- After `t` steps `t` vertices are finished. -/
lemma good (R : ℕ → V → Finset V) {σ : State V} (h : Disjoint σ.1 σ.2) (t : ℕ) :
    Good σ t (run R σ t) := by
  induction t with
  | zero => exact ⟨h, rfl⟩
  | succ t ih =>
    set τ := run R σ t
    have d : Disjoint (step (R t) τ).1 (step (R t) τ).2 := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      have : v ∈ τ.1 → v ∉ τ.2 := fun h => Finset.disjoint_left.mp ih.disjoint h
      simp only [step, mem_union, mem_erase, mem_inter, Finset.mem_sdiff] at hv hv'
      tauto
    refine ⟨d, ?_⟩
    change #(step (R t) τ).1 + #(step (R t) τ).2 = _
    rw [← card_union_of_disjoint d, step_union]
    have c := ih.card
    rw [← card_union_of_disjoint ih.disjoint] at c
    by_cases ne : (τ.1 ∪ τ.2).Nonempty
    · rw [card_erase_of_mem (next_mem_union ne), c]; omega
    · rw [not_nonempty_iff_eq_empty] at ne
      rw [ne, card_empty] at c
      rw [ne, erase_empty, card_empty]; omega

omit [Fintype V] in
lemma unfound_anti (R : ℕ → V → Finset V) (σ : State V) {s t : ℕ} (h : s ≤ t) :
    (run R σ t).2 ⊆ (run R σ s).2 := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih =>
    exact (sdiff_subset.trans (erase_subset _ _)).trans ih

omit [Fintype V] in
lemma open_anti (R : ℕ → V → Finset V) (σ : State V) {s t : ℕ} (h : s ≤ t) :
    (run R σ t).1 ∪ (run R σ t).2 ⊆ (run R σ s).1 ∪ (run R σ s).2 := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih =>
    rw [run, step_union]
    exact (erase_subset _ _).trans ih

/-! ### The exploration with trials -/

/-- As in the prose: if the trials of the first `t` steps have more than `t` vertices with a success,
some vertex is active after `t` steps. -/
lemma active_of_hit {σ : State V} (h : Disjoint σ.1 σ.2) (hσ : #σ.1 + #σ.2 = Fintype.card V)
    (ω : ℕ → Finset V) (t : ℕ) (N : Finset V) (hN : ∀ v ∈ N, ∃ s < t, v ∈ ω s) (c : t < #N) :
    (run (fun s _ => ω s) σ t).1.Nonempty := by
  have dis : Disjoint N (run (fun s _ => ω s) σ t).2 := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨s, hs, m⟩ := hN v hv
    have := unfound_anti (fun s _ => ω s) σ (Nat.succ_le_of_lt hs) hv'
    exact (Finset.mem_sdiff.mp this).2 m
  have a := card_le_univ (N ∪ (run (fun s _ => ω s) σ t).2)
  rw [card_union_of_disjoint dis] at a
  have b := (good (fun s _ => ω s) h t).card
  rw [← card_pos]
  omega

omit [Fintype V] in
/-- If there is always an active vertex, only the vertices with a success are found. -/
lemma found_le {σ : State V} (h : Disjoint σ.1 σ.2) (ω : ℕ → Finset V) (t : ℕ)
    (act : ∀ s < t, (run (fun s _ => ω s) σ s).1.Nonempty) :
    #σ.2 ≤ #(run (fun s _ => ω s) σ t).2 + ∑ s ∈ range t, #(ω s) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have ih := ih fun s hs => act s (by omega)
    set τ := run (fun s _ => ω s) σ t with hτ
    have a : next τ ∉ τ.2 := Finset.disjoint_left.mp (good _ h t).disjoint (next_mem (act t (by omega)))
    have b : (run (fun s _ => ω s) σ (t + 1)).2 = τ.2 \ ω t := by
      change τ.2.erase (next τ) \ ω t = _
      rw [erase_eq_of_notMem a]
    have c := le_card_sdiff (ω t) τ.2
    rw [b, sum_range_succ]
    omega

/-! ### The exploration of a graph -/

/-- The exploration of `G`. -/
def explore (G : SimpleGraph V) (σ : State V) (t : ℕ) : State V :=
  run (fun _ a => G.neighborFinset a) σ t

/-- No finished vertex has an unfound neighbour. -/
lemma finished (G : SimpleGraph V) {σ : State V} (hσ : σ.1 ∪ σ.2 = univ) (t : ℕ) : ∀ x y,
    x ∉ (explore G σ t).1 ∪ (explore G σ t).2 → G.Adj x y → y ∉ (explore G σ t).2 := by
  induction t with
  | zero => intro x y hx; exact (hx (by rw [explore, run, hσ]; exact mem_univ x)).elim
  | succ t ih =>
    intro x y hx adj hy
    set τ := explore G σ t with hτ
    change x ∉ (step (fun a => G.neighborFinset a) τ).1 ∪ (step (fun a => G.neighborFinset a) τ).2
      at hx
    change y ∈ τ.2.erase (next τ) \ G.neighborFinset (next τ) at hy
    rw [Finset.mem_sdiff, mem_erase, mem_neighborFinset] at hy
    rw [step_union, mem_erase, not_and'] at hx
    by_cases hx' : x ∈ τ.1 ∪ τ.2
    · have e : x = next τ := by simpa using hx hx'
      exact hy.2 (e ▸ adj)
    · exact ih x y hx' adj hy.1.2

/-- The number of the vertices in the component of `v`. -/
def size (G : SimpleGraph V) (v : V) : ℕ := (G.connectedComponentMk v).supp.ncard

/-- The start of the exploration from `v`. -/
def start (v : V) : State V := ({v}, univ.erase v)

omit [Nonempty V] in
lemma start_disjoint (v : V) : Disjoint (start v).1 (start v).2 := by simp [start]

omit [Nonempty V] in
lemma start_union (v : V) : (start v).1 ∪ (start v).2 = univ := by
  ext x; simp [start]

omit [Nonempty V] in
lemma start_card (v : V) : #(start v).1 + #(start v).2 = Fintype.card V := by
  rw [← card_union_of_disjoint (start_disjoint v), start_union, card_univ]

/-- If the component of `v` has at least `k` vertices, there is an active vertex before each of the
first `k` steps. -/
lemma active_of_size (G : SimpleGraph V) (v : V) {k : ℕ} (hk : k ≤ size G v) :
    ∀ t < k, (explore G (start v) t).1.Nonempty := by
  intro t ht
  by_contra emp
  rw [not_nonempty_iff_eq_empty] at emp
  set U := (explore G (start v) t).2 with hU
  have vU : v ∉ U := fun h => by
    have := unfound_anti (fun _ a => G.neighborFinset a) (start v) (Nat.zero_le t) h
    simp [run, start] at this
  have closed : ∀ w, G.Reachable v w → w ∉ U := by
    intro w hw
    rw [reachable_iff_reflTransGen] at hw
    induction hw with
    | refl => exact vU
    | @tail x y _ adj ih =>
      exact finished G (start_union v) t x y (by rw [emp, empty_union]; exact ih) adj
  have sub : (G.connectedComponentMk v).supp ⊆ (Uᶜ : Finset V) := by
    intro w hw
    rw [coe_compl]
    exact closed w (ConnectedComponent.exact hw).symm
  have c := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset, card_compl] at c
  have g := (good (fun _ a => G.neighborFinset a) (start_disjoint v) t).card
  rw [start_card] at g
  change #(explore G (start v) t).1 + #U = _ at g
  rw [emp, card_empty] at g
  have : size G v ≤ _ := c
  omega

/-- The active vertices are in one component, and in the one of the vertex finished before. -/
lemma linked (G : SimpleGraph V) {σ : State V} (hσ : ∀ x ∈ σ.1, ∀ y ∈ σ.1, G.Reachable x y) (t : ℕ) :
    (∀ x ∈ (explore G σ t).1, ∀ y ∈ (explore G σ t).1, G.Reachable x y) ∧
      ∀ x ∈ (explore G σ (t + 1)).1, G.Reachable (next (explore G σ t)) x := by
  have key : ∀ τ : State V, (∀ x ∈ τ.1, ∀ y ∈ τ.1, G.Reachable x y) →
      ∀ x ∈ (step (fun a => G.neighborFinset a) τ).1, G.Reachable (next τ) x := by
    intro τ h x hx
    rw [step, mem_union, mem_inter, mem_neighborFinset] at hx
    rcases hx with hx | hx
    · have hx := (mem_erase.mp hx).2
      exact h _ (next_mem ⟨x, hx⟩) x hx
    · exact hx.2.reachable
  induction t with
  | zero => exact ⟨hσ, key _ hσ⟩
  | succ t ih =>
    have : ∀ x ∈ (explore G σ (t + 1)).1, ∀ y ∈ (explore G σ (t + 1)).1, G.Reachable x y :=
      fun x hx y hy => (ih.2 x hx).symm.trans (ih.2 y hy)
    exact ⟨this, key _ this⟩

/-- While there is always an active vertex, only one component is explored, and in each step one of
its vertices is finished. -/
lemma one_component (G : SimpleGraph V) {σ : State V} (h : σ.1 = ∅) {s m : ℕ}
    (act : ∀ t, s ≤ t → t < s + m → (explore G σ t).1.Nonempty) (hm : 0 < m) :
    ∃ v, m ≤ size G v := by
  let a (i : Fin m) : V := next (explore G σ (s + i))
  have hσ : ∀ x ∈ σ.1, ∀ y ∈ σ.1, G.Reachable x y := by simp [h]
  have reach : ∀ i, ∀ hi : i < m, G.Reachable (a ⟨0, hm⟩) (a ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl _
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans ((linked G hσ (s + i)).2 _
        (next_mem (act (s + (i + 1)) (by omega) (by omega))))
  have inj : Function.Injective a := by
    have : ∀ i j : Fin m, i < j → a i ≠ a j := by
      intro i j hij e
      have hj := mem_union_left (explore G σ (s + j)).2 (next_mem (act (s + j) (by omega) (by omega)))
      have := open_anti (fun _ a => G.neighborFinset a) σ
        (show s + i + 1 ≤ s + j by have := Fin.lt_def.mp hij; omega) hj
      rw [run, step_union, mem_erase] at this
      exact this.1 e.symm
    intro i j e
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · exact this i j l e
    · exact this j i l e.symm
  refine ⟨a ⟨0, hm⟩, ?_⟩
  have c := Set.ncard_le_ncard (s := Set.range a) (t := (G.connectedComponentMk (a ⟨0, hm⟩)).supp) (by
    rintro _ ⟨i, rfl⟩
    exact ConnectedComponent.sound (reach i i.2).symm)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin] at c
  exact c

end Arche.Lessons.RandomGraphs.Exploration
