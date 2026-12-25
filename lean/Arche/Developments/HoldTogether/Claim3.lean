import Arche.Lessons.First.W9Graphs.Alkanes

set_option autoImplicit false

open SimpleGraph Finset

namespace Arche.Developments.HoldTogether.Claim3

/-!
# Shapes of molecules

The number of trees up to isomorphism is found leaf by leaf. A tree with `n + 1 ≥ 2` vertices has a
leaf, and without it a tree with `n` vertices remains. So every tree with `n + 1` vertices comes from
one of the listed trees with `n` vertices by a new leaf at one of the `n` places, and for each of these
places an isomorphism with a tree of the next list is given. The trees of a list are told apart by the
sum of `d(x) d(y)` over all pairs of neighbours.
-/

/-! ### A new leaf -/

/-- The graph `H` with one new vertex `none`, whose only neighbour is `w`. -/
def leafAt {W : Type*} (H : SimpleGraph W) (w : W) : SimpleGraph (Option W) where
  Adj
    | some a, some b => H.Adj a b
    | some a, none => a = w
    | none, some b => b = w
    | none, none => False
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact H.adj_symm h⟩
  loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact H.irrefl h⟩

/-- Isomorphic graphs give isomorphic graphs, with the new leaf at the corresponding place. -/
def leafAtIso {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') (w : W) :
    leafAt H w ≃g leafAt H' (e w) where
  toEquiv := e.toEquiv.optionCongr
  map_rel_iff' := by
    rintro (_ | a) (_ | b)
    · exact Iff.rfl
    · exact e.injective.eq_iff
    · exact e.injective.eq_iff
    · exact e.map_adj_iff

/-- A tree with at least two vertices is a smaller tree with a new leaf. -/
theorem take_leaf {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) (tree : G.IsTree)
    (card : Fintype.card V = n + 2) :
    ∃ (H : SimpleGraph (Fin (n + 1))) (w : Fin (n + 1)), H.IsTree ∧ Nonempty (G ≃g leafAt H w) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z, hz⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hu, only⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
  let R := G.induce {x | x ≠ z}
  have treeR : R.IsTree :=
    ⟨tree.connected.induce_compl_singleton_of_degree_eq_one hz, tree.isAcyclic.induce _⟩
  have size : Fintype.card {x // x ≠ z} = n + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card]; rfl
  let f : {x // x ≠ z} ≃ Fin (n + 1) := Fintype.equivFinOfCardEq size
  let H : SimpleGraph (Fin (n + 1)) := R.map f.toEmbedding
  let i : R ≃g H := Iso.map f R
  have g : leafAt R ⟨u, hu.ne'⟩ ≃g G :=
    { toEquiv := Equiv.optionSubtypeNe z
      map_rel_iff' := by
        rintro (_ | a) (_ | b)
        · simp [leafAt]
        · exact ⟨fun h => Subtype.ext (only _ h), fun h => by
            obtain rfl : b = ⟨u, hu.ne'⟩ := h; exact hu⟩
        · exact ⟨fun h => Subtype.ext (only _ h.symm), fun h => by
            obtain rfl : a = ⟨u, hu.ne'⟩ := h; exact hu.symm⟩
        · exact Iff.rfl }
  exact ⟨H, i ⟨u, hu.ne'⟩, i.isTree_iff.mp treeR, ⟨g.symm.trans (leafAtIso i _)⟩⟩

/-! ### The lists -/

/-- The graph on `0, …, n` in which each `i + 1` is joined to the smaller number `p i`. -/
def grow {n : ℕ} (p : Fin n → ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj a b := ∃ i : Fin n, p i ≤ i ∧ ((a.1 = i + 1 ∧ b.1 = p i) ∨ (b.1 = i + 1 ∧ a.1 = p i))
  symm := ⟨fun _ _ ⟨i, h, k⟩ => ⟨i, h, k.symm⟩⟩
  loopless := ⟨fun _ ⟨i, h, k⟩ => by omega⟩

instance {n : ℕ} (p : Fin n → ℕ) : DecidableRel (grow p).Adj := fun a b => by
  unfold grow; infer_instance

instance {W : Type*} [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) :
    DecidableRel (leafAt H w).Adj
  | some a, some b => inferInstanceAs (Decidable (H.Adj a b))
  | some a, none => inferInstanceAs (Decidable (a = w))
  | none, some b => inferInstanceAs (Decidable (b = w))
  | none, none => inferInstanceAs (Decidable False)

/-- If every number is joined to a smaller one in this way, the graph is a tree: it is connected and
has at most `n` edges. -/
theorem grow_tree {n : ℕ} (p : Fin n → ℕ) (h : ∀ i, p i ≤ i) : (grow p).IsTree := by
  have down : ∀ k (hk : k < n + 1), (grow p).Reachable ⟨k, hk⟩ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | k
      · exact .rfl
      · have le := h ⟨k, by omega⟩
        have adj : (grow p).Adj ⟨k + 1, hk⟩ ⟨p ⟨k, by omega⟩, by simp only at le; omega⟩ :=
          ⟨⟨k, by omega⟩, le, .inl ⟨rfl, rfl⟩⟩
        exact adj.reachable.trans (ih _ (by simp only at le; omega) _)
  have conn : (grow p).Connected := ⟨fun x y => (down x x.2).trans (down y y.2).symm⟩
  have few : (grow p).edgeSet.ncard ≤ n := by
    let f (i : Fin n) : Sym2 (Fin (n + 1)) := s(i.succ, ⟨p i, by have := h i; omega⟩)
    have sub : (grow p).edgeSet ⊆ Set.range f := by
      intro e
      induction e using Sym2.inductionOn with | _ a b =>
      rintro ⟨i, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨i, Sym2.eq_iff.mpr (.inl ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩)⟩
      · exact ⟨i, Sym2.eq_iff.mpr (.inr ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩)⟩
    calc _ ≤ (Set.range f).ncard := Set.ncard_le_ncard sub (Set.toFinite _)
      _ ≤ n := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)
  have many := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at many
  refine isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Every tree on `Fin (n + 1)` is isomorphic to one of the list `c`. -/
def Complete {n k : ℕ} (c : Fin k → Fin n → ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin (n + 1)), G.IsTree → ∃ j, Nonempty (G ≃g grow (c j))

/-- The vertices of the smaller tree keep their numbers, and the new leaf gets the last one. -/
def number {n : ℕ} : Option (Fin (n + 1)) → Fin (n + 2)
  | some a => a.castSucc
  | none => Fin.last _

/-- From one list to the next. For the tree `j` and a new leaf at `w` the table `t` names a tree of the
next list and an isomorphism with it. -/
theorem next {n k k' : ℕ} {c : Fin k → Fin n → ℕ} {c' : Fin k' → Fin (n + 1) → ℕ}
    (t : Fin k → Fin (n + 1) → Fin k' × (Fin (n + 2) → Fin (n + 2)))
    (ok : ∀ j w, (∀ a b, (t j w).2 a = (t j w).2 b → a = b) ∧
      ∀ a b, (grow (c' (t j w).1)).Adj ((t j w).2 (number a)) ((t j w).2 (number b)) ↔
        (leafAt (grow (c j)) w).Adj a b)
    (all : Complete c) : Complete c' := by
  intro G tree
  obtain ⟨H, w, treeH, ⟨e⟩⟩ := take_leaf (n := n) G tree (by simp)
  obtain ⟨j, ⟨i⟩⟩ := all H treeH
  obtain ⟨inj, adj⟩ := ok j (i w)
  have numInj : Function.Injective (number (n := n)) := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (Fin.castSucc_lt_last b).ne
    · exact absurd h (Fin.castSucc_lt_last a).ne
    · exact congrArg some (Fin.castSucc_injective _ h)
  have bij : Function.Bijective fun a => (t j (i w)).2 (number a) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => numInj (inj _ _ h), by simp⟩
  let g : leafAt (grow (c j)) (i w) ≃g grow (c' (t j (i w)).1) :=
    { toEquiv := Equiv.ofBijective _ bij
      map_rel_iff' := adj _ _ }
  exact ⟨_, ⟨(e.trans (leafAtIso i w)).trans g⟩⟩

/-- The trees with four vertices: the chain and the star. -/
def four : Fin 2 → Fin 3 → ℕ := ![![0, 1, 2], ![0, 0, 0]]

/-- The trees with five vertices: the chain, the chain of four with a branch, the star. -/
def five : Fin 3 → Fin 4 → ℕ := ![![0, 1, 2, 3], ![0, 1, 2, 1], ![0, 0, 0, 0]]

/-- The trees with six vertices: the chain, the chain of five with a branch at the second or at the
third vertex, and the chain of four with two branches at one inner vertex or with one at each. The last
is the star, whose centre has degree `5`. -/
def six : Fin 6 → Fin 5 → ℕ :=
  ![![0, 1, 2, 3, 4], ![0, 1, 2, 3, 1], ![0, 1, 2, 3, 2], ![0, 1, 2, 1, 1], ![0, 1, 2, 1, 2],
    ![0, 0, 0, 0, 0]]

theorem all_one : Complete (![![]] : Fin 1 → Fin 0 → ℕ) := fun G _ =>
  ⟨0, ⟨{ toEquiv := Equiv.refl _
         map_rel_iff' := fun {a b} => by
          obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
          simp }⟩⟩

theorem all_two : Complete (![![0]] : Fin 1 → Fin 1 → ℕ) :=
  next (![![(0, ![0, 1])]]) (by decide) all_one

theorem all_three : Complete (![![0, 1]] : Fin 1 → Fin 2 → ℕ) :=
  next (![![(0, ![1, 0, 2]),
      (0, ![0, 1, 2])]]) (by decide) all_two

theorem all_four : Complete four :=
  next (![![(0, ![1, 2, 3, 0]),
      (1, ![1, 0, 2, 3]),
      (0, ![0, 1, 2, 3])]]) (by decide +kernel) all_three

theorem all_five : Complete five :=
  next (![![(0, ![1, 2, 3, 4, 0]),
      (1, ![0, 1, 2, 3, 4]),
      (1, ![3, 2, 1, 0, 4]),
      (0, ![0, 1, 2, 3, 4])],
    ![(2, ![0, 1, 2, 3, 4]),
      (1, ![1, 2, 0, 4, 3]),
      (1, ![1, 0, 2, 4, 3]),
      (1, ![1, 0, 4, 2, 3])]]) (by decide +kernel) all_four

theorem all_six : Complete six :=
  next (![![(0, ![1, 2, 3, 4, 5, 0]),
      (1, ![0, 1, 2, 3, 4, 5]),
      (2, ![0, 1, 2, 3, 4, 5]),
      (1, ![4, 3, 2, 1, 0, 5]),
      (0, ![0, 1, 2, 3, 4, 5])],
    ![(2, ![1, 2, 3, 4, 5, 0]),
      (3, ![0, 1, 2, 3, 4, 5]),
      (4, ![0, 1, 2, 3, 4, 5]),
      (1, ![0, 1, 2, 3, 5, 4]),
      (2, ![5, 2, 1, 0, 3, 4])],
    ![(5, ![0, 1, 2, 3, 4, 5]),
      (3, ![1, 2, 0, 4, 5, 3]),
      (3, ![1, 0, 2, 4, 5, 3]),
      (3, ![1, 0, 4, 2, 5, 3]),
      (3, ![1, 0, 4, 5, 2, 3])]]) (by decide +kernel) all_five

/-! ### Different trees -/

/-- The sum of `d(x) d(y)` over all ordered pairs of neighbours. -/
def weight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ x, ∑ y, if G.Adj x y then G.degree x * G.degree y else 0

theorem weight_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : weight G = weight H := by
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => Fintype.sum_equiv e.toEquiv _ _ fun y => ?_
  change _ = if H.Adj (e x) (e y) then H.degree (e x) * H.degree (e y) else 0
  simp only [e.map_adj_iff, e.degree_eq]

/-! ### The number of shapes -/

/-- The trees on `n` named vertices in which every vertex has at most four neighbours. -/
abbrev Carbon (n : ℕ) :=
  {G : SimpleGraph (Fin n) // G.IsTree ∧ ∀ x, (G.neighborSet x).ncard ≤ 4}

/-- Two of them have the same shape if they are isomorphic. -/
instance shape (n : ℕ) : Setoid (Carbon n) where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem ncard_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.neighborSet x).ncard = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

/-- A list of `k` such trees of different weights that has every shape gives the number `k`. -/
theorem count {n k : ℕ} (c : Fin k → Fin n → ℕ) (low : ∀ j i, c j i ≤ i)
    (deg : ∀ j x, (grow (c j)).degree x ≤ 4)
    (diff : ∀ i j, weight (grow (c i)) = weight (grow (c j)) → i = j)
    (all : ∀ G : Carbon (n + 1), ∃ j, Nonempty (G.1 ≃g grow (c j))) :
    Nat.card (Quotient (shape (n + 1))) = k := by
  let T (j : Fin k) : Carbon (n + 1) :=
    ⟨grow (c j), grow_tree _ (low j), fun x => (ncard_degree _ x).trans_le (deg j x)⟩
  have bij : Function.Bijective fun j => (⟦T j⟧ : Quotient (shape (n + 1))) := by
    constructor
    · intro i j h
      obtain ⟨e⟩ := Quotient.exact h
      exact diff i j (weight_eq e)
    · intro q
      induction q using Quotient.inductionOn with | _ G =>
      obtain ⟨j, ⟨e⟩⟩ := all G
      exact ⟨j, Quotient.sound ⟨e.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem count_four : Nat.card (Quotient (shape 4)) = 2 :=
  count four (by decide) (by decide +kernel) (by decide +kernel) fun G => all_four G.1 G.2.1

theorem count_five : Nat.card (Quotient (shape 5)) = 3 :=
  count five (by decide) (by decide +kernel) (by decide +kernel) fun G => all_five G.1 G.2.1

theorem count_six : Nat.card (Quotient (shape 6)) = 5 := by
  refine count (fun j => six j.castSucc) (by decide) (by decide +kernel) (by decide +kernel)
    fun G => ?_
  obtain ⟨j, ⟨e⟩⟩ := all_six G.1 G.2.1
  induction j using Fin.lastCases with
  | cast j => exact ⟨j, ⟨e⟩⟩
  | last =>
    -- the star has a vertex with five neighbours
    exfalso
    classical
    have h := G.2.2 (e.symm 0)
    rw [ncard_degree, e.symm.degree_eq] at h
    have : (grow (six (Fin.last 5))).degree 0 = 5 := by decide +kernel
    omega

/-! ### Carbon and hydrogen -/

open Arche.Lessons.First.W9Graphs.Alkanes

/-- With three carbon atoms there are at least six hydrogen atoms: at most two of the four neighbours
of a carbon atom are carbon atoms, and each hydrogen atom has only one neighbour. -/
theorem three_carbon {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {h : ℕ}
    (M : Molecule G 3 h) : 6 ≤ h := by
  classical
  let C := univ.filter fun v => G.degree v = 4
  let H := univ.filter fun v => G.degree v = 1
  have swap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := H) G.Adj
  have left : ∀ c ∈ C, 2 ≤ #(H.bipartiteAbove G.Adj c) := by
    intro c hc
    have cover : G.neighborFinset c ⊆ C.erase c ∪ H.bipartiteAbove G.Adj c := by
      intro x hx
      have adj := (G.mem_neighborFinset c x).mp hx
      rcases M.bonds x with d | d
      · exact mem_union_left _ (mem_erase.mpr ⟨adj.ne', by simp [C, d]⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp [H, d], adj⟩)
    have h1 := (card_le_card cover).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, (mem_filter.mp hc).2, card_erase_of_mem hc,
      show #C = 3 from M.carbon] at h1
    omega
  have right : ∀ x ∈ H, #(C.bipartiteBelow G.Adj x) ≤ 1 := by
    intro x hx
    rw [← (mem_filter.mp hx).2, ← card_neighborFinset_eq_degree]
    exact card_le_card fun c hc => (G.mem_neighborFinset x c).mpr (mem_filter.mp hc).2.symm
  have h1 := card_nsmul_le_sum C _ 2 left
  have h2 := sum_le_card_nsmul H _ 1 right
  rw [show #C = 3 from M.carbon] at h1
  rw [show #H = h from M.hydrogen] at h2
  simp only [smul_eq_mul] at h1 h2
  omega

/-- Three carbon atoms `(i, 0)`, any two joined, each with the hydrogen atoms `(i, 1)`, `(i, 2)`. -/
def ring3 : SimpleGraph (Fin 3 × Fin 3) where
  Adj a b := (a.2 = 0 ∧ b.2 = 0 ∧ a.1 ≠ b.1) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ (a.2 = 0 ∨ b.2 = 0))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel ring3.Adj := fun a b => by unfold ring3; infer_instance

theorem ring3_molecule : Molecule ring3 3 6 where
  connected := by
    have all (a : Fin 3 × Fin 3) : ring3.Reachable a (0, 0) := by
      have up : ring3.Reachable a (a.1, 0) := by
        by_cases h : a.2 = 0
        · rw [← h]
        · exact Adj.reachable (.inr ⟨rfl, h, .inr rfl⟩)
      by_cases h : a.1 = 0
      · rwa [h] at up
      · exact up.trans (Adj.reachable (.inl ⟨rfl, rfl, h⟩))
    exact ⟨fun a b => (all a).trans (all b).symm⟩
  bonds := by decide +kernel
  carbon := by decide +kernel
  hydrogen := by decide +kernel
  pos := by norm_num

/-- m3. Up to isomorphism there are `2`, `3` and `5` trees with `4`, `5` and `6` vertices in which all
degrees are at most `4`.

Let `G` be connected, with `k ≥ 1` vertices of degree `4`, `h` of degree `1` and no others; this is
`Molecule G k h`. Then `m - n + 1 = k + 1 - h/2` and `h` is even, and `G` has no cycle exactly if
`h = 2k + 2`. For `k = 6` and `h = 12` the number is `1`.

For `k = 3` there is no such graph with `h = 4`, and there is one with `h = 6`. -/
theorem certificate :
    (Nat.card (Quotient (shape 4)) = 2 ∧ Nat.card (Quotient (shape 5)) = 3 ∧
      Nat.card (Quotient (shape 6)) = 5) ∧
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k h : ℕ),
      Molecule G k h →
        (G.edgeSet.ncard - Fintype.card V + 1 : ℚ) = k + 1 - h / 2 ∧ Even h ∧
        (G.IsAcyclic ↔ h = 2 * k + 2) ∧
        (k = 6 → h = 12 → (G.edgeSet.ncard - Fintype.card V + 1 : ℤ) = 1)) ∧
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], ¬ Molecule G 3 4) ∧
    ∃ (G : SimpleGraph (Fin 3 × Fin 3)) (_ : DecidableRel G.Adj), Molecule G 3 6 := by
  refine ⟨⟨count_four, count_five, count_six⟩, fun G _ k h M => ?_,
    fun G _ M => by have := three_carbon M; omega, ring3, inferInstance, ring3_molecule⟩
  obtain ⟨n, m⟩ := numbers M
  refine ⟨?_, ⟨G.edgeSet.ncard - 2 * k, by omega⟩, partA M, fun hk hh => by omega⟩
  have : (2 : ℚ) * G.edgeSet.ncard = 4 * k + h := by exact_mod_cast m
  rw [n]
  push_cast
  linarith

end Arche.Developments.HoldTogether.Claim3
