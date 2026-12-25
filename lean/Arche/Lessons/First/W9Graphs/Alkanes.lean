import Arche.Lessons.Graphs.Tree

/-!
# How many hydrogen atoms?

A molecule is a finite connected graph in which every vertex has degree `4` (carbon) or `1`
(hydrogen), with at least one vertex of degree `4`.
-/

namespace Arche.Lessons.First.W9Graphs.Alkanes

open SimpleGraph Finset
open Arche.Lessons.Graphs

variable {V : Type*} [Fintype V]

/-- A molecule with `k ≥ 1` carbon and `h` hydrogen atoms. -/
structure Molecule (G : SimpleGraph V) [DecidableRel G.Adj] (k h : ℕ) : Prop where
  connected : G.Connected
  bonds : ∀ v, G.degree v = 4 ∨ G.degree v = 1
  carbon : #{v | G.degree v = 4} = k
  hydrogen : #{v | G.degree v = 1} = h
  pos : 1 ≤ k

/-- The numbers `r` such that some `r` bonds can be removed so that no ring is left. -/
def Enough (G : SimpleGraph V) : Set ℕ :=
  {r | ∃ S ⊆ G.edgeSet, S.ncard = r ∧ (G.deleteEdges S).IsAcyclic}

/-- Removing `S` leaves `m - |S|` edges. -/
theorem removed (G : SimpleGraph V) {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (G.deleteEdges S).edgeSet.ncard + S.ncard = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_add_ncard_of_subset hS (Set.toFinite _)

/-- A graph with `n ≥ 1` vertices and no cycle has at most `n - 1` edges: `n` minus the number of
its components. -/
theorem forest_edges [Nonempty V] {F : SimpleGraph V} (ac : F.IsAcyclic) :
    F.edgeSet.ncard + 1 ≤ Fintype.card V := by
  have eq := (Tree.count F).2.mpr ac
  have : 0 < Tree.c F := Nat.card_pos
  omega

/-- Step 1. In a connected graph with `n` vertices and `m` edges the least number of edges whose
removal leaves no cycle is `m - (n - 1)`; here `n ≤ m + 1`. -/
theorem superfluous {G : SimpleGraph V} (conn : G.Connected) :
    Fintype.card V ≤ G.edgeSet.ncard + 1 ∧
      IsLeast (Enough G) (G.edgeSet.ncard + 1 - Fintype.card V) := by
  have := conn.nonempty
  -- A spanning tree has `n - 1` edges.
  obtain ⟨T, le, t⟩ := Tree.spanning G conn
  have mT := ((Tree.equivalent T).1.mp t).2
  have pos := Fintype.card_pos (α := V)
  have sub : G.edgeSet \ T.edgeSet ⊆ G.edgeSet := Set.sdiff_subset
  have rest : G.deleteEdges (G.edgeSet \ T.edgeSet) = T := by
    ext a b
    simp only [deleteEdges_adj, Set.mem_sdiff, mem_edgeSet]
    exact ⟨fun h => by tauto, fun h => ⟨le h, fun g => g.2 h⟩⟩
  have num := removed G sub
  rw [rest] at num
  refine ⟨by omega, ⟨_, sub, by omega, by rw [rest]; exact t.isAcyclic⟩, ?_⟩
  -- At least `m - (n - 1)` edges must go.
  rintro r ⟨S, hS, rfl, ac⟩
  have := forest_edges ac
  have := removed G hS
  omega

/-- Step 2, the count of atoms and the handshake lemma: `n = k + h` and `2m = 4k + h`. -/
theorem numbers {G : SimpleGraph V} [DecidableRel G.Adj] {k h : ℕ} (M : Molecule G k h) :
    Fintype.card V = k + h ∧ 2 * G.edgeSet.ncard = 4 * k + h := by
  classical
  have other : univ.filter (fun v => ¬ G.degree v = 4) = univ.filter (fun v => G.degree v = 1) := by
    ext v
    have := M.bonds v
    simp only [mem_filter, mem_univ, true_and]
    omega
  constructor
  · have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => G.degree v = 4)
    rw [other, M.carbon, M.hydrogen, card_univ] at this
    exact this.symm
  · have m : G.edgeSet.ncard = #G.edgeFinset := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    rw [m, ← G.sum_degrees_eq_twice_card_edges,
      ← sum_filter_add_sum_filter_not univ (fun v => G.degree v = 4), other,
      sum_congr rfl (g := fun _ => 4) (fun v hv => (mem_filter.mp hv).2),
      sum_congr rfl (g := fun _ => 1) (fun v hv => (mem_filter.mp hv).2)]
    simp only [sum_const, smul_eq_mul, M.carbon, M.hydrogen]
    omega

/-- Part (c). The least number of bonds is `k + 1 - h/2`, for all `k` and `h`. -/
theorem partC {G : SimpleGraph V} [DecidableRel G.Adj] {k h : ℕ} (M : Molecule G k h) :
    ∃ r, IsLeast (Enough G) r ∧ (r : ℚ) = k + 1 - h / 2 := by
  obtain ⟨le, least⟩ := superfluous M.connected
  obtain ⟨n, m⟩ := numbers M
  refine ⟨_, least, ?_⟩
  rw [Nat.cast_sub le, n]
  have : (2 : ℚ) * G.edgeSet.ncard = 4 * k + h := by exact_mod_cast m
  push_cast
  linarith

/-- There is no ring exactly if the least number is `0`. -/
theorem no_ring_iff {G : SimpleGraph V} {r : ℕ} (least : IsLeast (Enough G) r) :
    G.IsAcyclic ↔ r = 0 := by
  constructor
  · intro ac
    exact Nat.le_zero.mp (least.2 ⟨∅, Set.empty_subset _, Set.ncard_empty _, by simpa using ac⟩)
  · rintro rfl
    obtain ⟨S, _, zero, ac⟩ := least.1
    rw [Set.ncard_eq_zero (Set.toFinite _)] at zero
    simpa [zero] using ac

/-- Part (a), with its converse: there is no ring exactly if `h = 2k + 2`. -/
theorem partA {G : SimpleGraph V} [DecidableRel G.Adj] {k h : ℕ} (M : Molecule G k h) :
    G.IsAcyclic ↔ h = 2 * k + 2 := by
  obtain ⟨r, least, eq⟩ := partC M
  rw [no_ring_iff least]
  have clear : 2 * r + h = 2 * k + 2 := by
    have : (2 : ℚ) * r + h = 2 * k + 2 := by rw [eq]; ring
    exact_mod_cast this
  omega

/-- Part (b). With `6` carbon and `12` hydrogen atoms there is a ring, and the least number of
bonds is `1`. -/
theorem partB {G : SimpleGraph V} [DecidableRel G.Adj] (M : Molecule G 6 12) :
    ¬ G.IsAcyclic ∧ IsLeast (Enough G) 1 := by
  refine ⟨fun ac => by simpa using (partA M).mp ac, ?_⟩
  obtain ⟨r, least, eq⟩ := partC M
  have : r = 1 := by
    have : (r : ℚ) = 1 := by rw [eq]; norm_num
    exact_mod_cast this
  exact this ▸ least

/-- A ring of six carbon atoms `(i, 0)`, each with the two hydrogen atoms `(i, 1)`, `(i, 2)`. -/
def ring : SimpleGraph (Fin 6 × Fin 3) where
  Adj a b := (a.2 = 0 ∧ b.2 = 0 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨
    (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ (a.2 = 0 ∨ b.2 = 0))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel ring.Adj := fun a b => by unfold ring; infer_instance

/-- Molecules as in part (b) exist. -/
theorem ring_molecule : Molecule ring 6 12 where
  connected := by
    have next (i : Fin 6) : ring.Reachable (i, 0) (i + 1, 0) :=
      Adj.reachable (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
    have carbon (i : Fin 6) : ring.Reachable (0, 0) (i, 0) := by
      have r1 := next 0
      have r2 := r1.trans (next 1)
      have r3 := r2.trans (next 2)
      have r4 := r3.trans (next 3)
      have r5 := r4.trans (next 4)
      fin_cases i
      exacts [.rfl, r1, r2, r3, r4, r5]
    have all (a : Fin 6 × Fin 3) : ring.Reachable (0, 0) a := by
      obtain ⟨i, j⟩ := a
      by_cases hj : j = 0
      · exact hj ▸ carbon i
      · exact (carbon i).trans (Adj.reachable (Or.inr ⟨rfl, Ne.symm hj, Or.inl rfl⟩))
    exact ⟨fun a b => (all a).symm.trans (all b)⟩
  bonds := by decide
  carbon := by decide
  hydrogen := by decide
  pos := by norm_num

/-- x.comb.walks.alkanes.solution. (a) Without a ring `h = 2k + 2`, and conversely. (b) The case
`k = 6`, `h = 12`. (c) The least number of bonds is `k + 1 - h/2`. -/
theorem alkanes (G : SimpleGraph V) [DecidableRel G.Adj] (k h : ℕ) (M : Molecule G k h) :
    (G.IsAcyclic ↔ h = 2 * k + 2) ∧
    (k = 6 → h = 12 → ¬ G.IsAcyclic ∧ IsLeast (Enough G) 1) ∧
    ∃ r, IsLeast (Enough G) r ∧ (r : ℚ) = k + 1 - h / 2 := by
  refine ⟨partA M, ?_, partC M⟩
  rintro rfl rfl
  exact partB M

end Arche.Lessons.First.W9Graphs.Alkanes
