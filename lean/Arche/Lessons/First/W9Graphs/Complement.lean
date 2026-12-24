import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! The trains form a graph `G` with the cities as vertices, and the buses its complement `Gᶜ`. -/

namespace Arche.Lessons.First.W9Graphs.Complement
open SimpleGraph
variable {V : Type*}

/-- Step 1. If the trains do not connect all cities, two different cities are joined by one bus or
by two. -/
theorem oneChange [Nonempty V] {G : SimpleGraph V} (not : ¬G.Connected) (x y : V) (_ : x ≠ y) :
    Gᶜ.Adj x y ∨ ∃ z, Gᶜ.Adj x z ∧ Gᶜ.Adj z y := by
  -- Cities in different components are joined by a bus.
  have bus (u v : V) (h : ¬G.Reachable u v) : Gᶜ.Adj u v := by
    rw [compl_adj]
    exact ⟨fun e => h (e ▸ Reachable.refl u), fun e => h e.reachable⟩
  by_cases same : G.Reachable x y
  · right
    have : ∃ z, ¬G.Reachable x z := by
      by_contra all
      push Not at all
      exact not ⟨fun u v => (all u).symm.trans (all v)⟩
    obtain ⟨z, hz⟩ := this
    exact ⟨z, bus x z hz, bus z y fun h => hz (same.trans h.symm)⟩
  · exact .inl (bus x y same)

/-- Part (a). -/
theorem either [Nonempty V] (G : SimpleGraph V) : G.Connected ∨ Gᶜ.Connected := by
  by_cases h : G.Connected
  · exact .inl h
  refine .inr ⟨fun x y => ?_⟩
  by_cases eq : x = y
  · exact eq ▸ Reachable.refl x
  rcases oneChange h x y eq with e | ⟨z, e, f⟩
  · exact e.reachable
  · exact e.reachable.trans f.reachable

/-- One change can be necessary: three cities and one train line. -/
theorem changeNeeded : ∃ G : SimpleGraph (Fin 3), ¬G.Connected ∧ ∃ x y, x ≠ y ∧ ¬Gᶜ.Adj x y := by
  let G : SimpleGraph (Fin 3) := edge 0 1
  have adj (u v : Fin 3) : G.Adj u v → v ≠ 2 := by
    simp only [G, edge_adj]
    omega
  refine ⟨G, fun h => ?_, 0, 1, by decide, fun h => ?_⟩
  · obtain ⟨w⟩ := h.preconnected 2 0
    cases w with
    | cons e _ => exact adj _ _ e.symm rfl
  · rw [compl_adj] at h
    exact h.2 (by simp [G, edge_adj])

/-- Every pair of cities has exactly one line. -/
lemma pairs [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  rw [← Set.ncard_union_eq (disjoint_edgeSet.mpr disjoint_compl_right) (Set.toFinite _)
    (Set.toFinite _), ← edgeSet_sup, sup_compl_eq_top, ← card_edgeFinset_top_eq_card_choose_two,
    ← coe_edgeFinset, Set.ncard_coe_finset]

/-- Step 2. Two connected networks need `2 (n - 1)` lines, so `n` is not `2` or `3`. -/
theorem few [Fintype V] {G : SimpleGraph V} (h : G.Connected) (k : Gᶜ.Connected) :
    Fintype.card V ≠ 2 ∧ Fintype.card V ≠ 3 := by
  have a := h.card_vert_le_card_edgeSet_add_one
  have b := k.card_vert_le_card_edgeSet_add_one
  have c := pairs G
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at a b
  constructor <;> intro n <;> rw [n] at a b c <;> simp [Nat.choose] at c <;> omega

/-- Step 2, one city: there is nothing to connect. -/
lemma one (G : SimpleGraph (Fin 1)) : G.Connected :=
  ⟨fun x y => Subsingleton.elim x y ▸ Reachable.refl x⟩

/-- Step 3. The trains form the path `1, 2, …, n`; the city `i` is called `i - 1` here. -/
theorem many {n : ℕ} (h : 4 ≤ n) : (pathGraph n).Connected ∧ (pathGraph n)ᶜ.Connected := by
  refine ⟨connected_pathGraph.mpr (by omega), ?_⟩
  have bus (i j : Fin n) (far : i.val + 2 ≤ j.val) : (pathGraph n)ᶜ.Adj i j := by
    rw [compl_adj, pathGraph_adj]
    exact ⟨fun e => by rw [e] at far; omega, by omega⟩
  let c1 : Fin n := ⟨0, by omega⟩
  let c2 : Fin n := ⟨1, by omega⟩
  let c4 : Fin n := ⟨3, by omega⟩
  have from1 (j : Fin n) : (pathGraph n)ᶜ.Reachable c1 j := by
    by_cases h0 : j.val = 0
    · rw [show j = c1 from Fin.ext h0]
    by_cases h1 : j.val = 1
    · rw [show j = c2 from Fin.ext h1]
      exact (bus c1 c4 (by simp [c1, c4])).reachable.trans
        (bus c2 c4 (by simp [c2, c4])).symm.reachable
    · exact (bus c1 j (by simp only [c1]; omega)).reachable
  have : Nonempty (Fin n) := ⟨c1⟩
  exact ⟨fun x y => (from1 x).symm.trans (from1 y)⟩

/-- `x.comb.walks.complement.solution`: (a), (b) with a case in which one change is needed, and (c)
for every number `n ≥ 1` of cities. -/
theorem complement :
    (∀ (V : Type*) [Nonempty V] (G : SimpleGraph V), (G.Connected ∨ Gᶜ.Connected) ∧
      (¬G.Connected → ∀ x y, x ≠ y → Gᶜ.Adj x y ∨ ∃ z, Gᶜ.Adj x z ∧ Gᶜ.Adj z y)) ∧
    (∃ G : SimpleGraph (Fin 3), ¬G.Connected ∧ ∃ x y, x ≠ y ∧ ¬Gᶜ.Adj x y) ∧
    ∀ n : ℕ, 1 ≤ n →
      ((∃ G : SimpleGraph (Fin n), G.Connected ∧ Gᶜ.Connected) ↔ n = 1 ∨ 4 ≤ n) := by
  refine ⟨fun V _ G => ⟨either G, oneChange⟩, changeNeeded, fun n pos => ⟨?_, ?_⟩⟩
  · rintro ⟨G, h, k⟩
    have := few h k
    rw [Fintype.card_fin] at this
    omega
  · rintro (rfl | h)
    · exact ⟨⊥, one _, one _⟩
    · exact ⟨pathGraph n, many h⟩

end Arche.Lessons.First.W9Graphs.Complement
