import Mathlib
import Arche.Lessons.GeoCauchy.Shared

namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Cycle

open SimpleGraph Arche.Lessons.GeoCauchy.Shared

/-- A spanning cycle starting at the prescribed vertex can be oriented so
its first edge is the prescribed directed edge. -/
private theorem directed {V : Type*} [Finite V] (G : SimpleGraph V) (hc : G.Connected)
    (two : ∀ a, (G.neighborSet a).ncard = 2) (a b : V) (hab : G.Adj a b) :
    ∃ p : G.Walk a a, p.IsCycle ∧ p.getVert 1 = b ∧ ∀ x, x ∈ p.support := by
  have cycles : G.IsCycles := fun {x} _ => two x
  obtain ⟨p, hp, verts⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (show a ∈ (G.connectedComponentMk a).supp from rfl) ⟨b, hab⟩
  have visits (x : V) : x ∈ p.support := by
    rw [← Walk.mem_verts_toSubgraph, verts, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hc x a)
  by_cases eq : p.getVert 1 = b
  · exact ⟨p, hp, eq, visits⟩
  have len := hp.three_le_length
  have first : G.Adj a (p.getVert 1) := by
    simpa using p.adj_getVert_succ (i := 0) (by omega)
  have last : G.Adj a (p.reverse.getVert 1) := by
    simpa using p.reverse.adj_getVert_succ (i := 0) (by rw [Walk.length_reverse]; omega)
  have diff : p.getVert 1 ≠ p.reverse.getVert 1 := by
    rw [Walk.getVert_reverse]
    intro h
    have := hp.getVert_injOn' (show 1 < p.length by omega)
      (show p.length - 1 < p.length by omega) h
    omega
  exact ⟨p.reverse, hp.reverse, (cycles.existsUnique_ne_adj first).unique
    ⟨diff, last⟩ ⟨eq, hab⟩, fun x => by simpa using visits x⟩

/-- Cyclically number every vertex of a connected finite 2-regular graph
in the direction specified by an initial edge. -/
theorem cycle {V : Type*} [Finite V] (G : SimpleGraph V) (hc : G.Connected)
    (two : ∀ a, (G.neighborSet a).ncard = 2) (a b : V) (hab : G.Adj a b) :
    ∃ (n : ℕ) (e : ℕ → V), e 0 = a ∧ e 1 = b ∧ 3 ≤ n ∧
      (∀ i < n, ∀ j < n, e i = e j → i = j) ∧ (∀ x, ∃ i < n, e i = x) ∧
      ∀ i < n, G.Adj (e i) (e (nxt n i)) := by
  obtain ⟨p, hp, first, visits⟩ := directed G hc two a b hab
  have len := hp.three_le_length
  refine ⟨p.length, p.getVert, p.getVert_zero, first, len, ?_, ?_, ?_⟩
  · exact fun _ hi _ hj => hp.getVert_injOn' hi hj
  · intro x
    obtain ⟨i, e, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (visits x)
    rcases hi.eq_or_lt with rfl | lt
    · exact ⟨0, by omega, by simpa using e⟩
    · exact ⟨i, lt, e⟩
  · intro i hi
    have adj := p.adj_getVert_succ hi
    unfold nxt
    split
    · next eq => simpa [eq] using adj
    · exact adj

end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Cycle
