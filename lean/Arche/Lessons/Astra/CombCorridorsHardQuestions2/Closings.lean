import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Closings

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cycle
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Choices
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {P Q : List V} {u v w x y : V}

private theorem tour_length (c : Cubic G) (t : Tour G P) (u : V) : 3 ≤ P.length := by
  have sub : G.neighborSet u ⊆ (P.toFinset : Set V) :=
    fun x _ => List.mem_toFinset.mpr (t.all x)
  have le := Set.ncard_le_ncard sub
  rwa [c u, Set.ncard_coe_finset, List.toFinset_card_of_nodup t.simple] at le

/-- Of the two jumps left after excluding the penultimate vertex, precisely the
jump at the starting vertex is forbidden when the tour closes. -/
theorem pivot_count [Finite V] (c : Cubic G) (d : G.Adj u v) (r : IsRoom G u v P)
    (e : P.getLast? = some w) :
    (pivots G u P).ncard = if G.Adj w u then 1 else 2 := by
  let _ : Nontrivial V := ⟨u, v, d.ne⟩
  have drop : pivots G u P = choices G P \ {u} := by
    ext x
    exact ⟨fun ⟨Q, h, n⟩ => ⟨⟨Q, h⟩, n⟩, fun ⟨⟨Q, h⟩, n⟩ => ⟨Q, h, n⟩⟩
  have num := count r.1.1 e
  rw [c w] at num
  rw [drop]
  split
  · rename_i h
    have mem : u ∈ choices G P := by
      obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp r.1.2
      have len : 2 ≤ T.length := by simpa using tour_length c r.1.1 u
      rw [List.getLast?_cons_of_ne_nil (long len)] at e
      exact ⟨_, [], T, rfl, rfl, len, w, e, h.symm⟩
    rw [Set.ncard_sdiff_singleton_of_mem mem, num]
  · rename_i h
    have miss : u ∉ choices G P := fun ⟨_, j⟩ => h (target j e).symm
    rw [Set.sdiff_singleton_eq_self miss, num]

/-- The old endpoint follows the pivot in the target room. -/
private theorem predecessor (j : Jump G P x Q) (e : P.getLast? = some w) :
    ∃ A B, Q = (A ++ [x]) ++ w :: B := by
  obtain ⟨A, B, rfl, rfl, n, _⟩ := j
  rw [last_join _ (by simp), List.getLast?_cons_of_ne_nil (long n)] at e
  obtain ⟨T, hT⟩ := List.head?_eq_some_iff.mp (B.head?_reverse.trans e)
  exact ⟨A, T, by simp [hT]⟩

theorem pivot_unique (t : Tour G P) (a : Jump G P x Q) (b : Jump G P y Q) : x = y := by
  have ne : P ≠ [] := List.ne_nil_of_mem (t.all x)
  have last := List.getLast?_eq_some_getLast ne
  obtain ⟨A, B, hA⟩ := predecessor a last
  obtain ⟨C, D, hC⟩ := predecessor b last
  have nd := (jump_tour t a).simple
  rw [hA] at nd
  have eq := congrArg List.getLast? (split_unique nd (hA.symm.trans hC)).1
  simpa only [List.getLast?_concat, Option.some.injEq] using eq

theorem closed_iff [Finite V] (c : Cubic G) (d : G.Adj u v) (r : IsRoom G u v P) :
    (pivots G u P).ncard = 1 ↔ Closed G P := by
  constructor
  · intro h
    have e := List.getLast?_eq_some_getLast (first_ne r.1.2)
    refine ⟨r.1.1, tour_length c r.1.1 u, u, _, r.1.2, e, ?_⟩
    rw [pivot_count c d r e] at h
    split at h
    · assumption
    · contradiction
  · rintro ⟨_, _, a, b, ha, hb, edge⟩
    obtain rfl : a = u := Option.some.inj (ha.symm.trans r.1.2)
    rw [pivot_count c d r hb, ite_eq_left edge]

private theorem incident (h : used P x y) : x ∈ P ∧ y ∈ P := by
  rcases (used_iff P x y).mp h with m | m <;> exact ⟨m.subset (by simp), m.subset (by simp)⟩

private theorem used_cons :
    used (u :: P) x y ↔ used P x y ∨ ∃ w, P.head? = some w ∧ pair x y u w := by
  cases P <;> simp [used, List.isChain_cons_cons, imp_iff_not_or, or_comm]

/-- In a simple path the first vertex has only the second as a neighbour. -/
private theorem first_edge (nd : (u :: P).Nodup) :
    used (u :: P) u v ↔ P.head? = some v := by
  rw [used_cons]
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact ((List.nodup_cons.mp nd).1 (incident h).1).elim
    · rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hw
  · exact fun h => .inr ⟨v, h, .inl ⟨rfl, rfl⟩⟩

/-- Removing the common first vertex deletes exactly the edges incident to it.
This applies equally to paths and to their closures. -/
private theorem delete_first (p : (u :: P).Nodup) (q : (u :: Q).Nodup)
    (h : ∀ a b, a ≠ u → b ≠ u → (used (u :: P) a b ↔ used (u :: Q) a b)) :
    used P = used Q := by
  funext a b
  apply propext
  have aux {L : List V} (nd : (u :: L).Nodup) (e : used L a b) : a ≠ u ∧ b ≠ u := by
    have n := (List.nodup_cons.mp nd).1
    exact ⟨fun ha => n (ha ▸ (incident e).1), fun hb => n (hb ▸ (incident e).2)⟩
  have eq (ha : a ≠ u) (hb : b ≠ u) : used P a b ↔ used Q a b := by
    simpa [used_cons, pair, ha, hb] using h a b ha hb
  exact ⟨fun e => (eq (aux p e).1 (aux p e).2).mp e,
    fun e => (eq (aux q e).1 (aux q e).2).mpr e⟩

private theorem path_unique (p : P.Nodup) (q : Q.Nodup)
    (s : P.head? = Q.head?) (e : used P = used Q) : P = Q := by
  induction P generalizing Q with
  | nil => simpa using s.symm
  | cons u P ih =>
    obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp (show Q.head? = some u from s.symm)
    have head : P.head? = T.head? := by
      apply Option.ext
      intro v
      rw [← first_edge p, ← first_edge q, e]
    exact congrArg (u :: ·)
      (ih p.of_cons q.of_cons head (delete_first p q (fun _ _ _ _ => by rw [e])))

theorem room_unique (r : IsRoom G u v P) (s : IsRoom G u v Q)
    (e : around P = around Q) : P = Q := by
  obtain ⟨A, rfl⟩ := List.head?_eq_some_iff.mp r.1.2
  obtain ⟨B, rfl⟩ := List.head?_eq_some_iff.mp s.1.2
  refine congrArg (u :: ·) (path_unique r.1.1.simple.of_cons s.1.1.simple.of_cons
    (r.2.trans s.2.symm) (delete_first r.1.1.simple s.1.1.simple ?_))
  intro a b ha hb
  have eq : around (u :: A) a b ↔ around (u :: B) a b := by rw [e]
  simpa [around, pair, ha, hb] using eq

private theorem through (r : IsRoom G u v P) : around P u v := by
  obtain ⟨A, rfl⟩ := List.head?_eq_some_iff.mp r.1.2
  exact .inl ((first_edge r.1.1.simple).mpr r.2)

private theorem backwards (h : Closed G P) :
    Closed G P.reverse ∧ around P = around P.reverse := by
  obtain ⟨t, n, x, y, hx, hy, adj⟩ := h
  refine ⟨⟨revTour t, by simpa using n, y, x, by simpa using hy, by simpa using hx,
    adj.symm⟩, ?_⟩
  funext a b
  simp only [around, used_rev, List.head?_reverse, List.getLast?_reverse]
  apply propext
  apply or_congr_right
  constructor
  · rintro ⟨i, j, s, e, p⟩
    exact ⟨j, i, e, s, Or.symm p⟩
  · rintro ⟨i, j, s, e, p⟩
    exact ⟨j, i, e, s, Or.symm p⟩

/-- Rotate to start at u. The edge uv is now either first or last. In the
second case traverse the closed tour in reverse, still starting at u. -/
private theorem orient (d : G.Adj u v) (E : ThroughEdge G u v) :
    ∃ P, IsRoom G u v P ∧ Closed G P ∧ E.val.val = around P := by
  obtain ⟨L, hL, hE⟩ := E.val.property
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp (hL.1.all u)
  obtain ⟨h, eq⟩ := rotate hL
  let T := B ++ A
  change Closed G (u :: T) at h
  have e : E.val.val = around (u :: T) := hE.trans eq
  have edge : around (u :: T) u v := e ▸ E.property
  rcases edge with usedUV | ⟨x, y, hx, hy, pairUV⟩
  · exact ⟨_, ⟨⟨h.1, rfl⟩, (first_edge h.1.simple).mp usedUV⟩, h, e⟩
  · obtain rfl : u = x := Option.some.inj hx
    obtain rfl : v = y := pairUV.elim (fun p => p.2) (fun p => (d.ne p.2.symm).elim)
    have len : 2 ≤ T.length := by simpa using h.2.1
    rw [List.getLast?_cons_of_ne_nil (long len)] at hy
    obtain ⟨hr, er⟩ := backwards h
    rw [List.reverse_cons] at hr er
    obtain ⟨hs, es⟩ := rotate hr
    exact ⟨_, ⟨⟨hs.1, rfl⟩, T.head?_reverse.trans hy⟩, hs, e.trans (er.trans es)⟩

theorem correspondence {V : Type} [Finite V] (G : SimpleGraph V) (c : Cubic G)
    (u v : V) (d : G.Adj u v) :
    (∀ P, IsRoom G u v P → ∀ w, P.getLast? = some w →
      (pivots G u P).ncard = if G.Adj w u then 1 else 2) ∧
    (∀ P, IsRoom G u v P → ∀ x y Q, Door G u P x Q → Door G u P y Q → x = y) ∧
    (∃ f : Endpoint G u v ≃ ThroughEdge G u v, ∀ P, (f P).val.val = around P.val) := by
  refine ⟨fun _ r _ e => pivot_count c d r e,
    fun _ r _ _ _ a b => pivot_unique r.1.1 a.1 b.1, ?_⟩
  let f : Endpoint G u v → ThroughEdge G u v := fun P =>
    ⟨⟨around P.val, P.val, (closed_iff c d P.property.1).mp P.property.2, rfl⟩,
      through P.property.1⟩
  have bij : Function.Bijective f := by
    constructor
    · intro P Q e
      exact Subtype.ext (room_unique P.property.1 Q.property.1
        (congrArg (fun E : ThroughEdge G u v => E.val.val) e))
    · intro E
      obtain ⟨P, r, h, e⟩ := orient d E
      exact ⟨⟨P, r, (closed_iff c d r).mpr h⟩, Subtype.ext (Subtype.ext e.symm)⟩
  exact ⟨Equiv.ofBijective f bij, fun _ => rfl⟩

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Closings
