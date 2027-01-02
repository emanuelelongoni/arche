import Arche.Lessons.Next.N2Sums.Coins

/-! Friends in a ring: the group `K` is cyclic with `n` elements. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Sums.Ring

open Finset SimpleGraph Coins

/-! There are `n = k + 3` friends. The friend `i : Fin n` has the seat number `i + 1`, and the
neighbours of `i` in `cycleGraph n` are `i - 1` and `i + 1`, counted modulo `n`. -/

variable (k : ℕ)

/-- The seat number modulo `n`. -/
def seat {n : ℕ} (i : Fin n) : ZMod n := ((i : ℕ) : ZMod n) + 1

lemma seat_add (i j : Fin (k + 3)) : seat (i + j) = seat i + ((j : ℕ) : ZMod (k + 3)) := by
  rw [seat, seat, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  ring

lemma seat_succ (i : Fin (k + 3)) : seat (i + 1) = seat i + 1 := by
  rw [seat_add, Fin.val_one, Nat.cast_one]

lemma seat_pred (i : Fin (k + 3)) : seat (i - 1) = seat i - 1 := by
  rw [eq_sub_iff_add_eq, ← seat_succ, sub_add_cancel]

/-! ### Step 1: the lever -/

/-- `f v = ∑ i v_i` modulo `n`, where `i` runs through the seat numbers. -/
def lever : (Fin (k + 3) → ℤ) →+ ZMod (k + 3) where
  toFun v := ∑ i, seat i * (v i : ZMod (k + 3))
  map_zero' := by simp
  map_add' v w := by simp [mul_add, sum_add_distrib]

lemma lever_apply (v : Fin (k + 3) → ℤ) : lever k v = ∑ i, seat i * (v i : ZMod (k + 3)) := rfl

lemma lever_single (i : Fin (k + 3)) (c : ℤ) :
    lever k (Pi.single i c) = seat i * (c : ZMod (k + 3)) := by
  rw [lever_apply, sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma neighbours_ne (x : Fin (k + 3)) : x - 1 ≠ x + 1 := by
  have h := cycleGraph_degree_three_le (v := x)
  rw [cycleGraph_degree_two_le] at h
  intro e
  rw [e] at h
  simp at h

/-- If a friend takes, two coins come to the seat and one leaves each neighbour. -/
lemma take_ring (x : Fin (k + 3)) : take (cycleGraph (k + 3)) x =
    2 • Pi.single x (1 : ℤ) - Pi.single (x - 1) 1 - Pi.single (x + 1) 1 := by
  funext y
  have ne := neighbours_ne k x
  have adj : (cycleGraph (k + 3)).Adj x y ↔ y = x - 1 ∨ y = x + 1 := by
    rw [← mem_neighborSet, cycleGraph_neighborSet]; rfl
  have loop (h : (cycleGraph (k + 3)).Adj x x) : False := h.ne rfl
  have h1 : x ≠ x - 1 := fun h => (cycleGraph (k + 3)).loopless.irrefl x (by
    rw [← mem_neighborSet, cycleGraph_neighborSet]; exact Or.inl h)
  have h2 : x ≠ x + 1 := fun h => (cycleGraph (k + 3)).loopless.irrefl x (by
    rw [← mem_neighborSet, cycleGraph_neighborSet]; exact Or.inr h)
  simp only [take, adj, cycleGraph_degree_three_le, Pi.sub_apply, Pi.smul_apply, Pi.single_apply]
  by_cases a : y = x
  · subst a; simp [h1, h2]
  · by_cases b : y = x - 1
    · subst b; simp [h1.symm, ne]
    · by_cases c : y = x + 1
      · subst c; simp [h2.symm, ne.symm]
      · simp [a, b, c]

/-- A move changes `f` by `±((i - 1) + (i + 1) - 2 i) = 0`. -/
lemma lever_take (x : Fin (k + 3)) : lever k (take (cycleGraph (k + 3)) x) = 0 := by
  rw [take_ring, map_sub, map_sub, map_nsmul, lever_single, lever_single, lever_single,
    seat_succ, seat_pred]
  push_cast
  rw [nsmul_eq_mul]
  push_cast
  ring

lemma lever_moves : moves (cycleGraph (k + 3)) ≤ (lever k).ker := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨x, rfl⟩
  exact lever_take k x

/-- The homomorphism `K → ℤ/n` that `f` gives. -/
def onK : K (cycleGraph (k + 3)) →+ ZMod (k + 3) :=
  QuotientAddGroup.lift _ ((lever k).comp (ZeroSum (k + 2)).subtype) fun _ hv => lever_moves k hv

lemma onK_mk (v : ZeroSum (k + 2)) :
    onK k (v : K (cycleGraph (k + 3))) = lever k (v : Fin (k + 3) → ℤ) := rfl

/-! ### Step 2: the homomorphism is an isomorphism -/

/-- The vector with `-1` at the seat `1` and `1` at the seat `2` goes to `1`. -/
lemma onK_surjective : Function.Surjective (onK k) := by
  have mem : (Pi.single 1 1 - Pi.single 0 1 : Fin (k + 3) → ℤ) ∈ ZeroSum (k + 2) := by
    rw [AddMonoidHom.mem_ker, map_sub, total_apply, total_apply]; simp
  have one : onK k ((⟨_, mem⟩ : ZeroSum (k + 2)) : K (cycleGraph (k + 3))) = 1 := by
    rw [onK_mk, map_sub, lever_single, lever_single]
    simp [seat]
  intro z
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨c • ((⟨_, mem⟩ : ZeroSum (k + 2)) : K (cycleGraph (k + 3))), by
    rw [map_zsmul, one, zsmul_one]⟩

/-- The ring has `n` edges. -/
lemma card_edges : (cycleGraph (k + 3)).edgeSet.ncard = k + 3 := by
  have h := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- The ring without one edge is a spanning tree. -/
lemma without_edge {e : Sym2 (Fin (k + 3))} (he : e ∈ (cycleGraph (k + 3)).edgeSet) :
    ((cycleGraph (k + 3)).deleteEdges {e}).IsTree := by
  have cyc : (cycleGraph (k + 3)).IsCycles := by
    intro v _
    rw [cycleGraph_neighborSet, Set.ncard_pair (neighbours_ne k v)]
  rw [isTree_iff_connected_and_card]
  constructor
  · refine preconnected_cycleGraph.connected_deleteEdges_of_not_isBridge ?_
    induction e with
    | _ v w =>
      rw [isBridge_iff, not_not]
      exact cyc.reachable_deleteEdges he
  · rw [edgeSet_deleteEdges, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem he, card_edges,
      Nat.card_fin]
    omega

/-- The spanning trees are the ring without one edge, so there are `n` of them. -/
lemma card_trees : Nat.card (SpanningTree (cycleGraph (k + 3))) = k + 3 := by
  let f : (cycleGraph (k + 3)).edgeSet → SpanningTree (cycleGraph (k + 3)) := fun e =>
    ⟨(cycleGraph (k + 3)).deleteEdges {e.1}, without_edge k e.2, deleteEdges_le _⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨e, he⟩ ⟨e', he'⟩ h
      have h' := congrArg edgeSet (congrArg Subtype.val h)
      simp only [f, edgeSet_deleteEdges] at h'
      by_contra ne
      have : e ∈ (cycleGraph (k + 3)).edgeSet \ {e'} := ⟨he, fun e1 => ne (Subtype.ext e1)⟩
      rw [← h'] at this
      exact this.2 rfl
    · rintro ⟨T, hT, le⟩
      -- one edge of the ring is missing in `T`
      have c := (isTree_iff_connected_and_card.mp hT).2
      rw [Nat.card_coe_set_eq, Nat.card_fin] at c
      have sub : T.edgeSet ⊆ (cycleGraph (k + 3)).edgeSet := edgeSet_mono le
      have miss : ((cycleGraph (k + 3)).edgeSet \ T.edgeSet).ncard = 1 := by
        rw [Set.ncard_sdiff sub, card_edges]; omega
      obtain ⟨e, he⟩ := Set.ncard_eq_one.mp miss
      have mem : e ∈ (cycleGraph (k + 3)).edgeSet \ T.edgeSet := he ▸ rfl
      refine ⟨⟨e, mem.1⟩, Subtype.ext (edgeSet_injective ?_)⟩
      change ((cycleGraph (k + 3)).deleteEdges {e}).edgeSet = T.edgeSet
      rw [edgeSet_deleteEdges, ← he, Set.sdiff_sdiff_cancel_left sub]
  rw [← Nat.card_eq_of_bijective f bij, Nat.card_coe_set_eq, card_edges]

lemma card_ring : Nat.card (K (cycleGraph (k + 3))) = k + 3 := by
  rw [card_K _ connected_cycleGraph_add_one, card_trees]

lemma onK_bijective : Function.Bijective (onK k) := by
  have : Finite (K (cycleGraph (k + 3))) :=
    Nat.finite_of_card_ne_zero (by rw [card_ring]; omega)
  exact (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨onK_surjective k, by rw [card_ring, Nat.card_zmod]⟩

/-! ### Step 3: `c` coins from the seat `i` to the seat `i + s` -/

lemma carry (i s : Fin (k + 3)) (c : ℤ) :
    Leads (cycleGraph (k + 3)) (Pi.single i c) (Pi.single (i + s) c) ↔
      ((k + 3 : ℕ) : ℤ) ∣ c * (s : ℕ) := by
  have mem : (Pi.single (i + s) c - Pi.single i c : Fin (k + 3) → ℤ) ∈ ZeroSum (k + 2) := by
    rw [AddMonoidHom.mem_ker, map_sub, total_apply, total_apply]; simp
  have value : onK k ((⟨_, mem⟩ : ZeroSum (k + 2)) : K (cycleGraph (k + 3))) =
      ((c * (s : ℕ) : ℤ) : ZMod (k + 3)) := by
    rw [onK_mk, map_sub, lever_single, lever_single, seat_add]
    push_cast; ring
  rw [leads_iff_K, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← value,
    map_eq_zero_iff _ (onK_bijective k).injective]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem, h⟩⟩

/-- `x.grp.sums.ring.solution`, for `n = k + 3` friends. (a) `K` is cyclic with `n` elements.
(b) All `c` coins can go to the friend `s` seats further on exactly if `n` divides `c s`; with five
friends and three coins this is impossible for every `s`. -/
theorem ring :
    (∀ k : ℕ, IsAddCyclic (K (cycleGraph (k + 3))) ∧
      Nat.card (K (cycleGraph (k + 3))) = k + 3 ∧
      ∀ (i s : Fin (k + 3)) (c : ℤ), 1 ≤ (s : ℕ) →
        (Leads (cycleGraph (k + 3)) (Pi.single i c) (Pi.single (i + s) c) ↔
          ((k + 3 : ℕ) : ℤ) ∣ c * (s : ℕ))) ∧
    ∀ i s : Fin 5, 1 ≤ (s : ℕ) →
      ¬ Leads (cycleGraph 5) (Pi.single i 3) (Pi.single (i + s) 3) := by
  refine ⟨?_, fun i s hs h => ?_⟩
  · intro k
    exact ⟨isAddCyclic_of_injective (onK k) (onK_bijective k).injective, card_ring k,
      fun i s c _ => carry k i s c⟩
  · have := (carry 2 i s 3).mp h
    have := s.2
    omega

end Arche.Lessons.Next.N2Sums.Ring
