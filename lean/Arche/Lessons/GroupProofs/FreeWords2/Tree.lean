import Arche.Lessons.GroupProofs.FreeWords2.WalkInTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The reduced words form a tree, because a non-empty reduced word has exactly one shorter
neighbour. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.Tree

open FreeGroup FreeWords1.Shared FreeWords1.ReducedProduct FreeWords1.FreeEquivalence Shared
  WalkInTree

variable {X : Type*}

/-- The length of a reduced word. -/
abbrev len (r : ReducedWord X) : ℕ := r.1.length

/-- Edges change the length by one. -/
theorem len_adj {r s : ReducedWord X} (h : (graph X).Adj r s) :
    len s = len r + 1 ∨ len r = len s + 1 := by
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · exact .inl (by simp [len, h])
  · exact .inr (by simp [len, h])

/-- A shorter neighbour of `r` is `r` without its last letter. -/
theorem shorter_eq {r s : ReducedWord X} (h : (graph X).Adj r s) (l : len s < len r) :
    s.1 = r.1.dropLast := by
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · simp [len, h] at l
  · simp [h]

/-- The word `r` without its last letter. -/
def parent (r : ReducedWord X) : ReducedWord X :=
  ⟨r.1.dropLast, r.2.infix (List.dropLast_prefix _).isInfix⟩

theorem adj_parent {r : ReducedWord X} (h : r.1 ≠ []) :
    (graph X).Adj r (parent r) ∧ len (parent r) < len r := by
  have e := List.dropLast_append_getLast h
  refine ⟨.inr ⟨_, e.symm⟩, ?_⟩
  have := List.length_pos_iff.mpr h
  simp only [len, parent, List.length_dropLast]
  omega

/-- The walk through the prefixes of `r`. -/
theorem prefix_walk (r : ReducedWord X) : ∃ p : (graph X).Walk eps r, p.length = len r := by
  have := exists_walk r.1
  rwa [show walkEnd r.1 = r from Subtype.ext (walkEnd_reduced r.1 r.2)] at this

theorem connected : (graph X).Connected := by
  have h : ∀ r : ReducedWord X, (graph X).Reachable eps r := fun r => ⟨(prefix_walk r).choose⟩
  exact { preconnected := fun r s => (h r).symm.trans (h s), nonempty := ⟨eps⟩ }

theorem len_le_walk {r s : ReducedWord X} (p : (graph X).Walk r s) : len s ≤ len r + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := len_adj h
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem dist_eps (r : ReducedWord X) : (graph X).dist eps r = len r := by
  obtain ⟨p, hp⟩ := prefix_walk r
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := (connected (X := X)).exists_walk_length_eq_dist eps r
  have := len_le_walk q
  rw [hq] at this
  simpa [len, eps] using this

/-- There is no cycle: at a vertex of greatest length both neighbours on the cycle would be the
unique shorter neighbour. -/
theorem no_cycle (k : ℕ) (hk : 3 ≤ k) (v : ℕ → ReducedWord X) (closed : v k = v 0)
    (inj : ∀ i < k, ∀ j < k, v i = v j → i = j)
    (adj : ∀ i < k, (graph X).Adj (v i) (v (i + 1))) : False := by
  obtain ⟨m, hm, max⟩ := Finset.exists_max_image (Finset.range k) (fun i => len (v i))
    ⟨0, by simp; omega⟩
  rw [Finset.mem_range] at hm
  have max' : ∀ i ≤ k, len (v i) ≤ len (v m) := fun i hi => by
    rcases hi.eq_or_lt with rfl | hi
    · rw [closed]
      exact max 0 (by simp; omega)
    · exact max i (by simpa using hi)
  have short : ∀ i ≤ k, (graph X).Adj (v m) (v i) → (v i).1 = (v m).1.dropLast := fun i hi h => by
    have h₁ := len_adj h
    have h₂ := max' i hi
    exact shorter_eq h (by omega)
  have next := short (m + 1) hm (adj m hm)
  -- the place before `m`, and the place after it, as numbers below `k`
  have prev : ∃ a < k, (v a).1 = (v m).1.dropLast ∧ (a + 1 = m ∨ m = 0 ∧ a + 1 = k) := by
    rcases m with _ | a
    · refine ⟨k - 1, by omega, short _ (by omega) ?_, .inr ⟨rfl, by omega⟩⟩
      have := adj (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, closed] at this
      exact this.symm
    · exact ⟨a, by omega, short a (by omega) (adj a (by omega)).symm, .inl rfl⟩
  obtain ⟨a, ha, ea, ha'⟩ := prev
  have e : v (m + 1) = v a := Subtype.ext (next.trans ea.symm)
  rcases (show m + 1 ≤ k from hm).eq_or_lt with h | h
  · rw [h, closed] at e
    have := inj 0 (by omega) a ha e
    omega
  · have := inj (m + 1) h a ha e
    omega

theorem isTree : (graph X).IsTree := by
  refine ⟨connected, fun r p hp => ?_⟩
  have l := hp.three_le_length
  refine no_cycle p.length l p.getVert (by simp) (fun i hi j hj e => ?_)
    fun i hi => p.adj_getVert_succ hi
  exact hp.getVert_injOn' (by simp; omega) (by simp; omega) e

/-- The edge at `r` that reads `y` from `r` leads to `r · y`. -/
theorem reads_unique {r s : ReducedWord X} {y : X × Bool} (h : Reads r y s) : s = move r y := by
  rcases h with h | h
  · have red := s.2
    rw [h, isReduced_concat] at red
    exact Subtype.ext (h.trans (move_append red.2).symm)
  · exact (move_cancel h).symm

/-- `r · y` is the reduced form of `r y`. -/
theorem move_eq_rho (r : ReducedWord X) (y : X × Bool) : (move r y).1 = rho (r.1 ++ [y]) := by
  refine eq_rho ?_ (move r y).2
  rcases reads_move r y with h | h
  · rw [h]
  · rw [h]
    refine Red.Step.to_red (step_iff.mpr ⟨(move r y).1, bar y, [], ?_, by simp⟩)
    rw [bar_bar, List.append_assoc]
    rfl

/-- The reduced forms of the prefixes, one step after the other. -/
theorem rho_concat {u : List (X × Bool)} {r : ReducedWord X} (h : r.1 = rho u) (y : X × Bool) :
    rho (u ++ [y]) = (move r y).1 := by
  rw [move_eq_rho, h, rho_rho_append]

/-- The vertex `v_i`: the reduced form of the first `i` letters of `w`. -/
noncomputable def stop (w : List (X × Bool)) (i : ℕ) : ReducedWord X :=
  ⟨rho (w.take i), isReduced_rho _⟩

theorem stop_val (w : List (X × Bool)) (i : ℕ) : (stop w i).1 = rho (w.take i) := rfl

theorem stop_succ (w : List (X × Bool)) (i : ℕ) (h : i < w.length) :
    stop w (i + 1) = move (stop w i) w[i] :=
  Subtype.ext <| by
    rw [stop_val, List.take_add_one, List.getElem?_eq_getElem h]
    exact rho_concat (stop_val w i) _

/-- `grp.free.tree-of-reduced-words.proof-unique-shorter-neighbour`. The vertices of `graph X` are the
reduced words; `Reads r y s` says that an edge joins `r` and `s` and reads `y` from `r` to `s`; `rho`
is the reduced form.

1. The graph is a tree, and it has no cycle in the sense of the text; a non-empty reduced word has
exactly one shorter neighbour, the word without its last letter, and the empty word has none; the
distance from the empty word to `r` is the length of `r`.
2. If `r = r' y⁻¹`, then `r · y = r'`, otherwise `r · y = r y`; it is `ρ(r y)`, and it is the one
neighbour of `r` whose edge reads `y` from `r`.
3. The reduced forms `v_i` of the prefixes of `w` form a walk from the empty word to `ρ(w)`, with
`v_{i+1} = v_i · y_{i+1}`, along edges that read the letters of `w`; and `ℓ(v_i) = i` for all `i`
iff each step moves away from the empty word iff `w` is reduced. -/
theorem tree_of_reduced_words :
    ((graph X).IsTree ∧
      (¬ ∃ (k : ℕ) (v : ℕ → ReducedWord X), 3 ≤ k ∧ v k = v 0 ∧
        (∀ i < k, ∀ j < k, v i = v j → i = j) ∧ ∀ i < k, (graph X).Adj (v i) (v (i + 1))) ∧
      (∀ r : ReducedWord X, r.1 ≠ [] →
        (∃! s, (graph X).Adj r s ∧ s.1.length < r.1.length) ∧
        ∀ s, (graph X).Adj r s ∧ s.1.length < r.1.length → s.1 = r.1.dropLast) ∧
      (∀ s : ReducedWord X, ¬ s.1.length < (eps : ReducedWord X).1.length) ∧
      ∀ r : ReducedWord X, (graph X).dist eps r = r.1.length) ∧
    ((∀ r s : ReducedWord X, (graph X).Adj r s ↔ ∃ y, Reads r y s) ∧
      ∀ (r : ReducedWord X) (y : X × Bool),
        (∀ r' : ReducedWord X, r.1 = r'.1 ++ [bar y] → move r y = r') ∧
        ((¬ ∃ r' : ReducedWord X, r.1 = r'.1 ++ [bar y]) → (move r y).1 = r.1 ++ [y]) ∧
        (move r y).1 = rho (r.1 ++ [y]) ∧ ∀ s, Reads r y s ↔ s = move r y) ∧
    ∀ w : List (X × Bool), stop w 0 = eps ∧ (stop w w.length).1 = rho w ∧
      (∀ (i : ℕ) (h : i < w.length), stop w (i + 1) = move (stop w i) w[i] ∧
        Reads (stop w i) w[i] (stop w (i + 1))) ∧
      ((∀ i ≤ w.length, (stop w i).1.length = i) ↔ IsReduced w) ∧
      ((∀ i < w.length, (graph X).dist eps (stop w i) < (graph X).dist eps (stop w (i + 1))) ↔
        IsReduced w) := by
  have eq_iff : ∀ w : List (X × Bool), (rho w).length = w.length ↔ IsReduced w := fun w =>
    ⟨fun h => by
      rw [← (ReductionOrder.reduction_order.2.2.1.2 w _ (red_rho w)).2 h]
      exact isReduced_rho w, fun h => by rw [← eq_rho .refl h]⟩
  refine ⟨⟨isTree, ?_, fun r h => ?_, by simp [eps], dist_eps⟩,
    ⟨fun _ _ => adj_iff, fun r y => ⟨fun _ => move_cancel, fun h => move_append fun e => h ?_,
      move_eq_rho r y, fun s => ⟨reads_unique, ?_⟩⟩⟩, fun w => ?_⟩
  · rintro ⟨k, v, hk, closed, inj, adj⟩
    exact no_cycle k hk v closed inj adj
  · have key : ∀ s, (graph X).Adj r s ∧ s.1.length < r.1.length → s.1 = r.1.dropLast :=
      fun s hs => shorter_eq hs.1 hs.2
    exact ⟨⟨parent r, adj_parent h, fun s hs => Subtype.ext (key s hs)⟩, key⟩
  · obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp e
    have red := r.2
    rw [ht, isReduced_concat] at red
    exact ⟨⟨t, red.1⟩, ht⟩
  · rintro rfl
    exact reads_move r y
  · have last : (stop w w.length).1 = rho w := by rw [stop_val, List.take_length]
    have zero : stop w 0 = eps := Subtype.ext (by
      rw [stop_val, List.take_zero]
      exact (eq_rho .refl .nil).symm)
    have straight : (∀ i ≤ w.length, (stop w i).1.length = i) ↔ IsReduced w := by
      refine ⟨fun h => (eq_iff w).mp ?_, fun h i hi => ?_⟩
      · rw [← last]
        exact h _ le_rfl
      · have red : IsReduced (w.take i) := h.infix (List.take_prefix i w).isInfix
        exact ((eq_iff _).mpr red).trans (by simpa using hi)
    refine ⟨zero, last, fun i h => ⟨stop_succ w i h, ?_⟩, straight, ?_⟩
    · rw [stop_succ w i h]
      exact reads_move _ _
    rw [← straight]
    simp only [dist_eps]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · induction i with
      | zero => exact fun _ => by rw [zero]; rfl
      | succ i ih =>
        intro hi
        have h₁ := ih (by omega)
        have h₂ := h i hi
        have h₃ := len_adj (adj_iff.mpr ⟨w[i], reads_move (stop w i) w[i]⟩)
        rw [← stop_succ w i hi] at h₃
        simp only [len] at h₂ h₃
        omega
    · simp only [len]
      rw [h i hi.le, h (i + 1) hi]
      omega

end Arche.Lessons.GroupProofs.FreeWords2.Tree
