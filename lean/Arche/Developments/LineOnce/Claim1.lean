import Arche.Lessons.First.W9Graphs.OpenEuler

set_option autoImplicit false

open SimpleGraph

namespace Arche.Developments.LineOnce.Claim1

open Arche.Lessons.First.W9Graphs

/-!
Certificate for the claim `m1` of `dev.comb.graphs.eulerian.every-line-once`, stated in the opening
and in the section "To come and to go".

A walk is a `SimpleGraph.Walk`, given by its vertices in order, and `w.IsEulerian` says that it uses
every edge exactly once.
-/

/-- The corners of the house: the lower ones `l`, `r`, the upper ones `L`, `R`, and the tip `T`. -/
inductive Corner
  | l | r | L | R | T
  deriving DecidableEq, Fintype

open Corner

/-- The eight edges of the house: the square, its two diagonals and the roof. -/
def edges : List (Sym2 Corner) :=
  [s(l, r), s(l, L), s(r, R), s(L, R), s(l, R), s(r, L), s(L, T), s(R, T)]

/-- The house of Santa Claus. -/
def house : SimpleGraph Corner where
  Adj x y := s(x, y) ∈ edges
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel house.Adj := fun x y => inferInstanceAs (Decidable (s(x, y) ∈ edges))

/-! ### A list of all walks -/

section Search
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (all : List V)

/-- The lists of vertices of the walks with `n` edges that begin at `x`, use no edge twice and use no
edge of the list `old`. -/
def search : ℕ → List (Sym2 V) → V → List (List V)
  | 0, _, x => [[x]]
  | n + 1, old, x => all.flatMap fun y =>
      if G.Adj x y ∧ s(x, y) ∉ old then (search n (s(x, y) :: old) y).map (x :: ·) else []

variable {G all}

/-- The search finds exactly these walks. -/
lemma mem_search (full : ∀ x, x ∈ all) (n : ℕ) : ∀ (old : List (Sym2 V)) (x : V) (m : List V),
    m ∈ search G all n old x ↔ ∃ (y : V) (w : G.Walk x y),
      w.support = m ∧ w.length = n ∧ w.edges.Nodup ∧ ∀ e ∈ w.edges, e ∉ old := by
  induction n with
  | zero =>
    intro old x m
    simp only [search, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨x, .nil, by simp⟩
    · rintro ⟨y, w, rfl, h, -⟩
      cases w with
      | nil => rfl
      | cons => simp at h
  | succ n ih =>
    intro old x m
    simp only [search, List.mem_flatMap]
    constructor
    · rintro ⟨y, -, h⟩
      split_ifs at h with c
      · obtain ⟨m', h', rfl⟩ := List.mem_map.mp h
        obtain ⟨z, w, rfl, h1, h2, h3⟩ := (ih _ _ _).mp h'
        refine ⟨z, .cons c.1 w, rfl, by simp [h1], ?_, ?_⟩
        · rw [Walk.edges_cons, List.nodup_cons]
          exact ⟨fun h => h3 _ h List.mem_cons_self, h2⟩
        · intro e he
          rcases List.mem_cons.mp (Walk.edges_cons c.1 w ▸ he) with rfl | he
          · exact c.2
          · exact fun h => h3 e he (List.mem_cons_of_mem _ h)
      · simp at h
    · rintro ⟨z, w, rfl, h1, h2, h3⟩
      cases w with
      | nil => simp at h1
      | @cons _ y _ a w =>
        rw [Walk.edges_cons] at h2 h3
        rw [List.nodup_cons] at h2
        refine ⟨y, full y, ?_⟩
        rw [ite_eq_left ⟨a, h3 _ List.mem_cons_self⟩]
        refine List.mem_map.mpr ⟨w.support, (ih _ _ _).mpr ⟨z, w, rfl, by simpa using h1, h2.2, ?_⟩,
          rfl⟩
        intro e he h
        rcases List.mem_cons.mp h with rfl | h
        · exact h2.1 he
        · exact h3 e (List.mem_cons_of_mem _ he) h

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A walk is given by its beginning and its vertices. -/
lemma ext_support {x : V} (p q : (y : V) × G.Walk x y) (h : p.2.support = q.2.support) : p = q := by
  obtain ⟨y, p⟩ := p
  obtain ⟨z, q⟩ := q
  obtain rfl : y = z := by
    have h1 := p.getLast_support
    have h2 := q.getLast_support
    simp only at h
    simp only [h] at h1
    exact h1.symm.trans h2
  exact congrArg _ (Walk.ext_support h)

end Search

/-- The five corners in a list. -/
def corners : List Corner := [l, r, L, R, T]

/-- In the house a walk uses every edge exactly once if it uses no edge twice and has `8` edges. -/
lemma eulerian_iff {x y : Corner} (w : house.Walk x y) :
    w.IsEulerian ↔ w.length = 8 ∧ w.edges.Nodup := by
  have total : house.edgeFinset.card = 8 := by decide
  constructor
  · intro h
    have nd := h.isTrail.edges_nodup
    refine ⟨?_, nd⟩
    rw [← total, ← w.length_edges, ← List.toFinset_card_of_nodup nd]
    congr 1
    ext e
    rw [List.mem_toFinset, h.mem_edges_iff, mem_edgeFinset]
  · rintro ⟨h, nd⟩
    refine (Walk.isTrail_def _ |>.mpr nd).isEulerian_of_forall_mem fun e he => ?_
    have sub : w.edges.toFinset ⊆ house.edgeFinset := fun f hf =>
      mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp hf))
    have eq := Finset.eq_of_subset_of_card_le sub
      (by rw [List.toFinset_card_of_nodup nd, w.length_edges, h, total])
    exact List.mem_toFinset.mp (eq ▸ mem_edgeFinset.mpr he)

/-- The number of walks is the number of lists that the search finds. -/
lemma count (x : Corner) (nd : (search house corners 8 [] x).Nodup) :
    Nat.card {p : (y : Corner) × house.Walk x y // p.2.IsEulerian} =
      (search house corners 8 [] x).length := by
  have mem (m) := mem_search (G := house) (all := corners) (by decide) 8 [] x m
  rw [← List.toFinset_card_of_nodup nd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun p => ⟨p.1.2.support, ?_⟩) ⟨?_, ?_⟩
  · have := (eulerian_iff _).mp p.2
    exact List.mem_toFinset.mpr ((mem _).mpr ⟨_, p.1.2, rfl, this.1, this.2, by simp⟩)
  · exact fun p q h => Subtype.ext (ext_support _ _ (congrArg Subtype.val h))
  · rintro ⟨m, hm⟩
    obtain ⟨y, w, rfl, h1, h2, -⟩ := (mem _).mp (List.mem_toFinset.mp hm)
    exact ⟨⟨⟨y, w⟩, (eulerian_iff w).mpr ⟨h1, h2⟩⟩, rfl⟩

/-- The argument with the odd degrees: only `l` and `r` have an odd degree, so they are the two ends. -/
lemma two_ends {x y : Corner} (w : house.Walk x y) (h : w.IsEulerian) :
    (x = l ∧ y = r) ∨ (x = r ∧ y = l) := by
  have odd := OpenEuler.odd_iff (OpenEuler.covers_single.mpr h)
  have ends : OpenEuler.ends [(⟨x, y, w⟩ : OpenEuler.Stroke house)] = [x, y] := rfl
  rw [ends] at odd
  clear ends h w
  revert x y
  decide

/-- The claim `m1`. -/
theorem certificate :
    -- the house has five corners and eight edges, and these are the edges
    Fintype.card Corner = 5 ∧
    house.edgeSet = {s(l, r), s(l, L), s(r, R), s(L, R), s(l, R), s(r, L), s(L, T), s(R, T)} ∧
    house.edgeSet.ncard = 8 ∧
    -- the numbers of walks that use every edge exactly once, by their beginning
    Nat.card {p : (y : Corner) × house.Walk l y // p.2.IsEulerian} = 44 ∧
    Nat.card {p : (y : Corner) × house.Walk r y // p.2.IsEulerian} = 44 ∧
    (∀ x, x = L ∨ x = R ∨ x = T → ¬∃ (y : Corner) (w : house.Walk x y), w.IsEulerian) ∧
    -- where they end
    (∀ (y : Corner) (w : house.Walk l y), w.IsEulerian → y = r) ∧
    (∀ (y : Corner) (w : house.Walk r y), w.IsEulerian → y = l) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp [house, edges]
  · rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  · rw [count l (by decide +kernel)]; decide +kernel
  · rw [count r (by decide +kernel)]; decide +kernel
  · rintro x hx ⟨y, w, h⟩
    rcases two_ends w h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hx
  · intro y w h
    rcases two_ends w h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · cases h
  · intro y w h
    rcases two_ends w h with ⟨h, -⟩ | ⟨-, h⟩
    · cases h
    · exact h

end Arche.Developments.LineOnce.Claim1
