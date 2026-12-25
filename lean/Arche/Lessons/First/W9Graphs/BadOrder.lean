import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# The order in which one colours

The greedy method colours the vertices one after another, each with the least free colour. In a bad
order it uses many colours for a graph that needs two, and in a good order it uses `χ(G)` colours.
-/

namespace Arche.Lessons.First.W9Graphs.BadOrder

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-! ### The method -/

/-- The colours are `1, 2, 3, …`, and the value `0` means that a vertex has no colour so far. This is
the least colour that no neighbour of `x` has. -/
noncomputable def leastFree (c : V → ℕ) (x : V) : ℕ := sInf {m | 1 ≤ m ∧ ∀ y, G.Adj x y → c y ≠ m}

open scoped Classical in
/-- It is the turn of `x`. -/
noncomputable def step (c : V → ℕ) (x : V) : V → ℕ := Function.update c x (leastFree G c x)

/-- Colour the vertices of the list one after another, beginning with no colours. -/
noncomputable def greedy (l : List V) : V → ℕ := l.foldl (step G) fun _ => 0

/-- An order of the vertices is a list in which each vertex occurs exactly once. -/
def IsOrder (l : List V) : Prop := l.Nodup ∧ ∀ x, x ∈ l

/-- The number of colours that are used. -/
noncomputable def used [Fintype V] (l : List V) : ℕ := #(univ.image (greedy G l))

theorem greedy_concat (l : List V) (x : V) : greedy G (l ++ [x]) = step G (greedy G l) x := by
  simp [greedy]

theorem step_self (c : V → ℕ) (x : V) : step G c x x = leastFree G c x := by simp [step]

theorem step_of_ne (c : V → ℕ) {x y : V} (h : y ≠ x) : step G c x y = c y := by simp [step, h]

/-- In a finite graph some colour is free. -/
theorem leastFree_spec [Finite V] (c : V → ℕ) (x : V) :
    1 ≤ leastFree G c x ∧ ∀ y, G.Adj x y → c y ≠ leastFree G c x := by
  refine Nat.sInf_mem (s := {m | 1 ≤ m ∧ ∀ y, G.Adj x y → c y ≠ m}) ?_
  obtain ⟨M, hM⟩ := (Set.finite_range c).bddAbove
  exact ⟨M + 1, by omega, fun y _ => (Nat.lt_succ_of_le (hM ⟨y, rfl⟩)).ne⟩

variable {G} in
theorem leastFree_le {c : V → ℕ} {x : V} {m : ℕ} (h1 : 1 ≤ m) (h : ∀ y, G.Adj x y → c y ≠ m) :
    leastFree G c x ≤ m := Nat.sInf_le ⟨h1, h⟩

/-- A vertex whose turn has not come has no colour. -/
theorem greedy_of_notMem (l : List V) {x : V} (h : x ∉ l) : greedy G l x = 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at h
    rw [greedy_concat, step_of_ne G _ h.2, ih h.1]

/-- The method gives a colouring: all vertices of the list get a colour, and neighbours get
different ones. -/
theorem greedy_proper [Finite V] (l : List V) (hl : l.Nodup) :
    (∀ x ∈ l, 1 ≤ greedy G l x) ∧
      ∀ x ∈ l, ∀ y ∈ l, G.Adj x y → greedy G l x ≠ greedy G l y := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l z ih =>
    have hz : z ∉ l := fun h => (List.nodup_append.mp hl).2.2 z h z (by simp) rfl
    obtain ⟨pos, ne⟩ := ih (List.nodup_append.mp hl).1
    have old {x} (hx : x ∈ l) : greedy G (l ++ [z]) x = greedy G l x := by
      rw [greedy_concat, step_of_ne G _ fun e => hz (by rwa [e] at hx)]
    have new : greedy G (l ++ [z]) z = leastFree G (greedy G l) z := by
      rw [greedy_concat, step_self]
    have spec := leastFree_spec G (greedy G l) z
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [old hx]; exact pos x hx
      · rw [List.mem_singleton.mp hx, new]; exact spec.1
    · intro x hx y hy a
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · rw [old hx, old hy]; exact ne x hx y hy a
      · rw [List.mem_singleton.mp hy] at a ⊢
        rw [old hx, new]; exact spec.2 x a.symm
      · rw [List.mem_singleton.mp hx] at a ⊢
        rw [old hy, new]; exact (spec.2 y a).symm
      · rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy] at a
        exact (G.irrefl a).elim

/-- So in every order at least `χ(G)` colours are used. -/
theorem chromaticNumber_le_used [Fintype V] {l : List V} (hl : IsOrder l) :
    G.chromaticNumber ≤ used G l := by
  have proper := (greedy_proper G l hl.1).2
  let c : G.Coloring (univ.image (greedy G l)) :=
    Coloring.mk (fun x => ⟨greedy G l x, mem_image_of_mem _ (mem_univ x)⟩) fun {x y} a e =>
      proper x (hl.2 x) y (hl.2 y) a (congrArg Subtype.val e)
  have := c.colorable
  rw [Fintype.card_coe] at this
  exact chromaticNumber_le_iff_colorable.mpr this

/-! ### Step 1: the wasteful order -/

/-- The graph of part (a). The vertex `a_i` is `(i, false)` and `b_i` is `(i, true)`, where `i` is
counted from `0`. -/
def crown (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj x y := x.2 ≠ y.2 ∧ x.1 ≠ y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The order `a_1, b_1, a_2, b_2, …, a_k, b_k`. -/
def badOrder (k : ℕ) : List (Fin k × Bool) :=
  (List.finRange k).flatMap fun i => [(i, false), (i, true)]

theorem badOrder_isOrder (k : ℕ) : IsOrder (badOrder k) := by
  constructor
  · rw [badOrder, List.nodup_flatMap]
    refine ⟨fun i _ => by simp, (List.nodup_finRange k).imp fun {i j} h => ?_⟩
    simp [Function.onFun, h, List.disjoint_left]
  · rintro ⟨i, _ | _⟩ <;> simp [badOrder]

/-- The colours after the turns of `a_1, b_1, …, a_i, b_i`: these vertices have the colour of their
number, and the others have none. -/
theorem greedy_take (k i : ℕ) (hi : i ≤ k) :
    greedy (crown k) (((List.finRange k).take i).flatMap fun i => [(i, false), (i, true)]) =
      fun x => if x.1.val < i then x.1.val + 1 else 0 := by
  induction i with
  | zero => simp [greedy]
  | succ i ih =>
    have lt : i < k := hi
    set c : Fin k × Bool → ℕ := fun x => if x.1.val < i then x.1.val + 1 else 0 with hc
    -- if the neighbours with a colour are the vertices of the other letter with a smaller number,
    -- then the least free colour is the next one
    have least (d : Fin k × Bool → ℕ) (s : Bool)
        (hd : ∀ j : Fin k, j.val ≠ i → d (j, !s) = c (j, !s)) :
        leastFree (crown k) d (⟨i, lt⟩, s) = i + 1 := by
      apply le_antisymm
      · refine leastFree_le (by omega) ?_
        rintro ⟨j, t⟩ ⟨h1, h2⟩
        obtain rfl : t = !s := by cases s <;> cases t <;> simp_all
        rw [hd j fun e => h2 (Fin.ext e.symm)]
        simp only [hc]
        split_ifs <;> omega
      · by_contra small
        obtain ⟨pos, free⟩ := leastFree_spec (crown k) d (⟨i, lt⟩, s)
        set m := leastFree (crown k) d (⟨i, lt⟩, s)
        have hm : m - 1 < i := by omega
        refine free (⟨m - 1, by omega⟩, !s) ⟨by simp, fun e => ?_⟩ ?_
        · have := congrArg Fin.val e
          simp only at this
          omega
        · rw [hd _ hm.ne]
          simp only [hc, ite_eq_left hm]
          omega
    have split : ((List.finRange k).take (i + 1)).flatMap
          (fun i => [((i, false) : Fin k × Bool), (i, true)]) =
        (((List.finRange k).take i).flatMap fun i => [(i, false), (i, true)]) ++
          [(⟨i, lt⟩, false)] ++ [(⟨i, lt⟩, true)] := by
      rw [List.take_succ_eq_append_getElem (by simpa using lt), List.flatMap_append]
      simp
    rw [split, greedy_concat, greedy_concat, ih (by omega)]
    -- the turn of `a_i`
    have ha := least c false fun _ _ => rfl
    -- the turn of `b_i`: the vertex `a_i` is not a neighbour
    have hb := least (step (crown k) c (⟨i, lt⟩, false)) true fun j hj =>
      step_of_ne _ _ fun e => hj (by simpa using congrArg (fun x => x.1.val) e)
    ext ⟨j, s⟩
    by_cases hj : j.val = i
    · obtain rfl : j = ⟨i, lt⟩ := Fin.ext hj
      cases s
      · rw [step_of_ne _ _ (by simp), step_self, ha]; simp
      · rw [step_self, hb]; simp
    · have ne (t : Bool) : (j, s) ≠ ((⟨i, lt⟩, t) : Fin k × Bool) := fun e =>
        hj (by simpa using congrArg (fun x => x.1.val) e)
      rw [step_of_ne _ _ (ne _), step_of_ne _ _ (ne _)]
      simp only [hc]
      split_ifs <;> omega

/-- Step 1. In the given order `a_i` and `b_i` both get the colour `i`. -/
theorem greedy_bad (k : ℕ) (i : Fin k) (s : Bool) :
    greedy (crown k) (badOrder k) (i, s) = i.val + 1 := by
  have := congrFun (greedy_take k k le_rfl) (i, s)
  rw [List.take_of_length_le (by simp)] at this
  simpa [badOrder] using this

/-- So `k` colours are used. -/
theorem used_bad (k : ℕ) : used (crown k) (badOrder k) = k := by
  have : univ.image (greedy (crown k) (badOrder k)) =
      univ.image fun i : Fin k => i.val + 1 := by
    ext m
    simp [greedy_bad]
  rw [used, this, card_image_of_injective _ fun i j h => Fin.ext (Nat.succ_injective h)]
  simp

/-- Two colours are enough, one for all `a_i` and one for all `b_i`. One colour is not enough, since
`a_1` and `b_2` are neighbours. -/
theorem crown_chromaticNumber (k : ℕ) (hk : 2 ≤ k) : (crown k).chromaticNumber = 2 := by
  refine chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨?_, ?_⟩
  · have c : (crown k).Coloring Bool := Coloring.mk Prod.snd fun h => h.1
    simpa using c.colorable
  · rintro ⟨c⟩
    have a : (crown k).Adj (⟨0, by omega⟩, false) (⟨1, by omega⟩, true) := by simp [crown]
    exact c.valid a (Subsingleton.elim _ _)

/-! ### Step 2: a good order -/

variable {G} in
/-- Step 2. If the vertices are sorted by a colouring `c` with the colours `0, 1, …`, then every
vertex gets at most the number `c x + 1` of its colour there. -/
theorem greedy_le {c : V → ℕ} (hc : ∀ x y, G.Adj x y → c x ≠ c y) (l : List V)
    (sorted : l.Pairwise fun x y => c x ≤ c y) : ∀ x, greedy G l x ≤ c x + 1 := by
  induction l using List.reverseRecOn with
  | nil => intro x; simp [greedy]
  | append_singleton l x ih =>
    obtain ⟨sl, -, before⟩ := List.pairwise_append.mp sorted
    intro y
    rw [greedy_concat]
    by_cases hy : y = x
    · subst hy
      rw [step_self]
      -- the colour of `y` in the chosen colouring is free
      refine leastFree_le (by omega) fun z a => ?_
      by_cases hz : z ∈ l
      · have h1 : c z ≤ c y := before z hz y (by simp)
        have h2 : c z ≠ c y := (hc y z a).symm
        have h3 := ih sl z
        omega
      · rw [greedy_of_notMem G l hz]; omega
    · rw [step_of_ne G _ hy]
      exact ih sl y

open scoped Classical in
/-- Go through the vertices of the first colour, then through those of the second, and so on. -/
noncomputable def goodOrder [Fintype V] {q : ℕ} (c : V → Fin q) : List V :=
  (List.finRange q).flatMap fun j => ({x | c x = j} : Finset V).toList

theorem goodOrder_isOrder [Fintype V] {q : ℕ} (c : V → Fin q) : IsOrder (goodOrder c) := by
  constructor
  · rw [goodOrder, List.nodup_flatMap]
    refine ⟨fun j _ => nodup_toList _, (List.nodup_finRange q).imp fun {i j} h => ?_⟩
    intro x hi hj
    simp only [mem_toList, mem_filter, mem_univ, true_and] at hi hj
    exact h (hi.symm.trans hj)
  · intro x
    simp [goodOrder]

theorem goodOrder_sorted [Fintype V] {q : ℕ} (c : V → Fin q) :
    (goodOrder c).Pairwise fun x y => (c x).val ≤ (c y).val := by
  rw [goodOrder, List.pairwise_flatMap]
  constructor
  · intro j _
    refine List.pairwise_of_forall_mem_list fun x hx y hy => ?_
    simp only [mem_toList, mem_filter, mem_univ, true_and] at hx hy
    rw [hx, hy]
  · refine (List.pairwise_lt_finRange q).imp fun {i j} h x hx y hy => ?_
    simp only [mem_toList, mem_filter, mem_univ, true_and] at hx hy
    rw [hx, hy]
    exact h.le

/-- In a good order `χ(G)` colours are used, namely the first ones. -/
theorem exists_good_order [Fintype V] :
    ∃ l, IsOrder l ∧ (∀ x, 1 ≤ greedy G l x ∧ (greedy G l x : ℕ∞) ≤ G.chromaticNumber) ∧
      (used G l : ℕ∞) = G.chromaticNumber := by
  have finite : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_chromaticNumber_of_fintype⟩
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have hl := goodOrder_isOrder c
  have pos x := (greedy_proper G (goodOrder c) hl.1).1 x (hl.2 x)
  have le (x : V) : greedy G (goodOrder c) x ≤ G.chromaticNumber.toNat :=
    (greedy_le (c := fun x => (c x).val) (fun x y a e => c.valid a (Fin.ext e)) _
      (goodOrder_sorted c) x).trans (c x).isLt
  refine ⟨goodOrder c, hl, fun x => ⟨pos x, ?_⟩, le_antisymm ?_ (chromaticNumber_le_used G hl)⟩
  · exact (Nat.cast_le.mpr (le x)).trans (ENat.natCast_toNat finite).le
  · refine (Nat.cast_le.mpr ?_).trans (ENat.natCast_toNat finite).le
    calc used G (goodOrder c) ≤ #(Icc 1 G.chromaticNumber.toNat) :=
          card_le_card fun m hm => by
            obtain ⟨x, -, rfl⟩ := mem_image.mp hm
            exact mem_Icc.mpr ⟨pos x, le x⟩
      _ = _ := by simp

/-- x.comb.walks.bad-order.solution. (a) For `k ≥ 2` the graph needs two colours, and in the given
order `a_i` and `b_i` get the colour `i`, so `k` colours are used. (b) For every finite graph there
is an order in which the method uses exactly `χ(G)` colours. -/
theorem bad_order :
    (∀ k : ℕ, 2 ≤ k → (crown k).chromaticNumber = 2 ∧ IsOrder (badOrder k) ∧
      (∀ i s, greedy (crown k) (badOrder k) (i, s) = i.val + 1) ∧
      used (crown k) (badOrder k) = k) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ l, IsOrder l ∧ (used G l : ℕ∞) = G.chromaticNumber) := by
  refine ⟨fun k hk => ⟨crown_chromaticNumber k hk, badOrder_isOrder k, greedy_bad k, used_bad k⟩,
    fun V _ G => ?_⟩
  obtain ⟨l, h1, -, h2⟩ := exists_good_order G
  exact ⟨l, h1, h2⟩

end Arche.Lessons.First.W9Graphs.BadOrder
