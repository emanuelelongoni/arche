import Arche.Lessons.Colourings.GallaiRoy

/-! Rows of victories, heights in an ordered set, and the longest way to a vertex.
Uses the certificate of `comb.chromatic.gallai-roy.proof`. -/

namespace Arche.Lessons.Next.N7Colours.Streets

open Finset Relation
open scoped Classical

/-- The cited theorem of Gallai and Roy, with the way read from its first vertex to its last and
cut to `m` vertices: if every proper colouring of `G` has at least `m` colours, every orientation
has a directed path with `m` different vertices. -/
lemma directed_path {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (F : V → V → Prop)
    (hF : Colourings.GallaiRoy.Orients G F) (m : ℕ) (hm : ∀ k, G.Colorable k → m ≤ k) :
    ∃ l : List V, l.IsChain F ∧ l.Nodup ∧ l.length = m := by
  have ex : ∃ k, G.Colorable k := ⟨_, G.colorable_of_fintype⟩
  obtain ⟨l, hl, nd, le⟩ := (Colourings.GallaiRoy.gallaiRoy G (Nat.find ex) (Nat.find_spec ex)
    fun n hn => Nat.find_min' ex hn).1 F hF
  have ch : l.reverse.IsChain F := List.isChain_reverse.mpr hl
  refine ⟨l.reverse.take m, ch.take m, (List.nodup_reverse.mpr nd).sublist (List.take_sublist _ _),
    ?_⟩
  have := (hm _ (Nat.find_spec ex)).trans le
  simpa using this

/-! ### Everybody has beaten the next one -/

/-- Any two different players have played one game, and exactly one of them has won it. -/
def Tournament {V : Type} (beat : V → V → Prop) : Prop :=
  ∀ x y, x ≠ y → (beat x y ∧ ¬ beat y x) ∨ (beat y x ∧ ¬ beat x y)

/-- The remark of the proof: `y` is put directly before the first player of the row that `y` has
beaten, or at the end if there is none. -/
lemma insert_player {V : Type} (beat : V → V → Prop)
    (game : Tournament beat) (y : V) (l : List V)
    (hl : l.IsChain beat) (hy : y ∉ l) :
    (l.takeWhile (fun x => ¬ beat y x) ++ y :: l.dropWhile (fun x => ¬ beat y x)).IsChain beat := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ya : y ≠ a := fun h => hy (by simp [h])
    by_cases b : beat y a
    · simpa [b] using hl
    · have ay : beat a y := (game y a ya).elim (fun h => (b h.1).elim) And.left
      have rest := ih hl.tail fun h => hy (by simp [h])
      have : ((a :: l).takeWhile (fun x => ¬ beat y x) ++
          y :: (a :: l).dropWhile (fun x => ¬ beat y x)) =
          a :: (l.takeWhile (fun x => ¬ beat y x) ++ y :: l.dropWhile (fun x => ¬ beat y x)) := by
        simp [b]
      rw [this]
      refine List.isChain_cons.mpr ⟨?_, rest⟩
      cases l with
      | nil => simpa using ay
      | cons c l =>
        by_cases b' : beat y c
        · simpa [b'] using ay
        · simpa [b'] using (List.isChain_cons_cons.mp hl).1

/-- The remark: inserting the players one after another gives a row of all. -/
theorem redei_by_insertion {V : Type} [Fintype V] (beat : V → V → Prop)
    (game : Tournament beat) :
    ∃ l : List V, l.IsChain beat ∧ l.Nodup ∧ ∀ x, x ∈ l := by
  suffices ∀ s : Finset V, ∃ l : List V, l.IsChain beat ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ s by
    obtain ⟨l, a, b, c⟩ := this univ
    exact ⟨l, a, b, fun x => (c x).mpr (mem_univ x)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert y s hy ih =>
    obtain ⟨l, a, b, c⟩ := ih
    have hyl : y ∉ l := fun h => hy ((c y).mp h)
    have perm : (l.takeWhile (fun x => ¬ beat y x) ++ y :: l.dropWhile (fun x => ¬ beat y x)).Perm
        (y :: l) := by
      have := List.perm_middle (a := y) (l₁ := l.takeWhile (fun x => ¬ beat y x))
        (l₂ := l.dropWhile (fun x => ¬ beat y x))
      rwa [List.takeWhile_append_dropWhile] at this
    exact ⟨_, insert_player beat game y l a hyl, perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hyl, b⟩),
      fun x => by rw [perm.mem_iff]; simp [c]⟩

/-- `comb.colours.redei.proof` (Rédei). If any two of finitely many players have played one game that
one of them has won, all players can be put in a row in which each has beaten the next one. -/
theorem redei {V : Type} [Fintype V] [Nonempty V] (beat : V → V → Prop)
    (game : Tournament beat) :
    ∃ l : List V, l.IsChain beat ∧ l.Nodup ∧ ∀ x, x ∈ l := by
  -- join any two players, and direct each edge from the winner to the loser
  have orient : Colourings.GallaiRoy.Orients (⊤ : SimpleGraph V) fun x y => x ≠ y ∧ beat x y := by
    refine ⟨fun x y => ⟨fun e => ?_, ?_⟩, fun x y h h' => ?_⟩
    · exact (game x y e).elim (fun h => .inl ⟨e, h.1⟩) fun h => .inr ⟨Ne.symm e, h.1⟩
    · exact fun h => h.elim And.left fun h => h.1.symm
    · exact (game x y h.1).elim (fun k => k.2 h'.2) fun k => k.2 h.2
  -- any two vertices have different colours, so `n` colours are needed
  have need (k : ℕ) (hk : (⊤ : SimpleGraph V).Colorable k) : Fintype.card V ≤ k := by
    obtain ⟨col⟩ := hk
    have inj : Function.Injective col := fun x y h => by
      by_contra ne
      exact col.valid (show (⊤ : SimpleGraph V).Adj x y from ne) h
    simpa using Fintype.card_le_of_injective col inj
  obtain ⟨l, hl, nd, len⟩ := directed_path ⊤ _ orient _ need
  -- there are only `n` vertices
  refine ⟨l, hl.imp fun _ _ h => h.2, nd, fun x => ?_⟩
  have : l.toFinset = univ := (card_eq_iff_eq_univ _).mp (by rw [List.toFinset_card_of_nodup nd, len])
  exact List.mem_toFinset.mp (this ▸ mem_univ x)

/-! ### Colours of an order -/

section Order

variable (P : Type) [PartialOrder P]

/-- Two different elements are joined if they are comparable. -/
def comparable : SimpleGraph P where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The numbers of elements of the chains of `P`. -/
def chainSizes : Set ℕ := {n | ∃ s : Finset P, IsChain (· ≤ ·) (s : Set P) ∧ s.card = n}

/-- The numbers of elements of the sets in which any two elements are joined. -/
def joinedSizes {V : Type} (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y) ∧ s.card = n}

variable {P}

/-- Elements any two of which are comparable form a chain, and conversely. -/
lemma joined_iff_chain (s : Finset P) :
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (comparable P).Adj x y) ↔ IsChain (· ≤ ·) (s : Set P) :=
  ⟨fun h x hx y hy ne => (h x hx y hy ne).2, fun h _ hx _ hy ne => ⟨ne, h hx hy ne⟩⟩

/-- Step 1. Joined elements have different colours, so a chain needs a colour for each element. -/
lemma chain_le_colours {s : Finset P} (hs : IsChain (· ≤ ·) (s : Set P)) {k : ℕ}
    (hk : (comparable P).Colorable k) : s.card ≤ k := by
  obtain ⟨col⟩ := hk
  have := card_le_card_of_injOn (s := s) (t := univ) col (fun _ _ => mem_univ _)
    fun x hx y hy h => by
      by_contra ne
      exact col.valid ((joined_iff_chain s).mpr hs x hx y hy ne) h
  simpa using this

variable [Fintype P]

/-- The chains whose greatest element is `x`. -/
noncomputable def chainsTo (x : P) : Finset (Finset P) :=
  univ.filter fun s => IsChain (· ≤ ·) (s : Set P) ∧ x ∈ s ∧ ∀ y ∈ s, y ≤ x

/-- Step 2. The largest number of elements of a chain whose greatest element is `x`. -/
noncomputable def height (x : P) : ℕ := (chainsTo x).sup card

lemma one_le_height (x : P) : 1 ≤ height x := by
  have : {x} ∈ chainsTo x := by simp [chainsTo]
  exact (card_singleton x).symm.le.trans (le_sup (f := card) this)

lemma exists_chain (x : P) : ∃ s ∈ chainsTo x, s.card = height x := by
  obtain ⟨s, hs, h⟩ := exists_mem_eq_sup (chainsTo x) ⟨{x}, by simp [chainsTo]⟩ card
  exact ⟨s, hs, h.symm⟩

/-- Step 2. A chain for `x` can be continued by a larger `y`. -/
lemma height_lt {x y : P} (h : x < y) : height x < height y := by
  obtain ⟨s, hs, e⟩ := exists_chain x
  obtain ⟨ch, _, top⟩ := (mem_filter.mp hs).2
  have new : y ∉ s := fun hy => (top y hy).not_gt h
  have : insert y s ∈ chainsTo y := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, mem_insert_self _ _, fun z hz => ?_⟩
    · rw [coe_insert]
      exact ch.insert fun z hz _ => .inr ((top z hz).trans h.le)
    · rcases mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact (top z hz).trans h.le
  have := le_sup (f := card) this
  rw [card_insert_of_notMem new, e] at this
  exact this

/-- Step 2. The height is a colouring with `h` colours. -/
lemma colour_by_height {h : ℕ} (hh : IsGreatest (chainSizes P) h) :
    (comparable P).Colorable h := by
  have le (x : P) : height x ≤ h := by
    obtain ⟨s, hs, e⟩ := exists_chain x
    exact hh.2 ⟨s, (mem_filter.mp hs).2.1, e⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => (⟨height x - 1, ?_⟩ : Fin h)) ?_⟩
  · have := one_le_height x
    have := le x
    omega
  · intro x y e eq
    have eq : height x - 1 = height y - 1 := congrArg Fin.val eq
    have := one_le_height x
    have := one_le_height y
    rcases e.2 with l | l
    · have := height_lt (lt_of_le_of_ne l e.1)
      omega
    · have := height_lt (lt_of_le_of_ne l e.1.symm)
      omega

/-- Part (a). -/
lemma part_a {h : ℕ} (hh : IsGreatest (chainSizes P) h) :
    IsLeast {k | (comparable P).Colorable k} h ∧ IsGreatest (joinedSizes (comparable P)) h := by
  have same : joinedSizes (comparable P) = chainSizes P := by
    ext n
    exact exists_congr fun s => and_congr_left' (joined_iff_chain s)
  refine ⟨⟨colour_by_height hh, fun k hk => ?_⟩, same ▸ hh⟩
  obtain ⟨s, hs, e⟩ := hh.1
  exact e ▸ chain_le_colours hs hk

omit [Fintype P] in
/-- A largest number of elements of a chain exists. -/
lemma exists_greatest [Finite P] : ∃ h, IsGreatest (chainSizes P) h := by
  have := Fintype.ofFinite P
  have bdd : BddAbove (chainSizes P) := ⟨Fintype.card P, by rintro _ ⟨s, _, rfl⟩; exact card_le_univ s⟩
  exact ⟨_, Nat.sSup_mem ⟨0, ∅, by simp⟩ bdd, fun _ h => le_csSup bdd h⟩

/-- `comb.colours.comparability.proof`. Let `P` be a finite nonempty ordered set, and join two
different elements if they are comparable. The largest number `h` of elements of a chain exists; it is
the least number of colours, and the largest number of elements any two of which are joined. The
same holds for the part of the graph on any nonempty subset `S`. -/
theorem comparability [Nonempty P] :
    (∃ h, IsGreatest (chainSizes P) h ∧ IsLeast {k | (comparable P).Colorable k} h ∧
      IsGreatest (joinedSizes (comparable P)) h) ∧
    ∀ S : Set P, S.Nonempty →
      ∃ h, IsGreatest {n | ∃ s : Finset P, (s : Set P) ⊆ S ∧ IsChain (· ≤ ·) (s : Set P) ∧
          s.card = n} h ∧
        IsLeast {k | ((comparable P).induce S).Colorable k} h ∧
        IsGreatest (joinedSizes ((comparable P).induce S)) h := by
  constructor
  · obtain ⟨h, hh⟩ := exists_greatest (P := P)
    exact ⟨h, hh, part_a hh⟩
  -- Step 3. `S` is an ordered set with the same comparisons
  · intro S _
    have same : (comparable P).induce S = comparable S := by
      ext x y
      simp [comparable, Subtype.ext_iff]
    have sizes : {n | ∃ s : Finset P, (s : Set P) ⊆ S ∧ IsChain (· ≤ ·) (s : Set P) ∧
        s.card = n} = chainSizes S := by
      ext n
      constructor
      · rintro ⟨s, hS, ch, rfl⟩
        refine ⟨s.subtype (· ∈ S), fun x hx y hy ne => ?_, ?_⟩
        · exact ch (by simpa using hx) (by simpa using hy) fun e => ne (Subtype.ext e)
        · rw [card_subtype, filter_true_of_mem fun x hx => hS hx]
      · rintro ⟨s, ch, rfl⟩
        refine ⟨s.map (Function.Embedding.subtype _), by simp, ?_, card_map _⟩
        rintro _ hx _ hy ne
        obtain ⟨x, kx, rfl⟩ := mem_map.mp (mem_coe.mp hx)
        obtain ⟨y, ky, rfl⟩ := mem_map.mp (mem_coe.mp hy)
        exact ch kx ky fun e => ne (by rw [e])
    obtain ⟨h, hh⟩ := exists_greatest (P := S)
    rw [same, sizes]
    exact ⟨h, hh, part_a hh⟩

end Order

/-! ### The longest way to a vertex -/

/-- The numbers of vertices of the directed paths of different vertices that end at `v`. -/
def pathSizes {V : Type} (D : V → V → Prop) (v : V) : Set ℕ :=
  {n | ∃ l : List V, l.IsChain D ∧ l.Nodup ∧ l.getLast? = some v ∧ l.length = n}

/-- The triangle `0 → 1 → 2 → 0`. -/
def round (x y : Fin 3) : Prop := y = x + 1

/-- The refuted claim: the numbers of the longest ways are different for neighbours. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (D : V → V → Prop),
    Colourings.GallaiRoy.Orients G D → ∀ N : V → ℕ, (∀ v, IsGreatest (pathSizes D v) (N v)) →
      ∀ u v, G.Adj u v → N u ≠ N v

/-- A way to `u` that does not pass `v` can be continued along `u → v`. -/
lemma continue_path {V : Type} {D : V → V → Prop} {N : V → ℕ}
    (hN : ∀ v, IsGreatest (pathSizes D v) (N v)) {u v : V} (e : D u v) {l : List V}
    (ch : l.IsChain D) (nd : l.Nodup) (last : l.getLast? = some u) (len : l.length = N u)
    (hv : v ∉ l) : N u < N v := by
  refine (hN v).2 ⟨l ++ [v], ?_, ?_, by simp, by simp [len]⟩
  · refine List.isChain_append.mpr ⟨ch, by simp, ?_⟩
    simp [last, e]
  · simpa [List.nodup_append] using ⟨nd, fun a ha h => hv (h ▸ ha)⟩

/-- Every vertex of a way has a way to its end. -/
lemma reach_last {V : Type} {D : V → V → Prop} {u v : V} {l : List V} (ch : l.IsChain D)
    (last : l.getLast? = some u) (hv : v ∈ l) : ReflTransGen D v u := by
  induction l generalizing v with
  | nil => simp at hv
  | cons a l ih =>
    cases l with
    | nil => simp_all [ReflTransGen.refl]
    | cons b l =>
      obtain ⟨e, ch'⟩ := List.isChain_cons_cons.mp ch
      have last' : (b :: l).getLast? = some u := by simpa using last
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .head e (ih ch' last' (by simp))
      · exact ih ch' last' hv

/-- Where the argument breaks: for some edge `u → v` a longest path to `u` has already passed `v`
exactly if there is a round trip. -/
lemma breaks_iff {V : Type} (D : V → V → Prop) (N : V → ℕ)
    (hN : ∀ v, IsGreatest (pathSizes D v) (N v)) :
    (∃ u v, D u v ∧ ∃ l : List V, l.IsChain D ∧ l.Nodup ∧ l.getLast? = some u ∧
      l.length = N u ∧ v ∈ l) ↔ ∃ x, TransGen D x x := by
  constructor
  · rintro ⟨u, v, e, l, ch, _, last, _, hv⟩
    exact ⟨v, .tail' (reach_last ch last hv) e⟩
  · rintro ⟨x, loop⟩
    by_contra! no
    have inc {u v} (e : D u v) : N u < N v := by
      obtain ⟨l, ch, nd, last, len⟩ := (hN u).1
      exact continue_path hN e ch nd last len (no u v e l ch nd last len)
    have : ∀ {y}, TransGen D x y → N x < N y := by
      intro y p
      induction p with
      | single e => exact inc e
      | tail _ e ih => exact ih.trans (inc e)
    exact (this loop).false

/-- `comb.colours.false-longest-route.witness`. In the directed triangle the paths `1 → 2 → 0`,
`2 → 0 → 1`, `0 → 1 → 2` give every vertex the number `3`, although any two vertices are joined.
So the claim is false. The longest paths fail to be continued exactly if there is a round trip. -/
theorem false_longest_route :
    Colourings.GallaiRoy.Orients (⊤ : SimpleGraph (Fin 3)) round ∧
    ([1, 2, 0].IsChain round ∧ [2, 0, 1].IsChain round ∧ [0, 1, 2].IsChain round) ∧
    (∀ v, IsGreatest (pathSizes round v) 3) ∧ ¬ Claim ∧
    ∀ (V : Type) (D : V → V → Prop) (N : V → ℕ), (∀ v, IsGreatest (pathSizes D v) (N v)) →
      ((∃ u v, D u v ∧ ∃ l : List V, l.IsChain D ∧ l.Nodup ∧ l.getLast? = some u ∧
        l.length = N u ∧ v ∈ l) ↔ ∃ x, TransGen D x x) := by
  have orient : Colourings.GallaiRoy.Orients (⊤ : SimpleGraph (Fin 3)) round := by
    simp only [Colourings.GallaiRoy.Orients, SimpleGraph.top_adj, round]
    decide
  have paths : [1, 2, 0].IsChain round ∧ [2, 0, 1].IsChain round ∧ [0, 1, 2].IsChain round := by
    simp [round]
  have three (v : Fin 3) : IsGreatest (pathSizes round v) 3 := by
    constructor
    · fin_cases v
      · exact ⟨_, paths.1, by decide, rfl, rfl⟩
      · exact ⟨_, paths.2.1, by decide, rfl, rfl⟩
      · exact ⟨_, paths.2.2, by decide, rfl, rfl⟩
    · rintro _ ⟨l, _, nd, _, rfl⟩
      simpa using nd.length_le_card
  exact ⟨orient, paths, three,
    fun h => h (Fin 3) ⊤ round orient (fun _ => 3) three 0 1 (by simp) rfl,
    fun V D N hN => breaks_iff D N hN⟩

/-! ### Two kinds of victories -/

/-- Step 1. The players cannot be coloured by pairs of colours. -/
lemma one_needs_more {V : Type} [Fintype V] {a b : ℕ} (hV : Fintype.card V = a * b + 1)
    (R S : SimpleGraph V) (all : ∀ x y, x ≠ y → R.Adj x y ∨ S.Adj x y) :
    ¬ R.Colorable a ∨ ¬ S.Colorable b := by
  by_contra! h
  obtain ⟨⟨r⟩, ⟨s⟩⟩ := h
  have inj : Function.Injective fun x => (r x, s x) := fun x y h => by
    by_contra ne
    exact (all x y ne).elim (fun e => r.valid e (congrArg Prod.fst h))
      fun e => s.valid e (congrArg Prod.snd h)
  have := Fintype.card_le_of_injective _ inj
  simp [hV] at this

/-- Part (a). -/
lemma two_kinds_a {a b : ℕ} (V : Type) [Fintype V] (hV : Fintype.card V = a * b + 1)
    (beat regular : V → V → Prop) (game : Tournament beat)
    (sym : ∀ x y, regular x y ↔ regular y x) :
    (∃ l : List V, l.IsChain (fun x y => beat x y ∧ regular x y) ∧ l.Nodup ∧ l.length = a + 1) ∨
    ∃ l : List V, l.IsChain (fun x y => beat x y ∧ ¬ regular x y) ∧ l.Nodup ∧ l.length = b + 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- the graph of the games of one kind
  let games (kind : V → V → Prop) (hk : ∀ x y, kind x y ↔ kind y x) : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ kind x y
      symm := ⟨fun x y h => ⟨h.1.symm, (hk x y).mp h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  -- Step 2 for one kind
  have row (kind : V → V → Prop) (hk : ∀ x y, kind x y ↔ kind y x) (m : ℕ)
      (h : ¬ (games kind hk).Colorable m) :
      ∃ l : List V, l.IsChain (fun x y => beat x y ∧ kind x y) ∧ l.Nodup ∧ l.length = m + 1 := by
    have orient : Colourings.GallaiRoy.Orients (games kind hk)
        fun x y => x ≠ y ∧ beat x y ∧ kind x y := by
      refine ⟨fun x y => ⟨fun e => ?_, ?_⟩, fun x y h h' => ?_⟩
      · exact (game x y e.1).elim (fun h => .inl ⟨e.1, h.1, e.2⟩)
          fun h => .inr ⟨e.1.symm, h.1, (hk x y).mp e.2⟩
      · exact fun h => h.elim (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1.symm, (hk y x).mp h.2.2⟩
      · exact (game x y h.1).elim (fun k => k.2 h'.2.1) fun k => k.2 h.2.1
    obtain ⟨l, ch, nd, len⟩ := directed_path _ _ orient (m + 1) fun k hk => by
      by_contra lt
      exact h (hk.mono (by omega))
    exact ⟨l, ch.imp fun _ _ h => h.2, nd, len⟩
  have sym' (x y : V) : ¬ regular x y ↔ ¬ regular y x := not_congr (sym x y)
  exact (one_needs_more hV (games regular sym) (games _ sym') fun x y ne =>
    (em (regular x y)).imp (fun h => ⟨ne, h⟩) fun h => ⟨ne, h⟩).imp (row _ sym a) (row _ sym' b)

/-- A list in which a transitive relation holds from each entry to the next, as a sequence. -/
lemma list_to_sequence {n m : ℕ} (l : List (Fin n)) (r : Fin n → Fin n → Prop) [IsTrans _ r]
    (ch : l.IsChain r) (len : l.length = m) :
    ∃ s : Fin m → Fin n, ∀ i j, i < j → r (s i) (s j) := by
  subst len
  exact ⟨l.get, fun i j h => List.pairwise_iff_get.mp ch.pairwise i j h⟩

/-- `x.comb.colours.two-kinds.solution`. (a) In a tournament of `a b + 1` players without draws, whose
games are divided into two kinds, there are `a + 1` different players each of whom has beaten the
next one in regular time, or `b + 1` different players each of whom has beaten the next one
afterwards. (b) A sequence of `a b + 1` different real numbers has a rising subsequence with `a + 1`
terms or a falling one with `b + 1` terms. -/
theorem two_kinds (a b : ℕ) (_ : 1 ≤ a) (_ : 1 ≤ b) :
    (∀ (V : Type) [Fintype V], Fintype.card V = a * b + 1 → ∀ beat regular : V → V → Prop,
      Tournament beat → (∀ x y, regular x y ↔ regular y x) →
      (∃ l : List V, l.IsChain (fun x y => beat x y ∧ regular x y) ∧ l.Nodup ∧
        l.length = a + 1) ∨
      ∃ l : List V, l.IsChain (fun x y => beat x y ∧ ¬ regular x y) ∧ l.Nodup ∧
        l.length = b + 1) ∧
    ∀ x : Fin (a * b + 1) → ℝ, Function.Injective x →
      (∃ s : Fin (a + 1) → Fin (a * b + 1), StrictMono s ∧ StrictMono (x ∘ s)) ∨
      ∃ s : Fin (b + 1) → Fin (a * b + 1), StrictMono s ∧ StrictAnti (x ∘ s) := by
  refine ⟨fun V _ hV beat regular game sym => two_kinds_a V hV beat regular game sym, ?_⟩
  -- Step 3. The players are the places; `i` beats `j` if `i < j`
  intro x inj
  have game : Tournament fun i j : Fin (a * b + 1) => i < j := fun i j ne =>
    (lt_or_gt_of_ne ne).elim (fun h => .inl ⟨h, h.not_gt⟩) fun h => .inr ⟨h, h.not_gt⟩
  have sym (i j : Fin (a * b + 1)) : (i < j ↔ x i < x j) ↔ (j < i ↔ x j < x i) := by
    rcases eq_or_ne i j with rfl | ne
    · rfl
    · rw [← not_le, ← not_le (a := x j), not_iff_not, (inj.ne ne.symm).le_iff_lt, ne.symm.le_iff_lt]
  rcases two_kinds_a (a := a) (b := b) _ (by simp) (fun i j => i < j) (fun i j => i < j ↔ x i < x j) game sym with
    ⟨l, ch, _, len⟩ | ⟨l, ch, _, len⟩
  · let r (i j : Fin (a * b + 1)) := i < j ∧ x i < x j
    have : IsTrans _ r := ⟨fun _ _ _ h k => ⟨h.1.trans k.1, h.2.trans k.2⟩⟩
    obtain ⟨s, hs⟩ := list_to_sequence l r (ch.imp fun _ _ h => ⟨h.1, h.2.mp h.1⟩) len
    exact .inl ⟨s, fun i j h => (hs i j h).1, fun i j h => (hs i j h).2⟩
  · let r (i j : Fin (a * b + 1)) := i < j ∧ x j < x i
    have : IsTrans _ r := ⟨fun _ _ _ h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩
    obtain ⟨s, hs⟩ := list_to_sequence l r (ch.imp fun i j h => ⟨h.1,
      lt_of_le_of_ne (not_lt.mp fun k => h.2 ⟨fun _ => k, fun _ => h.1⟩)
        (inj.ne h.1.ne')⟩) len
    exact .inr ⟨s, fun i j h => (hs i j h).1, fun i j h => (hs i j h).2⟩

end Arche.Lessons.Next.N7Colours.Streets
