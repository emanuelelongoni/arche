import Arche.Lessons.First.W9Graphs.OpenEuler

open SimpleGraph

namespace Arche.Lessons.First.W9Graphs.Dominoes
open OpenEuler

/-- A tile as it lies in a line: its left and its right number, from `0` to `q`. -/
abbrev Tile (q : ℕ) := Fin (q + 1) × Fin (q + 1)

variable {q : ℕ}

/-- The tile without its orientation. -/
def name (t : Tile q) : Sym2 (Fin (q + 1)) := s(t.1, t.2)

/-- A line has a tile, and neighbouring tiles touch with equal numbers. -/
def IsLine (l : List (Tile q)) : Prop := l ≠ [] ∧ l.IsChain fun s t => s.2 = t.1

/-- The lines `L` together contain each tile of the game exactly once. -/
def Laid (L : List (List (Tile q))) : Prop :=
  (∀ l ∈ L, IsLine l) ∧ (L.flatten.map name).Nodup ∧ ∀ e, e ∈ L.flatten.map name

/-! Step 1, from lines to walks. -/

/-- A line, without the tiles with equal numbers, is a walk in the complete graph. -/
lemma walk_of_line : ∀ (l : List (Tile q)) (hl : l ≠ []), (l.IsChain fun s t => s.2 = t.1) →
    ∀ a b, (l.head hl).1 = a → (l.getLast hl).2 = b →
    ∃ p : (⊤ : SimpleGraph (Fin (q + 1))).Walk a b,
      p.edges = (l.map name).filter fun e => ¬ e.IsDiag
  | [(a, b)], _, _, c, d, hc, hd => by
    obtain rfl : a = c := hc
    obtain rfl : b = d := hd
    by_cases h : a = b
    · subst h; exact ⟨.nil, by simp [name]⟩
    · exact ⟨.cons (by simpa using h) .nil, by simp [name, h]⟩
  | (a, b) :: t :: l, _, hc, c, d, ha, hd => by
    obtain rfl : a = c := ha
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.mp hc
    obtain rfl : b = t.1 := h1
    obtain ⟨p, hp⟩ := walk_of_line (t :: l) (by simp) h2 t.1 d rfl (by simpa using hd)
    by_cases h : a = t.1
    · subst h
      exact ⟨p, by rw [hp]; simp [name]⟩
    · refine ⟨.cons (by simpa using h) p, ?_⟩
      rw [Walk.edges_cons, hp]
      simp [name, h]

lemma walks_of_lines : ∀ L : List (List (Tile q)), (∀ l ∈ L, IsLine l) →
    ∃ W : List (Stroke (⊤ : SimpleGraph (Fin (q + 1)))), W.length = L.length ∧
      used W = (L.flatten.map name).filter fun e => ¬ e.IsDiag
  | [], _ => ⟨[], rfl, rfl⟩
  | l :: L, h => by
    obtain ⟨W, h1, h2⟩ := walks_of_lines L fun m hm => h m (List.mem_cons_of_mem _ hm)
    obtain ⟨hl, hc⟩ := h l List.mem_cons_self
    obtain ⟨p, hp⟩ := walk_of_line l hl hc _ _ rfl rfl
    refine ⟨⟨_, _, p⟩ :: W, by simp [h1], ?_⟩
    simp only [used, List.flatMap_cons, List.flatten_cons, List.map_append,
      List.filter_append] at h2 ⊢
    rw [h2, hp]

lemma covers_of_laid {L : List (List (Tile q))} (hL : Laid L)
    {W : List (Stroke (⊤ : SimpleGraph (Fin (q + 1))))}
    (h : used W = (L.flatten.map name).filter fun e => ¬ e.IsDiag) : Covers W := by
  refine ⟨h ▸ hL.2.1.filter _, fun e he => ?_⟩
  rw [h, List.mem_filter]
  exact ⟨hL.2.2 e, by simpa using not_isDiag_of_mem_edgeSet _ he⟩

/-! Step 1, from walks to lines. -/

/-- The steps of a walk, one after the other, are a line. -/
def tiles {a b : Fin (q + 1)} (p : (⊤ : SimpleGraph (Fin (q + 1))).Walk a b) : List (Tile q) :=
  p.darts.map fun d => d.toProd

lemma tiles_chain {a b : Fin (q + 1)} (p : (⊤ : SimpleGraph (Fin (q + 1))).Walk a b) :
    (tiles p).IsChain fun s t => s.2 = t.1 := by
  rw [tiles, List.isChain_map]
  exact p.isChain_dartAdj_darts

lemma tiles_name {a b : Fin (q + 1)} (p : (⊤ : SimpleGraph (Fin (q + 1))).Walk a b) :
    (tiles p).map name = p.edges := by
  rw [tiles, List.map_map]
  rfl

/-- The tile with `i` twice is put in at a place where the line visits `i`. -/
lemma insert_double {l : List (Tile q)} (hl : IsLine l) {t : Tile q} (ht : t ∈ l)
    {i : Fin (q + 1)} (hi : t.1 = i ∨ t.2 = i) : ∃ l', IsLine l' ∧ l'.Perm ((i, i) :: l) := by
  obtain ⟨s, r, rfl⟩ := List.append_of_mem ht
  have h := hl.2
  rw [List.isChain_append, List.isChain_cons] at h
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  rcases hi with rfl | rfl
  · refine ⟨s ++ (t.1, t.1) :: t :: r, ⟨by simp, ?_⟩, List.perm_middle⟩
    rw [List.isChain_append, List.isChain_cons_cons, List.isChain_cons]
    exact ⟨h1, ⟨rfl, h2, h3⟩, by simpa using h4⟩
  · refine ⟨s ++ t :: (t.2, t.2) :: r, ⟨by simp, ?_⟩, ?_⟩
    · rw [List.isChain_append, List.isChain_cons_cons, List.isChain_cons]
      exact ⟨h1, ⟨rfl, h2, h3⟩, by simpa using h4⟩
    · exact ((List.Perm.swap _ _ r).append_left s).trans List.perm_middle

lemma insert_family {i : Fin (q + 1)} : ∀ L : List (List (Tile q)), (∀ l ∈ L, IsLine l) →
    (∃ t ∈ L.flatten, t.1 = i ∨ t.2 = i) → ∃ L' : List (List (Tile q)),
      (∀ l ∈ L', IsLine l) ∧ L'.length = L.length ∧ L'.flatten.Perm ((i, i) :: L.flatten)
  | [], _, h => by simp at h
  | l :: L, hL, ⟨t, ht, hi⟩ => by
    rw [List.forall_mem_cons] at hL
    rw [List.flatten_cons, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨l', h1, h2⟩ := insert_double hL.1 ht hi
      exact ⟨l' :: L, List.forall_mem_cons.mpr ⟨h1, hL.2⟩, rfl, h2.append_right _⟩
    · obtain ⟨L', h1, h2, h3⟩ := insert_family L hL.2 ⟨t, ht, hi⟩
      exact ⟨l :: L', List.forall_mem_cons.mpr ⟨hL.1, h1⟩, by simp [h2],
        (h3.append_left l).trans List.perm_middle⟩

/-- All tiles with equal numbers are put in, one after the other. -/
lemma insert_all {L : List (List (Tile q))} (hL : ∀ l ∈ L, IsLine l)
    (vis : ∀ i, ∃ t ∈ L.flatten, t.1 = i ∨ t.2 = i) : ∀ is : List (Fin (q + 1)),
      ∃ L' : List (List (Tile q)), (∀ l ∈ L', IsLine l) ∧ L'.length = L.length ∧
        L'.flatten.Perm (is.map (fun i => (i, i)) ++ L.flatten)
  | [] => ⟨L, hL, rfl, .refl _⟩
  | i :: is => by
    obtain ⟨L₁, h1, h2, h3⟩ := insert_all hL vis is
    obtain ⟨t, ht, hi⟩ := vis i
    obtain ⟨L₂, h4, h5, h6⟩ := insert_family (i := i) L₁ h1
      ⟨t, h3.mem_iff.mpr (List.mem_append_right _ ht), hi⟩
    exact ⟨L₂, h4, h5.trans h2, h6.trans (h3.cons _)⟩

/-- Walks without steps are left out, the others give lines. -/
lemma lines_of_walks : ∀ W : List (Stroke (⊤ : SimpleGraph (Fin (q + 1)))),
    ∃ L : List (List (Tile q)), (∀ l ∈ L, IsLine l) ∧ L.length ≤ W.length ∧
      L.flatten.map name = used W
  | [] => ⟨[], by simp, le_rfl, rfl⟩
  | w :: W => by
    obtain ⟨L, h1, h2, h3⟩ := lines_of_walks W
    have hw := tiles_name w.2.2
    by_cases h : tiles w.2.2 = []
    · refine ⟨L, h1, h2.trans (by simp), ?_⟩
      rw [h] at hw
      simp [h3, used, ← hw]
    · refine ⟨tiles w.2.2 :: L, List.forall_mem_cons.mpr ⟨⟨h, tiles_chain _⟩, h1⟩, by simpa, ?_⟩
      simp [h3, used, ← hw]

lemma laid_of_covers (hq : 1 ≤ q) {W : List (Stroke (⊤ : SimpleGraph (Fin (q + 1))))}
    (hW : Covers W) : ∃ L : List (List (Tile q)), Laid L ∧ L.length ≤ W.length := by
  obtain ⟨L, h1, h2, h3⟩ := lines_of_walks W
  -- every number is visited, since it has an edge
  have : Nontrivial (Fin (q + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have vis (i : Fin (q + 1)) : ∃ t ∈ L.flatten, t.1 = i ∨ t.2 = i := by
    obtain ⟨j, hj⟩ := exists_ne i
    have h := hW.2 s(i, j) (by simpa using hj.symm)
    rw [← h3] at h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    have hi : i ∈ name t := by rw [e]; simp
    exact ⟨t, ht, by simpa [name, eq_comm] using hi⟩
  obtain ⟨L', h4, h5, h6⟩ := insert_all h1 vis (List.finRange (q + 1))
  have hn := h6.map name
  rw [List.map_append, h3, List.map_map] at hn
  refine ⟨L', ⟨h4, hn.nodup_iff.mpr ?_, fun e => hn.mem_iff.mpr ?_⟩, h5.trans_le h2⟩
  · refine List.nodup_append'.mpr ⟨(List.nodup_finRange _).map fun i j h => ?_, hW.1, ?_⟩
    · simpa [name] using h
    · intro e h1 h2
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp h1
      exact not_isDiag_of_mem_edgeSet _ (used_sub W h2) rfl
  · rw [List.mem_append]
    induction e using Sym2.inductionOn with | _ i j =>
    by_cases h : i = j
    · subst h
      exact .inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · exact .inr (hW.2 _ (by simpa using h))

/-- Step 1: for `q ≥ 1`, the least numbers of lines and of walks are equal. -/
theorem lines_iff_walks (hq : 1 ≤ q) (m : ℕ) :
    (∃ L : List (List (Tile q)), Laid L ∧ L.length ≤ m) ↔
      ∃ W : List (Stroke (⊤ : SimpleGraph (Fin (q + 1)))), Covers W ∧ W.length ≤ m := by
  constructor
  · rintro ⟨L, hL, h⟩
    obtain ⟨W, h1, h2⟩ := walks_of_lines L hL.1
    exact ⟨W, covers_of_laid hL h2, h1.trans_le h⟩
  · rintro ⟨W, hW, h⟩
    obtain ⟨L, h1, h2⟩ := laid_of_covers hq hW
    exact ⟨L, h1, h2.trans h⟩

/-- Every number has the degree `q`. -/
lemma degree_top (i : Fin (q + 1)) : (⊤ : SimpleGraph (Fin (q + 1))).degree i = q := by
  simp

/-- Step 2. -/
lemma six : (∃ l : List (Tile 6), Laid [l]) ∧
    ∀ (l : List (Tile 6)) (hl : l ≠ []), Laid [l] → (l.head hl).1 = (l.getLast hl).2 := by
  constructor
  · obtain ⟨x, p, hp⟩ := (Graphs.Eulerian.circuit (G := (⊤ : SimpleGraph (Fin 7)))
      connected_top).mpr fun i => by rw [degree_top]; decide
    obtain ⟨L, hL, h⟩ := laid_of_covers (q := 6) (by norm_num) (covers_single.mpr hp)
    match L, h with
    | [], _ => exact absurd (hL.2.2 s(0, 0)) (by simp)
    | [l], _ => exact ⟨l, hL⟩
  · intro l hl h
    by_contra hne
    obtain ⟨p, hp⟩ := walk_of_line l hl (h.1 l (by simp)).2 _ _ rfl rfl
    have hW : Covers [⟨_, _, p⟩] := covers_of_laid h (by simpa [used] using hp)
    have odd := (single_ends hne (covers_single.mp hW) _).mpr (.inl rfl)
    rw [degree_top] at odd
    exact absurd odd (by decide)

/-- Step 3. -/
lemma five : (∃ L : List (List (Tile 5)), Laid L ∧ L.length = 3) ∧
    ∀ L : List (List (Tile 5)), Laid L → 3 ≤ L.length := by
  obtain ⟨⟨W, hW, h3⟩, least⟩ := (open_euler (G := (⊤ : SimpleGraph (Fin 6)))).1 connected_top 3
    (by norm_num) (by
      rw [Finset.filter_true_of_mem fun i _ => by rw [degree_top]; decide]
      decide)
  have lower (L : List (List (Tile 5))) (hL : Laid L) : 3 ≤ L.length := by
    obtain ⟨W', hW', h⟩ := (lines_iff_walks (by norm_num) _).mp ⟨L, hL, le_rfl⟩
    exact (least W' hW').1.trans h
  obtain ⟨L, hL, h⟩ := (lines_iff_walks (by norm_num) 3).mpr ⟨W, hW, h3.le⟩
  exact ⟨⟨L, hL, h.antisymm (lower L hL)⟩, lower⟩

/-- x.comb.walks.dominoes.solution: (a) for `q = 6` the 28 tiles fit into one line, and the two
numbers at the ends of every such line are equal; (b) for `q = 5` three lines are the least number
for the 21 tiles. -/
theorem dominoes :
    (Fintype.card (Sym2 (Fin 7)) = 28 ∧ (∃ l : List (Tile 6), Laid [l]) ∧
      ∀ (l : List (Tile 6)) (hl : l ≠ []), Laid [l] → (l.head hl).1 = (l.getLast hl).2) ∧
    (Fintype.card (Sym2 (Fin 6)) = 21 ∧
      IsLeast {m | ∃ L : List (List (Tile 5)), Laid L ∧ L.length = m} 3) := by
  refine ⟨⟨by simp [Sym2.card, Nat.choose], six⟩, by simp [Sym2.card, Nat.choose], five.1, ?_⟩
  rintro m ⟨L, hL, rfl⟩
  exact five.2 L hL

end Arche.Lessons.First.W9Graphs.Dominoes
