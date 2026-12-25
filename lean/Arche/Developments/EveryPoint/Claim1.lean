import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Arche.Lessons.First.W9Graphs.Knights

set_option autoImplicit false

namespace Arche.Developments.EveryPoint.Claim1

open Arche.Lessons.First.W9Graphs
open Knights (Cell Jump number ring ring_injective)

/-!
Certificate for the claim `m1` of `dev.comb.graphs.connected.every-point`, stated in the section "The
graph of all positions".

The cells, the jump of a knight, the numbers of the cells and the ring `1, 6, 7, 2, 9, 4, 3, 8` are
those of the certificate of `comb.walks.eg-knights`. There the four knights have names. Here knights of
the same colour are not told apart: a position is the set of the two white cells and the set of the two
black ones. This gives `420` positions and not `1680`.

The proof cuts the ring between its places `7` and `0`. Knights that move towards the place `0` come to
stand on the places `0, 1, 2, 3`, in one of six orders of the colours. If the knight on `0` goes on to
`7` and all follow, the first colour becomes the last one. So the six orders fall into two rounds, and
the function `Alternate`, which no move changes, separates them.
-/

/-- A position: two white cells and two black cells, all different, and none of them the cell `5` in
the middle. -/
abbrev Position := {p : Finset Cell × Finset Cell //
  (p.1.card = 2 ∧ p.2.card = 2) ∧ Disjoint p.1 p.2 ∧ (1, 1) ∉ p.1 ∧ (1, 1) ∉ p.2}

/-- One move: a white or a black knight jumps from its cell `c` to a cell `d` that is empty, and all
others stay. -/
def Move (p q : Position) : Prop :=
  ∃ c d, Jump c d ∧ d ∉ p.1.1 ∧ d ∉ p.1.2 ∧
    ((c ∈ p.1.1 ∧ q.1.1 = insert d (p.1.1.erase c) ∧ q.1.2 = p.1.2) ∨
      (c ∈ p.1.2 ∧ q.1.2 = insert d (p.1.2.erase c) ∧ q.1.1 = p.1.1))

theorem jump_symm : ∀ c d, Jump c d → Jump d c := by decide

theorem move_symm {p q : Position} (m : Move p q) : Move q p := by
  obtain ⟨c, d, jump, h1, h2, ⟨hc, e1, e2⟩ | ⟨hc, e2, e1⟩⟩ := m
  · have ne : c ≠ d := fun e => h1 (e ▸ hc)
    have away : c ∉ p.1.2 := Finset.disjoint_left.mp p.2.2.1 hc
    refine ⟨d, c, jump_symm _ _ jump, ?_, e2 ▸ away, .inl ⟨?_, ?_, e2.symm⟩⟩
    · rw [e1]; simp [ne]
    · rw [e1]; simp
    · rw [e1, Finset.erase_insert (fun h => h1 (Finset.mem_of_mem_erase h)), Finset.insert_erase hc]
  · have ne : c ≠ d := fun e => h2 (e ▸ hc)
    have away : c ∉ p.1.1 := Finset.disjoint_right.mp p.2.2.1 hc
    refine ⟨d, c, jump_symm _ _ jump, e1 ▸ away, ?_, .inr ⟨?_, ?_, e1.symm⟩⟩
    · rw [e2]; simp [ne]
    · rw [e2]; simp
    · rw [e2, Finset.erase_insert (fun h => h2 (Finset.mem_of_mem_erase h)), Finset.insert_erase hc]

/-- The graph of the positions: two are neighbours if one move leads from one to the other. -/
def positions : SimpleGraph Position where
  Adj := Move
  symm := ⟨fun _ _ => move_symm⟩
  loopless := ⟨by
    rintro p ⟨c, d, -, h1, h2, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩
    · exact h1 (e ▸ Finset.mem_insert_self _ _)
    · exact h2 (e ▸ Finset.mem_insert_self _ _)⟩

/-- The beginning: white on `1` and `3`, black on `7` and `9`. -/
def start : Position := ⟨({(0, 0), (0, 2)}, {(2, 0), (2, 2)}), by decide⟩

/-- White on `7` and `9`, black on `1` and `3`. -/
def exchanged : Position := ⟨({(2, 0), (2, 2)}, {(0, 0), (0, 2)}), by decide⟩

/-- White on `1` and `9`, black on `3` and `7`. -/
def crossed : Position := ⟨({(0, 0), (2, 2)}, {(0, 2), (2, 0)}), by decide⟩

/-! ### The number of positions -/

/-- The eight outer cells. -/
def outer : Finset Cell := Finset.univ.erase (1, 1)

theorem card_positions : Nat.card Position = 420 := by
  have e : Position ≃ ((outer.powersetCard 2).sigma fun W => (outer \ W).powersetCard 2) :=
    { toFun := fun p => ⟨⟨p.1.1, p.1.2⟩, by
        obtain ⟨⟨W, B⟩, ⟨h1, h2⟩, h3, h4, h5⟩ := p
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_sdiff]
        exact ⟨⟨by simpa [outer, Finset.subset_erase] using h4, h1⟩,
          ⟨by simpa [outer, Finset.subset_erase] using h5, h3.symm⟩, h2⟩⟩
      invFun := fun s => ⟨(s.1.1, s.1.2), by
        obtain ⟨⟨W, B⟩, h⟩ := s
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_sdiff] at h
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
        exact ⟨⟨h2, h5⟩, h4.symm, fun h => by simpa [outer] using h1 h,
          fun h => by simpa [outer] using h3 h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_sigma]
  have : ∀ W ∈ outer.powersetCard 2, ((outer \ W).powersetCard 2).card = 15 := by
    intro W hW
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hW
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset h1, h2]
    decide
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard]
  decide

/-! ### Positions by their places on the ring -/

/-- The cell at the place `n` of the ring. -/
def at' (n : ℕ) : Cell := ring n

theorem at_inj {i j : ℕ} (hi : i < 8) (hj : j < 8) : at' i = at' j ↔ i = j := by
  have : ∀ i j : Fin 8, at' i = at' j ↔ i.val = j.val := by decide
  exact this ⟨i, hi⟩ ⟨j, hj⟩

theorem at_ne_middle {i : ℕ} (hi : i < 8) : at' i ≠ (1, 1) := by
  have : ∀ i : Fin 8, at' i ≠ (1, 1) := by decide
  exact this ⟨i, hi⟩

/-- Two places next to each other on the ring: `7` and `0` are. -/
def Next (i j : ℕ) : Prop := j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 7) ∨ (i = 7 ∧ j = 0)

instance (i j : ℕ) : Decidable (Next i j) := by unfold Next; infer_instance

theorem jump_at {i j : ℕ} (hi : i < 8) (hj : j < 8) : Jump (at' i) (at' j) ↔ Next i j := by
  have : ∀ i j : Fin 8, Jump (at' i) (at' j) ↔ Next i j := by decide
  exact this ⟨i, hi⟩ ⟨j, hj⟩

/-- Every cell but the middle is on the ring. -/
theorem exists_at (c : Cell) (h : c ≠ (1, 1)) : ∃ i < 8, at' i = c := by
  have : ∀ c : Cell, c ≠ (1, 1) → ∃ i : Fin 8, at' i = c := by decide
  obtain ⟨i, hi⟩ := this c h
  exact ⟨i, i.2, hi⟩

/-- Four different places. -/
def Good (a b c d : ℕ) : Prop :=
  (a < 8 ∧ b < 8 ∧ c < 8 ∧ d < 8) ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- `p` has white on the places `a` and `b` and black on `c` and `d`. -/
def On (p : Position) (a b c d : ℕ) : Prop :=
  Good a b c d ∧ p.1.1 = {at' a, at' b} ∧ p.1.2 = {at' c, at' d}

theorem On.swapWhite {p : Position} {a b c d : ℕ} (h : On p a b c d) : On p b a c d := by
  obtain ⟨h, h1, h2⟩ := h
  exact ⟨by unfold Good at *; omega, by rw [h1, Finset.pair_comm], h2⟩

theorem On.swapBlack {p : Position} {a b c d : ℕ} (h : On p a b c d) : On p a b d c := by
  obtain ⟨h, h1, h2⟩ := h
  exact ⟨by unfold Good at *; omega, h1, by rw [h2, Finset.pair_comm]⟩

/-- Every position is given by four places. -/
theorem exists_on (p : Position) : ∃ a b c d, On p a b c d := by
  obtain ⟨⟨W, B⟩, ⟨h1, h2⟩, dis, m1, m2⟩ := p
  obtain ⟨x, y, xy, rfl⟩ := Finset.card_eq_two.mp h1
  obtain ⟨z, w, zw, rfl⟩ := Finset.card_eq_two.mp h2
  dsimp only at m1 m2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at m1 m2
  obtain ⟨a, ha, rfl⟩ := exists_at x (Ne.symm m1.1)
  obtain ⟨b, hb, rfl⟩ := exists_at y (Ne.symm m1.2)
  obtain ⟨c, hc, rfl⟩ := exists_at z (Ne.symm m2.1)
  obtain ⟨d, hd, rfl⟩ := exists_at w (Ne.symm m2.2)
  simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, not_or, ne_eq, at_inj, ha, hb, hc, hd] at dis xy zw
  exact ⟨a, b, c, d, ⟨⟨ha, hb, hc, hd⟩, by omega⟩, rfl, rfl⟩

/-- Four different places give a position. -/
theorem on_exists {a b c d : ℕ} (h : Good a b c d) : ∃ p, On p a b c d := by
  obtain ⟨⟨ha, hb, hc, hd⟩, h1, h2, h3, h4, h5, h6⟩ := id h
  refine ⟨⟨({at' a, at' b}, {at' c, at' d}), ⟨?_, ?_⟩, ?_, ?_, ?_⟩, h, rfl, rfl⟩
  · exact Finset.card_pair (by rwa [ne_eq, at_inj ha hb])
  · exact Finset.card_pair (by rwa [ne_eq, at_inj hc hd])
  · simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, not_or, at_inj, ha, hb, hc, hd]
    omega
  · simp [(at_ne_middle ha).symm, (at_ne_middle hb).symm]
  · simp [(at_ne_middle hc).symm, (at_ne_middle hd).symm]

theorem On.unique {p q : Position} {a b c d : ℕ} (hp : On p a b c d) (hq : On q a b c d) : p = q :=
  Subtype.ext (Prod.ext (hp.2.1.trans hq.2.1.symm) (hp.2.2.trans hq.2.2.symm))

/-- A white knight goes from `a` to a neighbouring empty place `e`. -/
theorem On.white {p q : Position} {a b c d e : ℕ} (hp : On p a b c d) (hq : On q e b c d)
    (n : Next a e) : positions.Reachable p q := by
  obtain ⟨⟨⟨ha, hb, hc, hd⟩, h⟩, p1, p2⟩ := hp
  obtain ⟨⟨⟨he, -⟩, h'⟩, q1, q2⟩ := hq
  have ab : at' a ∉ ({at' b} : Finset Cell) := by simp [at_inj, ha, hb]; omega
  have ea : e ≠ a := by unfold Next at n; omega
  refine SimpleGraph.Adj.reachable
    (show Move p q from ⟨at' a, at' e, (jump_at ha he).mpr n, ?_, ?_, .inl ⟨?_, ?_, ?_⟩⟩)
  · simp [p1, at_inj, ha, hb, he]; omega
  · simp [p2, at_inj, hc, hd, he]; omega
  · simp [p1]
  · rw [p1, q1, Finset.erase_insert ab]
  · rw [p2, q2]

/-- A black knight goes from `c` to a neighbouring empty place `e`. -/
theorem On.black {p q : Position} {a b c d e : ℕ} (hp : On p a b c d) (hq : On q a b e d)
    (n : Next c e) : positions.Reachable p q := by
  obtain ⟨⟨⟨ha, hb, hc, hd⟩, h⟩, p1, p2⟩ := hp
  obtain ⟨⟨⟨-, -, he, -⟩, h'⟩, q1, q2⟩ := hq
  have cd : at' c ∉ ({at' d} : Finset Cell) := by simp [at_inj, hc, hd]; omega
  have ec : e ≠ c := by unfold Next at n; omega
  refine SimpleGraph.Adj.reachable
    (show Move p q from ⟨at' c, at' e, (jump_at hc he).mpr n, ?_, ?_, .inr ⟨?_, ?_, ?_⟩⟩)
  · simp [p1, at_inj, ha, hb, he]; omega
  · simp [p2, at_inj, hc, hd, he]; omega
  · simp [p2]
  · rw [p2, q2, Finset.erase_insert cd]
  · rw [p1, q1]

/-! ### The function that no move changes -/

/-- The colours alternate: on the way from the place `0` to the place `7` one meets white, black,
white, black, or black, white, black, white. -/
def Alternate (p : Position) : Prop :=
  ∃ a b c d, On p a b c d ∧ ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b))

/-- Whether they do can be seen from any four places that give the position. -/
theorem On.alternate {p : Position} {a b c d : ℕ} (h : On p a b c d) :
    Alternate p ↔ (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
      (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b) := by
  constructor
  · rintro ⟨a', b', c', d', h', alt⟩
    obtain ⟨⟨⟨ha, hb, hc, hd⟩, g⟩, h1, h2⟩ := h
    obtain ⟨⟨⟨ha', hb', hc', hd'⟩, g'⟩, h1', h2'⟩ := h'
    have w (i : ℕ) (hi : i < 8) : (i = a ∨ i = b) ↔ (i = a' ∨ i = b') := by
      have := congrArg (at' i ∈ ·) (h1.symm.trans h1')
      simpa [at_inj, hi, ha, hb, ha', hb'] using this
    have v (i : ℕ) (hi : i < 8) : (i = c ∨ i = d) ↔ (i = c' ∨ i = d') := by
      have := congrArg (at' i ∈ ·) (h2.symm.trans h2')
      simpa [at_inj, hi, hc, hd, hc', hd'] using this
    have wa := (w a ha).mp (.inl rfl)
    have wb := (w b hb).mp (.inr rfl)
    have vc := (v c hc).mp (.inl rfl)
    have vd := (v d hd).mp (.inr rfl)
    clear w v h1 h2 h1' h2'
    rcases wa with rfl | rfl <;> rcases wb with rfl | rfl <;> rcases vc with rfl | rfl <;>
      rcases vd with rfl | rfl <;> omega
  · intro alt
    rcases le_total a b with ab | ab <;> rcases le_total c d with cd | cd <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, ab, cd] at alt
    · exact ⟨_, _, _, _, h, alt⟩
    · exact ⟨_, _, _, _, h.swapBlack, alt⟩
    · exact ⟨_, _, _, _, h.swapWhite, alt⟩
    · exact ⟨_, _, _, _, h.swapWhite.swapBlack, alt⟩

/-- No move changes this. -/
theorem alternate_move {p q : Position} (m : Move p q) : Alternate p ↔ Alternate q := by
  obtain ⟨a, b, c, d, h⟩ := exists_on p
  -- the case of the first white knight and of the first black one, for all four places
  have white {a b c d : ℕ} (h : On p a b c d) {x : Cell} (jump : Jump (at' a) x)
      (h1 : x ∉ p.1.1) (h2 : x ∉ p.1.2) (e1 : q.1.1 = insert x (p.1.1.erase (at' a)))
      (e2 : q.1.2 = p.1.2) : Alternate p ↔ Alternate q := by
    obtain ⟨e, he, rfl⟩ := exists_at x (by
      rintro rfl; exact Knights.middle.1 _ (jump_symm _ _ jump))
    obtain ⟨⟨⟨ha, hb, hc, hd⟩, g⟩, p1, p2⟩ := id h
    rw [jump_at ha he] at jump
    simp [p1, at_inj, he, ha, hb] at h1
    simp [p2, at_inj, he, hc, hd] at h2
    have ab : at' a ∉ ({at' b} : Finset Cell) := by simp [at_inj, ha, hb]; omega
    have hq : On q e b c d :=
      ⟨⟨⟨he, hb, hc, hd⟩, by omega⟩, by rw [e1, p1, Finset.erase_insert ab], by rw [e2, p2]⟩
    rw [h.alternate, hq.alternate]
    unfold Next at jump
    omega
  have black {a b c d : ℕ} (h : On p a b c d) {x : Cell} (jump : Jump (at' c) x)
      (h1 : x ∉ p.1.1) (h2 : x ∉ p.1.2) (e2 : q.1.2 = insert x (p.1.2.erase (at' c)))
      (e1 : q.1.1 = p.1.1) : Alternate p ↔ Alternate q := by
    obtain ⟨e, he, rfl⟩ := exists_at x (by
      rintro rfl; exact Knights.middle.1 _ (jump_symm _ _ jump))
    obtain ⟨⟨⟨ha, hb, hc, hd⟩, g⟩, p1, p2⟩ := id h
    rw [jump_at hc he] at jump
    simp [p1, at_inj, he, ha, hb] at h1
    simp [p2, at_inj, he, hc, hd] at h2
    have cd : at' c ∉ ({at' d} : Finset Cell) := by simp [at_inj, hc, hd]; omega
    have hq : On q a b e d :=
      ⟨⟨⟨ha, hb, he, hd⟩, by omega⟩, by rw [e1, p1], by rw [e2, p2, Finset.erase_insert cd]⟩
    rw [h.alternate, hq.alternate]
    unfold Next at jump
    omega
  obtain ⟨x, y, jump, h1, h2, ⟨hx, e1, e2⟩ | ⟨hx, e2, e1⟩⟩ := m
  · have : x = at' a ∨ x = at' b := by simpa [h.2.1] using hx
    rcases this with rfl | rfl
    · exact white h jump h1 h2 e1 e2
    · exact white h.swapWhite jump h1 h2 e1 e2
  · have : x = at' c ∨ x = at' d := by simpa [h.2.2] using hx
    rcases this with rfl | rfl
    · exact black h jump h1 h2 e2 e1
    · exact black h.swapBlack jump h1 h2 e2 e1

/-! ### Ways -/

/-- If the places are not `0, 1, 2, 3`, one knight can go to the place before its own. -/
theorem one_free {a b c d : ℕ} (g : Good a b c d) (six : a + b + c + d ≠ 6) :
    (0 < a ∧ a - 1 ≠ b ∧ a - 1 ≠ c ∧ a - 1 ≠ d) ∨
      (0 < b ∧ b - 1 ≠ a ∧ b - 1 ≠ c ∧ b - 1 ≠ d) ∨
      (0 < c ∧ c - 1 ≠ a ∧ c - 1 ≠ b ∧ c - 1 ≠ d) ∨
      (0 < d ∧ d - 1 ≠ a ∧ d - 1 ≠ b ∧ d - 1 ≠ c) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := g
  by_contra no
  simp only [not_or] at no
  obtain ⟨na, nb, nc, nd⟩ := no
  have ha : a = 0 ∨ a = b + 1 ∨ a = c + 1 ∨ a = d + 1 := by omega
  have hb : b = 0 ∨ b = a + 1 ∨ b = c + 1 ∨ b = d + 1 := by omega
  have hc : c = 0 ∨ c = a + 1 ∨ c = b + 1 ∨ c = d + 1 := by omega
  have hd : d = 0 ∨ d = a + 1 ∨ d = b + 1 ∨ d = c + 1 := by omega
  clear na nb nc nd
  rcases ha with h | h | h | h <;> rcases hb with h' | h' | h' | h' <;> omega

/-- By moves towards the place `0` the knights come to stand on `0, 1, 2, 3`. -/
theorem push (n : ℕ) : ∀ (p : Position) (a b c d : ℕ), On p a b c d → a + b + c + d = n →
    ∃ q a' b' c' d', On q a' b' c' d' ∧ a' + b' + c' + d' = 6 ∧ positions.Reachable p q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p a b c d h sum
    have white {a b c d : ℕ} (h : On p a b c d) (sum : a + b + c + d = n)
        (free : 0 < a ∧ a - 1 ≠ b ∧ a - 1 ≠ c ∧ a - 1 ≠ d) :
        ∃ q a' b' c' d', On q a' b' c' d' ∧ a' + b' + c' + d' = 6 ∧
          positions.Reachable p q := by
      have g := h.1
      obtain ⟨r, hr⟩ := on_exists (show Good (a - 1) b c d by unfold Good at *; omega)
      obtain ⟨q, a', b', c', d', h1, h2, h3⟩ := ih _ (by omega) r _ _ _ _ hr rfl
      exact ⟨q, a', b', c', d', h1, h2, (h.white hr (by unfold Next; omega)).trans h3⟩
    have black {a b c d : ℕ} (h : On p a b c d) (sum : a + b + c + d = n)
        (free : 0 < c ∧ c - 1 ≠ a ∧ c - 1 ≠ b ∧ c - 1 ≠ d) :
        ∃ q a' b' c' d', On q a' b' c' d' ∧ a' + b' + c' + d' = 6 ∧
          positions.Reachable p q := by
      have g := h.1
      obtain ⟨r, hr⟩ := on_exists (show Good a b (c - 1) d by unfold Good at *; omega)
      obtain ⟨q, a', b', c', d', h1, h2, h3⟩ := ih _ (by omega) r _ _ _ _ hr rfl
      exact ⟨q, a', b', c', d', h1, h2, (h.black hr (by unfold Next; omega)).trans h3⟩
    by_cases six : a + b + c + d = 6
    · exact ⟨p, a, b, c, d, h, six, .refl _⟩
    · have g := h.1
      rcases one_free g six with f | f | f | f
      · exact white h sum f
      · exact white h.swapWhite (by omega) f
      · exact black h sum f
      · exact black h.swapBlack (by omega) f

instance (a b c d : ℕ) : Decidable (Good a b c d) := by unfold Good; infer_instance

/-- From white on `a, b` and black on `c, d` one can go to white on `a', b'` and black on `c', d'`. -/
def Way (a b c d a' b' c' d' : ℕ) : Prop :=
  ∀ p q, On p a b c d → On q a' b' c' d' → positions.Reachable p q

/-- One way after another. -/
theorem Way.trans {a b c d a' b' c' d' a'' b'' c'' d'' : ℕ} (h : Way a b c d a' b' c' d')
    (k : Way a' b' c' d' a'' b'' c'' d'') (g : Good a' b' c' d') : Way a b c d a'' b'' c'' d'' := by
  intro p q hp hq
  obtain ⟨r, hr⟩ := on_exists g
  exact (h p r hp hr).trans (k r q hr hq)

theorem Way.back {a b c d a' b' c' d' : ℕ} (h : Way a b c d a' b' c' d') :
    Way a' b' c' d' a b c d := fun p q hp hq => (h q p hq hp).symm

/-- One move of the first white knight. -/
theorem way1 {a b c d : ℕ} (e : ℕ) (n : Next a e) : Way a b c d e b c d :=
  fun _ _ hp hq => hp.white hq n

/-- One move of the second white knight. -/
theorem way2 {a b c d : ℕ} (e : ℕ) (n : Next b e) : Way a b c d a e c d :=
  fun _ _ hp hq => hp.swapWhite.white hq.swapWhite n

/-- One move of the first black knight. -/
theorem way3 {a b c d : ℕ} (e : ℕ) (n : Next c e) : Way a b c d a b e d :=
  fun _ _ hp hq => hp.black hq n

/-- One move of the second black knight. -/
theorem way4 {a b c d : ℕ} (e : ℕ) (n : Next d e) : Way a b c d a b c e :=
  fun _ _ hp hq => hp.swapBlack.black hq.swapBlack n

/-- The white knight on `7` goes to `3`, if the others stand on `0, 1, 2`. -/
theorem down1 {b c d : ℕ} (g6 : Good 6 b c d) (g5 : Good 5 b c d) (g4 : Good 4 b c d) :
    Way 7 b c d 3 b c d :=
  (((way1 6 (by decide)).trans (way1 5 (by decide)) g6).trans (way1 4 (by decide)) g5).trans
    (way1 3 (by decide)) g4

/-- The same for a black knight. -/
theorem down3 {a b d : ℕ} (g6 : Good a b 6 d) (g5 : Good a b 5 d) (g4 : Good a b 4 d) :
    Way a b 7 d a b 3 d :=
  (((way3 6 (by decide)).trans (way3 5 (by decide)) g6).trans (way3 4 (by decide)) g5).trans
    (way3 3 (by decide)) g4

/-- White, white, black, black becomes white, black, black, white. -/
theorem turn1 : Way 0 1 2 3 3 0 1 2 :=
  ((((way1 7 (by decide)).trans (way2 0 (by decide)) (by decide)).trans
    (way3 1 (by decide)) (by decide)).trans (way4 2 (by decide)) (by decide)).trans
    (down1 (by decide) (by decide) (by decide)) (by decide)

/-- White, black, black, white becomes black, black, white, white. -/
theorem turn2 : Way 0 3 1 2 3 2 0 1 :=
  ((((way1 7 (by decide)).trans (way3 0 (by decide)) (by decide)).trans
    (way4 1 (by decide)) (by decide)).trans (way2 2 (by decide)) (by decide)).trans
    (down1 (by decide) (by decide) (by decide)) (by decide)

/-- Black, black, white, white becomes black, white, white, black. -/
theorem turn3 : Way 2 3 0 1 1 2 3 0 :=
  ((((way3 7 (by decide)).trans (way4 0 (by decide)) (by decide)).trans
    (way1 1 (by decide)) (by decide)).trans (way2 2 (by decide)) (by decide)).trans
    (down3 (by decide) (by decide) (by decide)) (by decide)

/-- White, black, white, black becomes black, white, black, white. -/
theorem turn4 : Way 0 2 1 3 3 1 0 2 :=
  ((((way1 7 (by decide)).trans (way3 0 (by decide)) (by decide)).trans
    (way2 1 (by decide)) (by decide)).trans (way4 2 (by decide)) (by decide)).trans
    (down1 (by decide) (by decide) (by decide)) (by decide)

/-- Every position is connected with white, black, white, black on `0, 1, 2, 3` if its colours
alternate, and with white, white, black, black if they do not. -/
theorem normal (p : Position) :
    (Alternate p → ∀ z, On z 0 2 1 3 → positions.Reachable p z) ∧
      (¬Alternate p → ∀ z, On z 0 1 2 3 → positions.Reachable p z) := by
  obtain ⟨a₀, b₀, c₀, d₀, h₀⟩ := exists_on p
  obtain ⟨q, a, b, c, d, h, six, way⟩ := push _ p _ _ _ _ h₀ rfl
  have same : Alternate p ↔ Alternate q := by
    obtain ⟨w⟩ := way
    exact iff_of_eq (Connected.along Alternate (fun _ _ m => propext (alternate_move m)) w)
  rw [same]
  -- put the two white places and the two black ones in order
  obtain ⟨a, b, c, d, h, six, ab, cd⟩ :
      ∃ a b c d, On q a b c d ∧ a + b + c + d = 6 ∧ a < b ∧ c < d := by
    have g := h.1
    unfold Good at g
    rcases lt_or_gt_of_ne g.2.1 with ab | ab <;> rcases lt_or_gt_of_ne g.2.2.2.2.2.2 with cd | cd
    · exact ⟨_, _, _, _, h, six, ab, cd⟩
    · exact ⟨_, _, _, _, h.swapBlack, by omega, ab, cd⟩
    · exact ⟨_, _, _, _, h.swapWhite, by omega, ab, cd⟩
    · exact ⟨_, _, _, _, h.swapWhite.swapBlack, by omega, ab, cd⟩
  have g := h.1
  have cases : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 0 ∧ b = 3 ∧ c = 1 ∧ d = 2) ∨
      (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 0 ∧ d = 3) ∨
      (a = 0 ∧ b = 2 ∧ c = 1 ∧ d = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 0 ∧ d = 2) := by
    unfold Good at g
    have : b ≤ 3 := by omega
    have : d ≤ 3 := by omega
    interval_cases b <;> interval_cases d <;> omega
  have join {z : Position} (w : positions.Reachable q z) : positions.Reachable p z := way.trans w
  rcases cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨fun k => absurd (h.alternate.mp k) (by decide), fun _ z hz => join (h.unique hz ▸ .refl _)⟩
  · refine ⟨fun k => absurd (h.alternate.mp k) (by decide), fun _ z hz => join ?_⟩
    exact turn1.back _ _ h.swapWhite hz
  · refine ⟨fun k => absurd (h.alternate.mp k) (by decide), fun _ z hz => join ?_⟩
    obtain ⟨r, hr⟩ := on_exists (show Good 0 3 1 2 by decide)
    exact (turn2.back _ _ h.swapWhite hr).trans (turn1.back _ _ hr.swapWhite hz)
  · refine ⟨fun k => absurd (h.alternate.mp k) (by decide), fun _ z hz => join ?_⟩
    obtain ⟨r, hr⟩ := on_exists (show Good 0 3 1 2 by decide)
    obtain ⟨s, hs⟩ := on_exists (show Good 2 3 0 1 by decide)
    exact (turn3.back _ _ h.swapBlack hs).trans
      ((turn2.back _ _ hs.swapWhite hr).trans (turn1.back _ _ hr.swapWhite hz))
  · exact ⟨fun _ z hz => join (h.unique hz ▸ .refl _),
      fun k => absurd (h.alternate.mpr (by decide)) k⟩
  · refine ⟨fun _ z hz => join ?_, fun k => absurd (h.alternate.mpr (by decide)) k⟩
    exact turn4.back _ _ h.swapWhite hz

/-- Two positions are connected exactly if the colours alternate in both or in neither. -/
theorem reachable_iff (p q : Position) :
    positions.Reachable p q ↔ (Alternate p ↔ Alternate q) := by
  constructor
  · rintro ⟨w⟩
    exact iff_of_eq (Connected.along Alternate (fun _ _ m => propext (alternate_move m)) w)
  · intro same
    by_cases h : Alternate p
    · obtain ⟨z, hz⟩ := on_exists (show Good 0 2 1 3 by decide)
      exact ((normal p).1 h z hz).trans ((normal q).1 (same.mp h) z hz).symm
    · obtain ⟨z, hz⟩ := on_exists (show Good 0 1 2 3 by decide)
      exact ((normal p).2 h z hz).trans ((normal q).2 (fun k => h (same.mpr k)) z hz).symm

theorem start_not : ¬Alternate start :=
  fun h => absurd ((show On start 0 6 2 4 by unfold On; decide).alternate.mp h) (by decide)

theorem exchanged_not : ¬Alternate exchanged :=
  fun h => absurd ((show On exchanged 2 4 0 6 by unfold On; decide).alternate.mp h) (by decide)

theorem crossed_alternate : Alternate crossed :=
  (show On crossed 0 4 2 6 by unfold On; decide).alternate.mpr (by decide)

/-- The claim `m1`. -/
theorem certificate :
    -- the numbers of the cells in the three positions that the claim names
    ((start.1.1.image number = {1, 3} ∧ start.1.2.image number = {7, 9}) ∧
      (exchanged.1.1.image number = {7, 9} ∧ exchanged.1.2.image number = {1, 3}) ∧
      (crossed.1.1.image number = {1, 9} ∧ crossed.1.2.image number = {3, 7}) ∧
      number (1, 1) = 5) ∧
    -- there are `420` positions
    Nat.card Position = 420 ∧
    -- two are neighbours if one move leads from one to the other
    (∀ p q, positions.Adj p q ↔ Move p q) ∧
    -- the graph has exactly two components
    Nat.card positions.ConnectedComponent = 2 ∧
    -- the beginning is connected with the exchanged position, and not with the crossed one
    positions.Reachable start exchanged ∧
    ¬positions.Reachable start crossed ∧
    -- no move changes whether the colours alternate, and this settles which positions are connected
    (∀ p q, positions.Adj p q → (Alternate p ↔ Alternate q)) ∧
    (∀ p q, positions.Reachable p q ↔ (Alternate p ↔ Alternate q)) := by
  have apart : ¬positions.Reachable start crossed := fun h =>
    start_not (((reachable_iff _ _).mp h).mpr crossed_alternate)
  refine ⟨by decide, card_positions, fun _ _ => Iff.rfl, ?_,
    (reachable_iff _ _).mpr (iff_of_false start_not exchanged_not), apart,
    fun _ _ => alternate_move, reachable_iff⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨positions.connectedComponentMk start, positions.connectedComponentMk crossed,
    fun h => apart (SimpleGraph.ConnectedComponent.exact h), Set.eq_univ_of_forall fun c => ?_⟩
  induction c using SimpleGraph.ConnectedComponent.ind with | _ p
  by_cases h : Alternate p
  · exact .inr (SimpleGraph.ConnectedComponent.sound
      ((reachable_iff _ _).mpr (iff_of_true h crossed_alternate)))
  · exact .inl (SimpleGraph.ConnectedComponent.sound
      ((reachable_iff _ _).mpr (iff_of_false h start_not)))

end Arche.Developments.EveryPoint.Claim1
