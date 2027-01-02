import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic

/-!
# From large squares to the whole plane

A cell of the infinite squared paper is a pair of integers: its column and its row. A tile is given
by the colours of its four edges.
-/

namespace Arche.Lessons.Next.N4Finite.Tiles

open Set

/-- A tile: the colours of its four edges. -/
@[ext] structure Tile (C : Type*) where
  left : C
  right : C
  bottom : C
  top : C

/-- The cells of the infinite squared paper. -/
abbrev Cell := ℤ × ℤ

/-- The cell to the right of `c`. -/
def rightOf (c : Cell) : Cell := (c.1 + 1, c.2)

/-- The cell above `c`. -/
def above (c : Cell) : Cell := (c.1, c.2 + 1)

variable {C : Type*}

/-- `f` is a tiling of the set `S` of cells by tiles from `T`: two cells of `S` with a common edge
show the same colour on this edge. -/
def IsTiling (T : Set (Tile C)) (S : Set Cell) (f : S → T) : Prop :=
  (∀ c d : S, d.1 = rightOf c.1 → (f c).1.right = (f d).1.left) ∧
  (∀ c d : S, d.1 = above c.1 → (f c).1.top = (f d).1.bottom)

/-- The square of `n × n` cells whose lower left cell is `a`. -/
def square (a : Cell) (n : ℕ) : Set Cell :=
  {c | (a.1 ≤ c.1 ∧ c.1 < a.1 + n) ∧ (a.2 ≤ c.2 ∧ c.2 < a.2 + n)}

/-- A tiling of a square can be moved to any other place. -/
theorem move {T : Set (Tile C)} {a : Cell} {n : ℕ} (h : ∃ f, IsTiling T (square a n) f) (b : Cell) :
    ∃ f, IsTiling T (square b n) f := by
  obtain ⟨f, hr, ht⟩ := h
  have mem (c : square b n) : (c.1.1 + (a.1 - b.1), c.1.2 + (a.2 - b.2)) ∈ square a n := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := c.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith
  refine ⟨fun c => f ⟨_, mem c⟩, fun c d e => hr _ _ ?_, fun c d e => ht _ _ ?_⟩
  · simp only [e, rightOf]; ext <;> dsimp only; ring
  · simp only [e, above]; ext <;> dsimp only; ring

/-- The edges between two cells: `(c, false)` is the right edge of `c`, and `(c, true)` is its top
edge. -/
abbrev Edge := Cell × Bool

/-- The other cell beside an edge. -/
def Edge.other : Edge → Cell
  | (c, false) => rightOf c
  | (c, true) => above c

/-- The set `X_e` of all arrangements that show the same colour on both sides of the edge `e`. -/
def agree (T : Set (Tile C)) : Edge → Set (Cell → T)
  | (c, false) => {f | (f c).1.right = (f (rightOf c)).1.left}
  | (c, true) => {f | (f c).1.top = (f (above c)).1.bottom}

/-- An arrangement that lies in all `X_e` is a tiling of the plane, and conversely. -/
theorem tiling_iff (T : Set (Tile C)) (f : Cell → T) :
    IsTiling T univ (fun c => f c.1) ↔ ∀ e, f ∈ agree T e := by
  constructor
  · rintro ⟨hr, ht⟩ ⟨c, _ | _⟩
    · exact hr ⟨c, trivial⟩ ⟨rightOf c, trivial⟩ rfl
    · exact ht ⟨c, trivial⟩ ⟨above c, trivial⟩ rfl
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨c, _⟩ ⟨d, _⟩ (rfl : d = _)
      exact h (c, false)
    · rintro ⟨c, _⟩ ⟨d, _⟩ (rfl : d = _)
      exact h (c, true)

/-- Step 1. The space of all arrangements is compact, and each `X_e` is closed (and open). Each cell
carries the finite discrete space `T`. -/
theorem step1 (T : Set (Tile C)) (hT : T.Finite) [TopologicalSpace T] [DiscreteTopology T] :
    CompactSpace (Cell → T) ∧ ∀ e, IsClosed (agree T e) ∧ IsOpen (agree T e) := by
  have : Finite T := hT
  refine ⟨Pi.compactSpace, fun e => ?_⟩
  -- Membership depends only on the two cells beside the edge.
  have two (c d : Cell) (W : Set (T × T)) : IsClosed {f : Cell → T | (f c, f d) ∈ W} ∧
      IsOpen {f : Cell → T | (f c, f d) ∈ W} := by
    have cont : Continuous fun f : Cell → T => (f c, f d) := by fun_prop
    exact ⟨(isClosed_discrete W).preimage cont, (isOpen_discrete W).preimage cont⟩
  obtain ⟨c, _ | _⟩ := e
  · exact two c (rightOf c) {p | p.1.1.right = p.2.1.left}
  · exact two c (above c) {p | p.1.1.top = p.2.1.bottom}

/-- Finitely many edges lie in one square: all cells beside them do. -/
theorem in_a_square (s : Finset Edge) :
    ∃ (a : Cell) (n : ℕ), 1 ≤ n ∧ ∀ e ∈ s, e.1 ∈ square a n ∧ e.other ∈ square a n := by
  let m : ℕ := ∑ e ∈ s, (e.1.1.natAbs + e.1.2.natAbs)
  refine ⟨(-m, -m), 2 * m + 2, by omega, fun e he => ?_⟩
  have hm : e.1.1.natAbs + e.1.2.natAbs ≤ m :=
    Finset.single_le_sum (f := fun e : Edge => e.1.1.natAbs + e.1.2.natAbs)
      (fun _ _ => Nat.zero_le _) he
  obtain ⟨⟨x, y⟩, _ | _⟩ := e <;>
    simp only [square, Edge.other, rightOf, above, mem_ofPred_eq] at hm ⊢ <;> push_cast <;> omega

/-- Step 2. If all squares can be tiled by the finite set `T`, then the plane can. -/
theorem step2 (T : Set (Tile C)) (hT : T.Finite)
    (h : ∀ n : ℕ, 1 ≤ n → ∃ a, ∃ f, IsTiling T (square a n) f) :
    ∃ f, IsTiling T univ f := by
  classical
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨compact, closed⟩ := step1 T hT
  -- There is at least one tile, because a square with one cell can be tiled.
  obtain ⟨t₀⟩ : Nonempty T := by
    obtain ⟨a, f, -⟩ := h 1 le_rfl
    exact ⟨f ⟨a, by simp [square]⟩⟩
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty (t := agree T) (fun e => (closed e).1) (by
    intro s
    obtain ⟨a, n, hn, hs⟩ := in_a_square s
    obtain ⟨b, hb⟩ := h n hn
    obtain ⟨g, hr, ht⟩ := move hb a
    -- Tile this square, and put any tiles into the other cells.
    refine ⟨fun c => if hc : c ∈ square a n then g ⟨c, hc⟩ else t₀, mem_iInter₂.mpr ?_⟩
    rintro ⟨c, _ | _⟩ he
    · obtain ⟨h1, h2⟩ := hs _ he
      simp only [Edge.other] at h1 h2
      simp only [agree, mem_ofPred_eq, h1, h2, dite_true]
      exact hr _ _ rfl
    · obtain ⟨h1, h2⟩ := hs _ he
      simp only [Edge.other] at h1 h2
      simp only [agree, mem_ofPred_eq, h1, h2, dite_true]
      exact ht _ _ rfl)
  exact ⟨_, (tiling_iff T f).mpr (mem_iInter.mp hf)⟩

/-- The tiles of (b): `t n` has the colour `n` on the left, `n + 1` on the right and the fixed
colour `0` on the other two edges. -/
def t (n : ℕ) : Tile ℕ := ⟨n, n + 1, 0, 0⟩

/-- Step 3, the squares: put `t 0, t 1, …, t (n - 1)` from left to right into each row. -/
theorem step3_squares (a : Cell) (n : ℕ) : ∃ f, IsTiling (range t) (square a n) f := by
  refine ⟨fun c => ⟨t (c.1.1 - a.1).toNat, mem_range_self _⟩, fun c d e => ?_, fun _ _ _ => rfl⟩
  have h1 : a.1 ≤ c.1.1 := c.2.1.1
  simp only [t, e, rightOf]
  omega

/-- Step 3, the plane: from `t n` one comes to `t 0` after `n` steps to the left, and `t 0` has no
left neighbour. -/
theorem step3_plane : ¬ ∃ f, IsTiling (range t) univ f := by
  rintro ⟨f, hr, -⟩
  have none (n : ℕ) : ∀ c : Cell, (f ⟨c, trivial⟩).1 ≠ t n := by
    induction n with
    | zero =>
      intro c hc
      obtain ⟨k, hk⟩ := (f ⟨(c.1 - 1, c.2), trivial⟩).2
      have := hr ⟨(c.1 - 1, c.2), trivial⟩ ⟨c, trivial⟩ (by simp [rightOf])
      rw [hc, ← hk] at this
      exact Nat.succ_ne_zero k this
    | succ n ih =>
      intro c hc
      obtain ⟨k, hk⟩ := (f ⟨(c.1 - 1, c.2), trivial⟩).2
      have := hr ⟨(c.1 - 1, c.2), trivial⟩ ⟨c, trivial⟩ (by simp [rightOf])
      rw [hc, ← hk] at this
      have hkn : k = n := Nat.succ_injective this
      exact ih _ (by rw [← hk, hkn])
  obtain ⟨n, hn⟩ := (f ⟨(0, 0), trivial⟩).2
  exact none n _ hn.symm

/-- The two tiles of step 4. -/
def one : Tile ℕ := ⟨1, 1, 1, 1⟩
/-- The tile with the colour `2` on the left and `3` on the other three edges. -/
def two : Tile ℕ := ⟨2, 3, 3, 3⟩

/-- Step 4, the first tile alone tiles any set of cells. -/
theorem step4_all (S : Set Cell) : ∃ f, IsTiling {one, two} S f :=
  ⟨fun _ => ⟨one, Or.inl rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Step 4, the second tile fills a square of one cell, and this tiling has no continuation. -/
theorem step4_stuck (a : Cell) : ∃ f, IsTiling {one, two} (square a 1) f ∧
    ¬ ∃ g, IsTiling {one, two} univ g ∧ ∀ c : square a 1, g ⟨c.1, trivial⟩ = f c := by
  refine ⟨fun _ => ⟨two, Or.inr rfl⟩, ⟨fun c d e => ?_, fun c d e => ?_⟩, ?_⟩
  · -- Two cells of the square are never neighbours.
    have h1 := c.2.1; have h2 := d.2.1
    simp only [e, rightOf, Nat.cast_one] at h1 h2
    omega
  · have h1 := c.2.2; have h2 := d.2.2
    simp only [e, above, Nat.cast_one] at h1 h2
    omega
  · rintro ⟨g, ⟨hr, -⟩, hg⟩
    have ha := hg ⟨a, by simp [square]⟩
    have := hr ⟨(a.1 - 1, a.2), trivial⟩ ⟨a, trivial⟩ (by simp [rightOf])
    rw [ha] at this
    -- No tile has the colour `2` on the right edge.
    rcases (g ⟨(a.1 - 1, a.2), trivial⟩).2 with h | h <;> rw [h] at this <;>
      simp [one, two] at this

/-- `x.top.finite.tiles.solution`.
(a) If `T` is finite and for every `n ≥ 1` some square of `n × n` cells can be tiled, then the plane
can be tiled.
(b) The tiles `t 0, t 1, …` form an infinite set that tiles every square and not the plane.
(c) There is a finite `T` that tiles every square (so also the plane) and a tiling of a square that
is not a part of any tiling of the plane. -/
theorem solution :
    (∀ (C : Type*) (T : Set (Tile C)), T.Finite →
      (∀ n : ℕ, 1 ≤ n → ∃ a, ∃ f, IsTiling T (square a n) f) → ∃ f, IsTiling T univ f) ∧
    ((range t).Infinite ∧ (∀ a n, ∃ f, IsTiling (range t) (square a n) f) ∧
      ¬ ∃ f, IsTiling (range t) univ f) ∧
    (∃ T : Set (Tile ℕ), T.Finite ∧ (∀ a n, ∃ f, IsTiling T (square a n) f) ∧
      (∃ f, IsTiling T univ f) ∧
      ∃ (a : Cell) (n : ℕ) (f : square a n → T), 1 ≤ n ∧ IsTiling T (square a n) f ∧
        ¬ ∃ g, IsTiling T univ g ∧ ∀ c : square a n, g ⟨c.1, trivial⟩ = f c) := by
  refine ⟨fun C T hT h => step2 T hT h, ⟨infinite_range_of_injective ?_, step3_squares,
    step3_plane⟩, {one, two}, toFinite _, fun a n => step4_all _, step4_all _, (0, 0), 1, ?_⟩
  · intro m n h
    exact congrArg Tile.left h
  · obtain ⟨f, hf, hno⟩ := step4_stuck (0, 0)
    exact ⟨f, le_rfl, hf, hno⟩

end Arche.Lessons.Next.N4Finite.Tiles
