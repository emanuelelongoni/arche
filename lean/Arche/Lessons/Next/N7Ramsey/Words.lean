import Arche.Lessons.Ramsey.HalesJewett
import Arche.Lessons.Ramsey.Pigeonhole
import Arche.Lessons.Games.Zermelo

/-! Words with two letters, finite shapes in a grid, and noughts and crosses. A line is a word in
the letters and a star, `Combinatorics.Line`; at least one place has the star `none`. -/

namespace Arche.Lessons.Next.N7Ramsey.Words
open Finset Combinatorics

/-! ## Words with two letters -/

/-- The word with `n - i` letters `1` and then `i` letters `2`; the letters are `0` and `1` here. -/
def stair (n i : ℕ) (t : Fin n) : Fin 2 := if t.val < n - i then 0 else 1

/-- Two words of the staircase form a line. The star stands where they differ. -/
lemma stair_line {n i j : ℕ} (ij : i < j) (hj : j ≤ n) :
    ∃ L : Line (Fin 2) (Fin n), L 0 = stair n i ∧ L 1 = stair n j := by
  let L : Line (Fin 2) (Fin n) :=
    { idxFun := fun t => if t.val < n - j then some 0 else if t.val < n - i then none else some 1
      proper := ⟨⟨n - j, by omega⟩, by simp; omega⟩ }
  refine ⟨L, funext fun t => ?_, funext fun t => ?_⟩ <;>
  · simp only [Line.coe_apply, L, stair]
    split_ifs <;> first | rfl | omega

/-- **comb.disorder.two-letters.proof.** -/
theorem two_letters (n c : ℕ) (_hn : 1 ≤ n) (hc : 1 ≤ c) :
    (∀ χ : (Fin n → Fin 2) → Fin c, ∃ L : Line (Fin 2) (Fin n), χ (L 0) = χ (L 1)) ↔ c ≤ n := by
  constructor
  · -- Step 2, by contraposition: colour a word by the number of its letters 2
    intro all
    by_contra! lt
    let twos (w : Fin n → Fin 2) : Finset (Fin n) := univ.filter fun t => w t = 1
    have mem (w t) : t ∈ twos w ↔ w t = 1 := by simp [twos]
    have cap (w) : (twos w).card < c := by
      have := card_le_univ (twos w)
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨L, e⟩ := all fun w => ⟨(twos w).card, cap w⟩
    obtain ⟨s, hs⟩ := L.proper
    apply (card_lt_card (show twos (L 0) ⊂ twos (L 1) from ?_)).ne (congrArg Fin.val e)
    refine (ssubset_iff_of_subset fun t ht => ?_).mpr ⟨s, ?_, ?_⟩
    · rw [mem, Line.coe_apply] at ht ⊢
      cases h : L.idxFun t with
      | none => rfl
      | some b => rw [h] at ht; exact ht
    · rw [mem, Line.apply_none _ _ _ hs]
    · rw [mem, Line.apply_none _ _ _ hs]
      decide
  · -- Step 1
    intro le χ
    obtain ⟨b, T, big, h⟩ := (Ramsey.Pigeonhole.pigeonhole (α := Fin (n + 1))).1 1 c hc
      (fun i => χ (stair n i)) ⟨univ, by simp; omega⟩
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp big
    wlog l : u < v generalizing u v
    · exact this v hv u hu ne.symm (lt_of_le_of_ne (not_lt.mp l) ne.symm)
    obtain ⟨L, e, f⟩ := stair_line (n := n) (Fin.lt_def.mp l) (by omega)
    exact ⟨L, by rw [e, f]; exact (h u hu).trans (h v hv).symm⟩

/-! ## Every finite shape -/

/-- Step 1: the sum of the points that a word names, along a line. -/
lemma sum_line {m k : ℕ} {J : Type} [Fintype J] (s : Fin k → Fin m → ℤ) (L : Line (Fin k) J)
    (j : Fin k) : ∑ t, s (L j t) =
      (∑ t ∈ univ.filter (fun t => L.idxFun t ≠ none), (L.idxFun t).elim 0 s) +
        (univ.filter fun t => L.idxFun t = none).card • s j := by
  rw [← sum_filter_not_add_sum_filter univ (fun t => L.idxFun t = none)]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp ht).2
    rw [Line.apply_some hl, hl]
    rfl
  · rw [← sum_const]
    exact sum_congr rfl fun t ht => by rw [Line.apply_none _ _ _ (mem_filter.mp ht).2]

/-- Step 1. -/
lemma gallai {C : Type} [Finite C] {m : ℕ} (χ : (Fin m → ℤ) → C) (S : Finset (Fin m → ℤ))
    (hS : S.Nonempty) : ∃ (a : Fin m → ℤ) (d : ℕ), 1 ≤ d ∧ ∃ c, ∀ s ∈ S, χ (a + d • s) = c := by
  let := Fintype.ofFinite C
  let e := S.equivFin.symm
  obtain ⟨J, ⟨inst⟩, H⟩ := Ramsey.HalesJewett.halesJewett S.card (card_pos.mpr hS) C
  obtain ⟨L, c, mono⟩ := H fun w => χ (∑ t, (e (w t)).val)
  obtain ⟨star, hs⟩ := L.proper
  refine ⟨∑ t ∈ univ.filter (fun t => L.idxFun t ≠ none),
    (L.idxFun t).elim 0 (fun j => (e j).val),
    (univ.filter fun t => L.idxFun t = none).card, card_pos.mpr ⟨star, by simp [hs]⟩, c,
    fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨s, hs⟩
  have h := mono j
  dsimp only at h
  rw [sum_line (fun j => (e j).val) L j, hj] at h
  exact h

/-- **comb.disorder.shapes.proof.** The theorem of Gallai and its case of a square. -/
theorem shapes {C : Type} [Finite C] :
    (∀ m : ℕ, 1 ≤ m → ∀ (χ : (Fin m → ℤ) → C) (S : Finset (Fin m → ℤ)), S.Nonempty →
      ∃ (a : Fin m → ℤ) (d : ℕ), 1 ≤ d ∧ ∃ c, ∀ s ∈ S, χ (a + d • s) = c) ∧
    ∀ χ : ℤ × ℤ → C, ∃ (x y d : ℤ), 1 ≤ d ∧ χ (x, y) = χ (x + d, y) ∧
      χ (x, y) = χ (x, y + d) ∧ χ (x, y) = χ (x + d, y + d) := by
  refine ⟨fun m _ χ S hS => gallai χ S hS, fun χ => ?_⟩
  -- Step 2
  obtain ⟨a, d, hd, c, h⟩ := gallai (fun p : Fin 2 → ℤ => χ (p 0, p 1))
    {![0, 0], ![1, 0], ![0, 1], ![1, 1]} ⟨_, mem_insert_self _ _⟩
  have h00 := h ![0, 0] (by simp)
  have h10 := h ![1, 0] (by simp)
  have h01 := h ![0, 1] (by simp)
  have h11 := h ![1, 1] (by simp)
  simp at h00 h10 h01 h11
  exact ⟨a 0, a 1, d, by exact_mod_cast hd, h00.trans h10.symm, h00.trans h01.symm,
    h00.trans h11.symm⟩

/-! ## Noughts and crosses

A board gives each cell a sign or none. `true` is the first player and `false` the second. -/

section Game
variable {k n : ℕ}

abbrev Board (k n : ℕ) := (Fin n → Fin k) → Option Bool

/-- The player `p` has filled a line with their own signs. -/
def Filled (p : Bool) (B : Board k n) : Prop :=
  ∃ L : Line (Fin k) (Fin n), ∀ j, B (L j) = some p

/-- The player `a` puts a sign into an empty cell, if nobody has filled a line yet. -/
def Move (a : Bool) (C B : Board k n) : Prop :=
  (∀ p, ¬ Filled p B) ∧ ∃ x, B x = none ∧ C = Function.update B x (some a)

/-- The number of empty cells becomes smaller. -/
lemma ends : WellFounded fun C B : Board k n => ∃ a, Move a C B := by
  apply Subrelation.wf _ (measure fun B : Board k n => (univ.filter fun x => B x = none).card).wf
  rintro C B ⟨a, -, x, hx, rfl⟩
  apply card_lt_card
  refine (ssubset_iff_of_subset fun y hy => ?_).mpr ⟨x, by simp [hx], by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  by_cases e : y = x
  · simp [e] at hy
  · rwa [Function.update_of_ne e] at hy

open scoped Classical in
/-- The game. The value `true` of `final` says that the first player has filled a line, so a draw
would not count as a win of the first player. -/
noncomputable def game (k n : ℕ) : Games.Zermelo.Game (Board k n) where
  move := Move
  ends := ends
  final _ B := decide (Filled true B)

/-- On a full board there is a line with only one sign. -/
def NoDraw (k n : ℕ) : Prop :=
  ∀ B : Board k n, (∀ x, B x ≠ none) → ∃ p, Filled p B

/-- Step 2. -/
lemma no_draw (hk : 0 < k) : ∃ n, NoDraw k n := by
  obtain ⟨J, ⟨inst⟩, H⟩ := Ramsey.HalesJewett.halesJewett k hk Bool
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun B full => ?_⟩
  obtain ⟨L, c, h⟩ := H fun w => (B (w ∘ e.symm)).getD true
  obtain ⟨s, hs⟩ := L.proper
  refine ⟨c, ⟨L.idxFun ∘ e.symm, e s, by simp [hs]⟩, fun j => ?_⟩
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (full (L j ∘ e.symm))
  have := h j
  dsimp only at this
  rw [hb] at this
  exact hb.trans (congrArg some this)

/-- The board without the sign in `f`, with the signs exchanged: the position that the strategy
of the second player knows. -/
def known (B : Board k n) (f : Fin n → Fin k) : Board k n :=
  fun x => if x = f then none else (B x).map not

lemma known_put {B : Board k n} {f x} (ne : x ≠ f) (a : Bool) :
    known (Function.update B x (some a)) f = Function.update (known B f) x (some !a) := by
  funext y
  by_cases h : y = x
  · subst h; simp [known, ne]
  · rw [Function.update_of_ne h]
    simp only [known, Function.update_of_ne h]

lemma known_new {B : Board k n} {f g} (hf : B f = some true) (hg : B g = none) :
    known (Function.update B g (some true)) g = Function.update (known B f) f (some false) := by
  have ne : g ≠ f := by rintro rfl; simp [hf] at hg
  funext y
  by_cases h : y = g
  · subst h; simp [known, ne, hg]
  · by_cases e : y = f
    · subst e; simp [known, h, hf]
    · simp [known, h, e]

/-- A line of the second player is a line in the known position. -/
lemma filled_known {B : Board k n} {f} (hf : B f = some true) (h : Filled false B) :
    Filled true (known B f) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun j => ?_⟩
  have ne : L j ≠ f := by intro e; have := hL j; rw [e, hf] at this; simp at this
  simp [known, ne, hL j]

/-- A line of the strategy is a line of the first player: the additional sign does no harm. -/
lemma filled_back {B : Board k n} {f} (p : Bool) (h : Filled p (known B f)) : Filled (!p) B := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun j => ?_⟩
  have h := hL j
  unfold known at h
  split_ifs at h
  obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.mp h
  rw [hb, ← e, Bool.not_not]

/-- Step 3: from a winning strategy of the second player the first player gets one. -/
lemma steal (hk : 0 < k) (nd : NoDraw k n)
    (h : Games.Zermelo.Wins (game k n) false true (fun _ => none)) :
    Games.Zermelo.Wins (game k n) true true (fun _ => none) := by
  classical
  obtain ⟨R, s, start, closed⟩ := h
  -- `Good b B f`: `f` can be the forgotten sign when `b` is to move
  let Good (b : Bool) (B : Board k n) (f : Fin n → Fin k) : Prop :=
    B f = some true ∧ R (!b) (known B f)
  let Region (b : Bool) (B : Board k n) : Prop :=
    (b = true ∧ B = fun _ => none) ∨ ∃ f, Good b B f
  -- the strategy does not let the other player fill a line
  have safe {b B f} (g : Good b B f) : ¬ Filled false B := by
    intro bad
    have t := filled_known g.1 bad
    have := (closed _ _ g.2).1 (by rintro ⟨z, no, -⟩; exact no _ t)
    simp [game, t] at this
  -- so if nobody can move, the first player has won
  have won {b B f} (g : Good b B f) (stop : ¬ ∃ z, Move b z B) : Filled true B := by
    by_contra no
    have none' (p) : ¬ Filled p B := by cases p; exacts [safe g, no]
    obtain ⟨p, hp⟩ := nd B fun x hx => stop ⟨_, none', x, hx, rfl⟩
    exact none' p hp
  -- the answer of the first player
  have answer (B) (r : Region true B) (go : ∃ z, Move true z B) :
      ∃ z, Move true z B ∧ Region false z := by
    obtain ⟨-, open', x, hx, -⟩ := go
    rcases r with ⟨-, rfl⟩ | ⟨f, hf, hR⟩
    · -- the first move, into any cell
      refine ⟨_, ⟨open', x, hx, rfl⟩, .inr ⟨x, by simp, ?_⟩⟩
      have back : known (Function.update (fun _ => none) x (some true)) x =
          (fun _ => none : Board k n) := by
        funext y
        by_cases e : y = x <;> simp [known, e]
      rw [back]
      exact start
    have free (p) : ¬ Filled p (known B f) := fun h => open' _ (filled_back p h)
    obtain ⟨⟨-, y, hy, e⟩, next⟩ := (closed _ _ hR).2.1 rfl
      ⟨_, free, f, by simp [known], rfl⟩
    rw [e] at next
    by_cases yf : y = f
    · -- the strategy asks for the forgotten cell; `x` is the new forgotten one
      subst yf
      exact ⟨_, ⟨open', x, hx, rfl⟩, .inr ⟨x, by simp, by rw [known_new hf hx]; exact next⟩⟩
    · have empty : B y = none := by simpa [known, yf] using hy
      exact ⟨_, ⟨open', y, empty, rfl⟩, .inr ⟨f, by rw [Function.update_of_ne (Ne.symm yf)]; exact hf,
        by rw [known_put yf]; exact next⟩⟩
  refine ⟨Region, fun B => if h : ∃ z, Move true z B ∧ Region false z then h.choose else B,
    .inl ⟨rfl, rfl⟩, fun b B r => ⟨fun stop => ?_, ?_, fun ne z hz => ?_⟩⟩
  · rcases r with ⟨rfl, rfl⟩ | ⟨f, g⟩
    · -- the empty board has an empty cell and no filled line
      exact (stop ⟨_, fun p ⟨L, hL⟩ => by simpa using hL ⟨0, hk⟩, fun _ => ⟨0, hk⟩, rfl, rfl⟩).elim
    · simpa [game] using won g stop
  · rintro rfl go
    have h := answer B r go
    dsimp only
    rw [dite_eq_left h]
    exact h.choose_spec
  · -- the move of the second player is the move of the first one in the known position
    obtain rfl : b = false := by simpa using ne
    obtain ⟨open', y, hy, rfl⟩ := hz
    rcases r with ⟨no, -⟩ | ⟨f, hf, hR⟩
    · cases no
    have yf : y ≠ f := by rintro rfl; simp [hf] at hy
    refine .inr ⟨f, by rw [Function.update_of_ne yf.symm]; exact hf, ?_⟩
    rw [known_put yf]
    exact (closed _ _ hR).2.2 (by decide) _ ⟨fun p h => open' _ (filled_back p h), y,
      by simp [known, yf, hy], rfl⟩

end Game

/-- The crosses of part (a), with rows and columns numbered from `0`: in the first and in the last
row everywhere except in the last column, between them only in the last column. -/
def cross (k : ℕ) (r c : Fin k) : Bool :=
  if r.val = 0 ∨ r.val = k - 1 then decide (c.val ≠ k - 1) else decide (c.val = k - 1)

/-- Step 1. -/
lemma square {k : ℕ} (hk : 3 ≤ k) :
    (∀ r, (∃ c, cross k r c = true) ∧ ∃ c, cross k r c = false) ∧
    (∀ c, (∃ r, cross k r c = true) ∧ ∃ r, cross k r c = false) ∧
    ((∃ r, cross k r r = true) ∧ ∃ r, cross k r r = false) ∧
    (∃ r, cross k r r.rev = true) ∧ ∃ r, cross k r r.rev = false := by
  let top : Fin k := ⟨0, by omega⟩
  let second : Fin k := ⟨1, by omega⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  refine ⟨fun r => ?_, fun c => ?_, ⟨⟨top, ?_⟩, second, ?_⟩, ⟨last, ?_⟩, top, ?_⟩
  · by_cases h : r.val = 0 ∨ r.val = k - 1
    · exact ⟨⟨top, by simp [cross, h, top]; omega⟩, last, by simp [cross, h, last]⟩
    · exact ⟨⟨last, by simp [cross, h, last]⟩, top, by simp [cross, h, top]; omega⟩
  · by_cases h : c.val = k - 1
    · exact ⟨⟨second, by simp [cross, h, second]; omega⟩, top, by simp [cross, h, top]⟩
    · exact ⟨⟨top, by simp [cross, h, top]⟩, second, by simp [cross, h, second]; omega⟩
  all_goals simp [cross, top, second, last, Fin.val_rev]
  all_goals omega

/-- **x.comb.disorder.noughts.solution.** -/
theorem noughts (k : ℕ) (hk : 3 ≤ k) :
    (∃ B : Fin k → Fin k → Bool,
      (∀ r, (∃ c, B r c = true) ∧ ∃ c, B r c = false) ∧
      (∀ c, (∃ r, B r c = true) ∧ ∃ r, B r c = false) ∧
      ((∃ r, B r r = true) ∧ ∃ r, B r r = false) ∧
      (∃ r, B r r.rev = true) ∧ ∃ r, B r r.rev = false) ∧
    ∃ n, NoDraw k n ∧ Games.Zermelo.Wins (game k n) true true (fun _ => none) := by
  refine ⟨⟨cross k, square hk⟩, ?_⟩
  obtain ⟨n, nd⟩ := no_draw (k := k) (by omega)
  refine ⟨n, nd, ?_⟩
  -- one of the players has a winning strategy
  obtain ⟨p, win, -⟩ := Games.Zermelo.cert (game k n) (fun _ => none) true
  cases p
  · -- it is not the second one
    exact absurd (Games.Zermelo.unique _ _ _ _ _ win (steal (by omega) nd win)) (by decide)
  · exact win

end Arche.Lessons.Next.N7Ramsey.Words
