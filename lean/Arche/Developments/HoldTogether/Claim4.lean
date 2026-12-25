import Arche.Lessons.Graphs.Tree

set_option autoImplicit false

open SimpleGraph Finset

namespace Arche.Developments.HoldTogether.Claim4

variable {V : Type*}

/-! ### How many leaves? -/

/-- The sum of `d(x) - 2` over all vertices of a tree is `-2`. -/
theorem sum_sub_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (tree : G.IsTree) :
    ∑ x, ((G.degree x : ℤ) - 2) = -2 := by
  classical
  have m := tree.card_edgeFinset
  have d := G.sum_degrees_eq_twice_card_edges
  rw [sum_sub_distrib, ← Nat.cast_sum, d]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  push_cast
  omega

/-- The formula: a leaf contributes `-1`, and a vertex of degree `2` nothing. -/
theorem leaves [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (tree : G.IsTree)
    (two : 2 ≤ Fintype.card V) :
    (#{x | G.degree x = 1} : ℤ) = 2 + ∑ x with 3 ≤ G.degree x, ((G.degree x : ℤ) - 2) := by
  classical
  have := Fintype.one_lt_card_iff_nontrivial.mp two
  have pos := tree.connected.preconnected.degree_pos_of_nontrivial
  have total := sum_sub_two tree
  have split : ∑ x, ((G.degree x : ℤ) - 2) =
      ∑ x with 3 ≤ G.degree x, ((G.degree x : ℤ) - 2) - #{x | G.degree x = 1} := by
    rw [card_filter, sum_filter]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have := pos x
    split_ifs <;> omega
  omega

/-! ### Do the notes fit together? -/

/-- The sum of the notes `a` along a walk. -/
def along (a : V → V → ℝ) {G : SimpleGraph V} : ∀ {x y : V}, G.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ w => a x y + along a w

/-- `p` gives heights that fit the notes. -/
def Fits (G : SimpleGraph V) (a : V → V → ℝ) (p : V → ℝ) : Prop :=
  ∀ x y, G.Adj x y → p y - p x = a x y

variable {G : SimpleGraph V} {a : V → V → ℝ}

theorem along_append {x y z : V} (u : G.Walk x y) (w : G.Walk y z) :
    along a (u.append w) = along a u + along a w := by
  induction u with
  | nil => simp [along]
  | cons _ _ ih => simp [along, ih, add_assoc]

/-- The way back has the opposite sum. -/
theorem along_reverse (anti : ∀ x y, G.Adj x y → a x y = -a y x) {x y : V} (w : G.Walk x y) :
    along a w.reverse = -along a w := by
  induction w with
  | nil => simp [along]
  | cons h _ ih =>
    rw [Walk.reverse_cons, along_append, ih]
    simp only [along, anti _ _ h]
    ring

/-- With heights, everything between cancels. -/
theorem along_fits {p : V → ℝ} (fit : Fits G a p) {x y : V} (w : G.Walk x y) :
    along a w = p y - p x := by
  induction w with
  | nil => simp [along]
  | cons h _ ih => simp only [along, ih, ← fit _ _ h]; ring

/-- m4. In a tree with at least two vertices the number of leaves is `2` plus the sum of `d(x) - 2`
over the vertices of degree at least `3`. With exactly two leaves no degree is above `2`, and with a
vertex of degree `100` there are at least `100` leaves.

In a connected graph, with real notes `a x y = -a y x` for neighbours, there are heights that fit
exactly if the sum along every closed walk is `0`; two solutions differ by a constant, and adding a
constant to a solution gives a solution. In a tree there is always a solution. -/
theorem certificate :
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsTree →
      2 ≤ Fintype.card V →
      (#{x | G.degree x = 1} : ℤ) = 2 + ∑ x with 3 ≤ G.degree x, ((G.degree x : ℤ) - 2) ∧
      (#{x | G.degree x = 1} = 2 → ∀ x, G.degree x ≤ 2) ∧
      ((∃ x, G.degree x = 100) → 100 ≤ #{x | G.degree x = 1})) ∧
    (∀ {V : Type*} (G : SimpleGraph V) (a : V → V → ℝ),
      (∀ x y, G.Adj x y → a x y = -a y x) →
      (G.Connected →
        ((∃ p, Fits G a p) ↔ ∀ (x : V) (w : G.Walk x x), along a w = 0) ∧
        (∀ p q, Fits G a p → Fits G a q → ∃ c, ∀ x, q x = p x + c) ∧
        (∀ p c, Fits G a p → Fits G a fun x => p x + c)) ∧
      (G.IsTree → ∃ p, Fits G a p)) := by
  refine ⟨fun {V} _ G _ tree two => ?_, fun {V} G a anti => ⟨fun conn => ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · have formula := leaves tree two
    have term (x : V) (h : 3 ≤ G.degree x) :
        (G.degree x : ℤ) - 2 ≤ ∑ x with 3 ≤ G.degree x, ((G.degree x : ℤ) - 2) :=
      single_le_sum (f := fun x => (G.degree x : ℤ) - 2)
        (fun y hy => by have := (mem_filter.mp hy).2; omega) (by simpa using h)
    refine ⟨formula, fun l x => ?_, fun ⟨x, h⟩ => ?_⟩
    · by_contra big
      have := term x (by omega)
      omega
    · have := term x (by omega)
      omega
  · rintro ⟨p, fit⟩ x w
    rw [along_fits fit, sub_self]
  · -- The height of `x` is the sum along any walk from `o` to `x`.
    intro closed
    obtain ⟨o⟩ := conn.nonempty
    refine ⟨fun x => along a (conn.preconnected o x).some, fun x y h => ?_⟩
    have := closed o (((conn.preconnected o x).some.append (.cons h .nil)).append
      (conn.preconnected o y).some.reverse)
    rw [along_append, along_append, along_reverse anti] at this
    simp only [along] at this
    linarith
  · intro p q hp hq
    obtain ⟨o⟩ := conn.nonempty
    refine ⟨q o - p o, fun x => ?_⟩
    have w := (conn.preconnected o x).some
    have := (along_fits hp w).symm.trans (along_fits hq w)
    linarith
  · intro p c hp x y h
    have := hp x y h
    simp only
    linarith
  · -- In a tree take the one path from `o`; of two neighbours one lies on the path to the other.
    intro tree
    obtain ⟨o⟩ := tree.connected.nonempty
    choose P hP using fun x => tree.connected.exists_isPath o x
    have go {x y : V} (h : G.Adj x y) (m : x ∈ (P y).support) :
        along a (P y) = along a (P x) + a x y := by
      rw [tree.isAcyclic.path_concat (hP x) (hP y) h m, Walk.concat_eq_append, along_append]
      simp [along]
    refine ⟨fun x => along a (P x), fun x y h => ?_⟩
    by_cases m : x ∈ (P y).support
    · simp only [go h m]; ring
    · have := go h.symm
        (tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hP x) (hP y) h m)
      simp only [this, anti x y h]; ring

end Arche.Developments.HoldTogether.Claim4
