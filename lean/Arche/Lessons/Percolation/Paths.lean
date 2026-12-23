import Mathlib
import Arche.Lessons.Percolation.Shared
import Arche.Lessons.Percolation.Crossings

/-! Auxiliary for `Bounds`: paths in the grid as words of directions, the number of the words that do
not turn back at once, and the probability that all edges of a path are open or closed. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Paths
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Crossings

/-- The four directions: right, up, left, down. The opposite of `d` is `d + 2`. -/
def vec : Fin 4 → Pt := ![(1, 0), (0, 1), (-1, 0), (0, -1)]

lemma vec_opposite (d : Fin 4) : vec d + vec (d + 2) = 0 := by fin_cases d <;> rfl

lemma adj_vec (u : Pt) (d : Fin 4) : grid.Adj u (u + vec d) := by
  fin_cases d <;> simp [grid, vec]

lemma exists_vec {u v : Pt} (h : grid.Adj u v) : ∃ d, v = u + vec d := by
  obtain ⟨⟨b, x, y⟩, h | h⟩ := exists_name h <;> cases b <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact ⟨0, by simp [vec]⟩
  · exact ⟨1, by simp [vec]⟩
  · exact ⟨2, by simp [vec]⟩
  · exact ⟨3, by simp [vec]⟩

/-- The edges that one passes if one starts at `u` and follows the directions of a word. -/
def trace : Pt → List (Fin 4) → List (Sym2 Pt)
  | _, [] => []
  | u, d :: l => s(u, u + vec d) :: trace (u + vec d) l

lemma length_trace (l : List (Fin 4)) : ∀ u, (trace u l).length = l.length := by
  induction l with
  | nil => intro u; rfl
  | cons d l ih => intro u; simp [trace, ih]

lemma trace_subset (l : List (Fin 4)) : ∀ u, ∀ e ∈ trace u l, e ∈ grid.edgeSet := by
  induction l with
  | nil => intro u e he; simp [trace] at he
  | cons d l ih =>
    intro u e he
    rcases List.mem_cons.mp he with rfl | he
    exacts [adj_vec u d, ih _ e he]

lemma trace_take (l : List (Fin 4)) : ∀ u n, trace u (l.take n) = (trace u l).take n := by
  induction l with
  | nil => intro u n; simp [trace]
  | cons d l ih =>
    intro u n
    cases n with
    | zero => simp [trace]
    | succ n => simp [trace, ih]

/-- Each walk is given by a word. -/
lemma exists_word {u v : Pt} (w : grid.Walk u v) : ∃ l, trace u l = w.edges := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons h w ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨d, rfl⟩ := exists_vec h
    exact ⟨d :: l, by rw [trace, hl, SimpleGraph.Walk.edges_cons]⟩

/-! ### Counting -/

/-- The words with `n + 1` directions that begin with `d` and do not turn back at once. -/
def words : ℕ → Fin 4 → Finset (List (Fin 4))
  | 0, d => {[d]}
  | n + 1, d => (Finset.univ.erase (d + 2)).biUnion fun e => (words n e).image (d :: ·)

/-- At each step after the first one there are at most three choices. -/
lemma card_words (n : ℕ) : ∀ d, (words n d).card ≤ 3 ^ n := by
  induction n with
  | zero => intro d; simp [words]
  | succ n ih =>
    intro d
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (ih e)).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, pow_succ']

lemma length_of_mem_words (n : ℕ) : ∀ d, ∀ l ∈ words n d, l.length = n + 1 := by
  induction n with
  | zero => intro d l hl; rw [Finset.mem_singleton.mp hl]; rfl
  | succ n ih =>
    intro d l hl
    obtain ⟨e, -, h⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
    simp [ih e m hm]

/-- A word that passes no edge twice does not turn back. -/
lemma mem_words (l : List (Fin 4)) : ∀ d u, (trace u (d :: l)).Nodup → d :: l ∈ words l.length d := by
  induction l with
  | nil => intro d u _; exact Finset.mem_singleton_self _
  | cons e l ih =>
    intro d u h
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨fun c => ?_, Finset.mem_univ _⟩,
      Finset.mem_image.mpr ⟨_, ih e (u + vec d) (List.nodup_cons.mp h).2, rfl⟩⟩
    refine (List.nodup_cons.mp h).1 ?_
    rw [trace, c, add_assoc, vec_opposite, add_zero]
    exact List.mem_cons.mpr (.inl Sym2.eq_swap)

/-- There are at most `4 * 3 ^ n` words of length `n + 1` that do not turn back at once. -/
lemma card_all_words (n : ℕ) : (Finset.univ.biUnion (words n)).card ≤ 4 * 3 ^ n := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun d _ => card_words n d).trans ?_)
  simp

/-! ### Distances -/

/-- A walk is at least as long as the distances of the coordinates of its ends. -/
lemma le_length {u v : Pt} (w : grid.Walk u v) :
    |u.1 - v.1| ≤ w.length ∧ |u.2 - v.2| ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u x v h w ih =>
    have h : |u.1 - x.1| + |u.2 - x.2| = 1 := h
    have := abs_nonneg (u.1 - x.1)
    have := abs_nonneg (u.2 - x.2)
    have := abs_sub_le u.1 x.1 v.1
    have := abs_sub_le u.2 x.2 v.2
    rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
    constructor <;> omega

/-! ### Closed walks -/

/-- A walk that passes the edge `ab` consists of a part before it and a part after it. -/
lemma split_edge {V : Type*} {G : SimpleGraph V} {a b u v : V} (w : G.Walk u v)
    (h : s(a, b) ∈ w.edges) : ∃ (x y : V) (w1 : G.Walk u x) (w2 : G.Walk y v),
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ w.edges = w1.edges ++ s(a, b) :: w2.edges := by
  induction w with
  | nil => simp at h
  | @cons u x v g w ih =>
    by_cases c : s(a, b) = s(u, x)
    · refine ⟨u, x, .nil, w, ?_, by simp [c]⟩
      rcases Sym2.eq_iff.mp c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
    · obtain ⟨y, z, w1, w2, e, l⟩ := ih (by simpa [c] using h)
      exact ⟨y, z, .cons g w1, w2, e, by simp [l]⟩

/-- A closed walk that passes the edge `ab` can be started with it, in the direction from `a` to
`b`. -/
lemma start_with {V : Type*} {G : SimpleGraph V} {a b u : V} (w : G.Walk u u)
    (h : s(a, b) ∈ w.edges) : ∃ q : G.Walk b a, (s(a, b) :: q.edges).Perm w.edges := by
  obtain ⟨x, y, w1, w2, e, l⟩ := split_edge w h
  have p : (s(a, b) :: (w2.append w1).edges).Perm w.edges := by
    rw [l, SimpleGraph.Walk.edges_append, ← List.cons_append]
    exact List.perm_append_comm
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, p⟩
  · refine ⟨(w2.append w1).reverse, .trans (.cons _ ?_) p⟩
    rw [SimpleGraph.Walk.edges_reverse]
    exact List.reverse_perm _

/-! ### Probabilities -/

/-- If `φ` names the edges, `n` different names belong to `n` edges. -/
lemma card_named {φ : grid.edgeSet → Sym2 Pt} (i : Function.Injective φ) {t : List (Sym2 Pt)}
    (hn : t.Nodup) (ht : ∀ e ∈ t, e ∈ Set.range φ) :
    ∃ s : Finset grid.edgeSet, s.card = t.length ∧ ∀ e, e ∈ s ↔ φ e ∈ t := by
  refine ⟨t.toFinset.preimage φ i.injOn, ?_, fun e => by simp⟩
  rw [Finset.card_preimage, Finset.filter_true_of_mem fun e he => ht e (List.mem_toFinset.mp he),
    List.toFinset_card_of_nodup hn]

/-- All edges that a word passes are open with the probability `p ^ n`, if they are different. -/
lemma prob_open (p : I) (u : Pt) (l : List (Fin 4)) (h : (trace u l).Nodup) :
    law grid.edgeSet p {ω | ∀ e : grid.edgeSet, e.1 ∈ trace u l → ω e = true} =
      ENNReal.ofReal p ^ l.length := by
  obtain ⟨s, c, hs⟩ := card_named Subtype.val_injective h fun e he => ⟨⟨e, trace_subset l u e he⟩, rfl⟩
  rw [← length_trace l u, ← c, ← law_open]
  simp only [hs]

/-- All edges that are crossed by a dual path are closed with the probability `(1 - p) ^ n`, if the
dual edges are different. -/
lemma prob_closed (p : I) (u : Pt) (l : List (Fin 4)) (h : (trace u l).Nodup) :
    law grid.edgeSet p {ω | ∀ e : grid.edgeSet, (cross e).1 ∈ trace u l → ω e = false} =
      ENNReal.ofReal (1 - p) ^ l.length := by
  obtain ⟨s, c, hs⟩ := card_named (φ := fun e => (cross e).1)
    (Subtype.val_injective.comp cross.injective) h fun e he =>
      ⟨cross.symm ⟨e, trace_subset l u e he⟩, by simp⟩
  rw [← length_trace l u, ← c, ← law_closed]
  simp only [hs]

end Arche.Lessons.Percolation.Paths
