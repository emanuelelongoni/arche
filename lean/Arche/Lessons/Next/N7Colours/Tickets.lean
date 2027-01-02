import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic
import Arche.Lessons.Graphs.Colouring

/-! Tickets from station to station, and the bound with two roots for graphs without triangles. -/

namespace Arche.Lessons.Next.N7Colours.Tickets
open Finset SimpleGraph

/-! ### The graph of the tickets -/

/-- A ticket: a pair of stations, the first one before the second one. -/
abbrev Ticket (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Two tickets are joined if one of them begins where the other one ends. -/
def tickets (n : ℕ) : SimpleGraph (Ticket n) where
  Adj p q := p.1.2 = q.1.1 ∨ q.1.2 = p.1.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by
    have := p.2
    rcases h with h | h <;> exact absurd h this.ne'⟩

/-- Step 1, for the ticket that begins first: its neighbours both begin where it ends. -/
lemma first_begins {n : ℕ} {p q r : Ticket n} (hq : p.1.1 ≤ q.1.1) (hr : p.1.1 ≤ r.1.1)
    (pq : (tickets n).Adj p q) (pr : (tickets n).Adj p r) : ¬(tickets n).Adj q r := by
  have begins : ∀ s : Ticket n, p.1.1 ≤ s.1.1 → (tickets n).Adj p s → s.1.1 = p.1.2 := by
    rintro s hs (h | h)
    · exact h.symm
    · exact absurd (h ▸ s.2) hs.not_gt
  have same : q.1.1 = r.1.1 := (begins q hq pq).trans (begins r hr pr).symm
  rintro (h | h)
  · exact q.2.ne' (h.trans same.symm)
  · exact r.2.ne' (h.trans same)

/-- Step 1. There is no triangle. -/
lemma no_triangle {n : ℕ} (p q r : Ticket n) (pq : (tickets n).Adj p q)
    (qr : (tickets n).Adj q r) (pr : (tickets n).Adj p r) : False := by
  rcases le_total p.1.1 q.1.1 with h | h
  · rcases le_total p.1.1 r.1.1 with h' | h'
    · exact first_begins h h' pq pr qr
    · exact first_begins h' (h'.trans h) pr.symm qr.symm pq
  · rcases le_total q.1.1 r.1.1 with h' | h'
    · exact first_begins h h' pq.symm qr pr
    · exact first_begins (h'.trans h) h' pr.symm qr.symm pq

/-- The colours of all tickets that begin at `i`. -/
def beginning {n q : ℕ} (c : Ticket n → Fin q) (i : Fin n) : Finset (Fin q) :=
  (univ.filter fun p : Ticket n => p.1.1 = i).image c

/-- Step 2. The sets of the colours at the stations are different, so `n ≤ 2 ^ q`. -/
lemma few_stations {n q : ℕ} (c : (tickets n).Coloring (Fin q)) : n ≤ 2 ^ q := by
  have different : ∀ i j : Fin n, i < j → beginning c i ≠ beginning c j := by
    intro i j hij e
    have h : c ⟨(i, j), hij⟩ ∈ beginning c i :=
      mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, rfl⟩)
    rw [e] at h
    obtain ⟨p, hp, hc⟩ := mem_image.1 h
    exact c.valid (show (tickets n).Adj ⟨(i, j), hij⟩ p from .inl (mem_filter.1 hp).2.symm) hc.symm
  have inj : Function.Injective (beginning c) := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (different i j h)
    · exact h
    · exact absurd e.symm (different j i h)
  simpa using Fintype.card_le_of_injective _ inj

/-- Step 3. If `n ≤ 2 ^ q`, take `n` different subsets, the larger ones first. -/
lemma enough_colours {n q : ℕ} (h : n ≤ 2 ^ q) : (tickets n).Colorable q := by
  obtain ⟨g⟩ : Nonempty (Fin n ↪ Finset (Fin q)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let size : Fin n → ℕᵒᵈ := fun i => OrderDual.toDual #(g i)
  let S : Fin n → Finset (Fin q) := fun i => g (Tuple.sort size i)
  have inj : Function.Injective S := g.injective.comp (Tuple.sort size).injective
  have sizes : ∀ i j, i ≤ j → #(S j) ≤ #(S i) := fun i j hij => Tuple.monotone_sort size hij
  have colour : ∀ p : Ticket n, ∃ x, x ∈ S p.1.1 ∧ x ∉ S p.1.2 := by
    intro p
    apply not_subset.1
    intro sub
    exact p.2.ne (inj (eq_of_subset_of_card_le sub (sizes _ _ p.2.le)))
  choose c hc hc' using colour
  refine ⟨Coloring.mk c ?_⟩
  rintro p r (h | h) e
  · exact hc' p (by rw [h, e]; exact hc r)
  · exact hc' r (by rw [h, ← e]; exact hc p)

/-- `comb.colours.tickets.proof`. The graph of the tickets between `n` stations has no triangle, and
it can be coloured with `q` colours exactly if `n ≤ 2 ^ q`. -/
theorem stations (n : ℕ) (_hn : 2 ≤ n) :
    (∀ p q r, (tickets n).Adj p q → (tickets n).Adj q r → ¬(tickets n).Adj p r) ∧
      ∀ q, 1 ≤ q → ((tickets n).Colorable q ↔ n ≤ 2 ^ q) :=
  ⟨no_triangle, fun _ _ => ⟨fun ⟨c⟩ => few_stations c, enough_colours⟩⟩

/-! ### One colour for all neighbours of a crowded vertex -/

section Root
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Step 1. As long as some vertex has at least `r` neighbours without a colour, these get one new
colour. In the end `m` colours are used for the set `W`, where `m * r ≤ |U|`, and every vertex has
less than `r` neighbours in the rest of `U`. -/
lemma crowded (triangle : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) {r : ℕ} (hr : 1 ≤ r)
    (U : Finset V) : ∃ (m : ℕ) (W : Finset V) (c : V → ℕ), W ⊆ U ∧ m * r ≤ #U ∧
      (∀ x ∈ W, c x < m) ∧ (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y) ∧
      ∀ x, #((U \ W).filter (G.Adj x)) < r := by
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases h : ∀ x, #(U.filter (G.Adj x)) < r
  · exact ⟨0, ∅, fun _ => 0, by simp, by simp, by simp, by simp, by simpa using h⟩
  push Not at h
  obtain ⟨x, hx⟩ := h
  set N := U.filter (G.Adj x) with hN
  have sub : N ⊆ U := filter_subset _ _
  have ne : N.Nonempty := card_pos.1 (by omega)
  have size : #(U \ N) + #N = #U := card_sdiff_add_card_eq_card sub
  obtain ⟨m, W, c, hW, hm, hc, valid, rest⟩ := ih (U \ N) (sdiff_ssubset sub ne)
  have apart : ∀ y ∈ W, y ∉ N := fun y hy => (mem_sdiff.1 (hW hy)).2
  refine ⟨m + 1, W ∪ N, fun y => if y ∈ N then m else c y,
    union_subset (hW.trans sdiff_subset) sub, by rw [add_mul]; omega, ?_, ?_, ?_⟩
  · intro y hy
    by_cases h : y ∈ N
    · simp [h]
    · simpa [h] using (hc y ((mem_union.1 hy).resolve_right h)).trans (Nat.lt_succ_self m)
  · intro y hy z hz adj
    by_cases h : y ∈ N <;> by_cases h' : z ∈ N
    · exact (triangle x y z (mem_filter.1 h).2 adj (mem_filter.1 h').2).elim
    · simpa [h, h'] using (hc z ((mem_union.1 hz).resolve_right h')).ne'
    · simpa [h, h'] using (hc y ((mem_union.1 hy).resolve_right h)).ne
    · simpa [h, h'] using
        valid y ((mem_union.1 hy).resolve_right h) z ((mem_union.1 hz).resolve_right h') adj
  · intro y
    rw [union_comm, ← sdiff_sdiff_left]
    exact rest y

/-- Steps 1 and 2: the number of colours in part (a). -/
lemma two_roots (triangle : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z)
    (hn : 1 ≤ Fintype.card V) :
    G.Colorable (⌊√(Fintype.card V : ℝ)⌋₊ + ⌈√(Fintype.card V : ℝ)⌉₊) := by
  set n := Fintype.card V with hn'
  have pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  obtain ⟨d, hd⟩ : ∃ d, ⌈√(n : ℝ)⌉₊ = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 pos).ne'
  obtain ⟨m, W, c, -, hm, hc, valid, rest⟩ := crowded G triangle (r := ⌈√(n : ℝ)⌉₊) (by omega) univ
  -- the first step was made at most `√n` times
  have times : m ≤ ⌊√(n : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h : (m : ℝ) * √n ≤ n := by
      have : (m : ℝ) * ⌈√(n : ℝ)⌉₊ ≤ n := by exact_mod_cast (card_univ (α := V)) ▸ hm
      exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg m)).trans this
    have sq : √(n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    exact le_of_mul_le_mul_right (h.trans sq.ge) pos
  -- the rest has degrees at most `⌈√n⌉ - 1`
  let R : Set V := {x | x ∉ W}
  have degrees : ∀ x : R, (G.induce R).degree x ≤ d := by
    intro x
    have h := rest x
    rw [hd] at h
    refine le_trans ?_ (Nat.lt_succ_iff.1 h)
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro y hy
    have hy : (G.induce R).Adj x y := by simpa using hy
    exact mem_coe.2 (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ _, y.2⟩, hy⟩)
  obtain ⟨c'⟩ := chromaticNumber_le_iff_colorable.1 (Graphs.Colouring.upper (G.induce R) degrees)
  rw [hd]
  refine Colorable.mono (n := m + (d + 1)) (by omega) ⟨Coloring.mk
    (fun x => if h : x ∈ W then ⟨c x, by have := hc x h; omega⟩
      else ⟨m + c' ⟨x, h⟩, by have := (c' ⟨x, h⟩).2; omega⟩) ?_⟩
  intro x y adj e
  by_cases h : x ∈ W <;> by_cases h' : y ∈ W <;> simp only [h, h', dite_true, dite_false,
    Fin.mk.injEq] at e
  · exact valid x h y h' adj e
  · have := hc x h; omega
  · have := hc y h'; omega
  · exact c'.valid (show (G.induce R).Adj ⟨x, h⟩ ⟨y, h'⟩ from adj) (Fin.ext (by omega))

/-- `x.comb.colours.root.solution`. (a) A graph with `n ≥ 1` vertices and without triangles has a
colouring with `⌊√n⌋ + ⌈√n⌉` colours. (b) If it needs more than `20` colours, it has more than `100`
vertices. -/
theorem root (triangle : ∀ x y z, G.Adj x y → G.Adj y z → ¬G.Adj x z) (hn : 1 ≤ Fintype.card V) :
    G.Colorable (⌊√(Fintype.card V : ℝ)⌋₊ + ⌈√(Fintype.card V : ℝ)⌉₊) ∧
      (¬G.Colorable 20 → 100 < Fintype.card V) := by
  refine ⟨two_roots G triangle hn, fun h => ?_⟩
  by_contra! small
  have ten : √(Fintype.card V : ℝ) ≤ (10 : ℕ) := by
    apply Real.sqrt_le_iff.2
    have : (Fintype.card V : ℝ) ≤ 100 := by exact_mod_cast small
    constructor <;> norm_num
    exact small
  have lo : ⌊√(Fintype.card V : ℝ)⌋₊ ≤ 10 := by
    simpa using Nat.floor_le_floor ten
  have hi : ⌈√(Fintype.card V : ℝ)⌉₊ ≤ 10 := Nat.ceil_le.2 ten
  exact h ((two_roots G triangle hn).mono (by omega))

end Root
end Arche.Lessons.Next.N7Colours.Tickets
