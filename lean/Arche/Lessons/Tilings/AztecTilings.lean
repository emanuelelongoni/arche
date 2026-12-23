import Arche.Lessons.Tilings.AztecPaths
import Arche.Lessons.Tilings.Counts

/-!
# Domino tilings as families of Schröder paths

This is the first half of step 1 of `comb.tilings.aztec.proof`: a family of paths gives a tiling;
`AztecFollow.lean` has the way back. A cell `(x, y)` is named by the
middle of its left side; in row `0` this point lies on the axis. The black squares are the cells
with odd `x + y`, the points that the paths can visit.

The additional steps up and down at the ends of the paths are dominoes as well. They cover, beside
the Aztec diamond, the cells of the region `big n` that are not in the diamond. The tilings of
`big n` are the families of paths; `Aztec.lean` returns to the diamond.
-/

namespace Arche.Lessons.Tilings.Aztec

open Schroeder Schroeder.Step Shared Counts
open scoped Classical

/-- The region that is covered by the dominoes of all steps. In row `0` it has only the black
cells on the left and the white cells on the right. -/
def big (n : ℕ) : Finset Cell :=
  (Finset.Ico (-(2 * n : ℤ)) (2 * n) ×ˢ Finset.Ico 0 (2 * n : ℤ)).filter fun c =>
    c.2 ≤ c.1 + 2 * n ∧ c.1 + c.2 ≤ 2 * n - 1 ∧
      (c.2 = 0 → c.1 < 0 ∧ c.1 % 2 = 1 ∨ 0 ≤ c.1 ∧ c.1 % 2 = 0)

lemma mem_big {n : ℕ} {c : Cell} : c ∈ big n ↔ 0 ≤ c.2 ∧ c.2 ≤ c.1 + 2 * n ∧
    c.1 + c.2 ≤ 2 * n - 1 ∧ (c.2 = 0 → c.1 < 0 ∧ c.1 % 2 = 1 ∨ 0 ≤ c.1 ∧ c.1 % 2 = 0) := by
  simp only [big, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, by omega, h2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, by omega, by omega, h4⟩

/-- The white square at whose right side the step `s` from `p` arrives. -/
def white (p : Cell) (s : Step) : Cell := ((go p [s]).1 - 1, (go p [s]).2)
/-- The square at the left of `p`. -/
def before (p : Cell) : Cell := (p.1 - 1, p.2)
/-- The domino of the step `s` from the left side of `p`. -/
def dom (p : Cell) (s : Step) : Finset Cell := {p, white p s}

lemma white_val (p : Cell) (s : Step) : white p s = (p.1 + s.dx - 1, p.2 + s.dy) := by
  simp [white, go]

lemma white_adj (p : Cell) (s : Step) : Adj p (white p s) := by
  rw [white_val]
  cases s <;> simp [dx, dy, Adj, RowAdj, ColAdj]
  omega

lemma before_adj (p : Cell) : Adj p (before p) := by
  simp [before, Adj, RowAdj, ColAdj]

/-- The neighbours of a black square. -/
lemma neighbour {p d : Cell} (h : Adj p d) : d = before p ∨ ∃ s, d = white p s := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := d
  simp only [Adj, RowAdj, ColAdj] at h
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
  · exact Or.inr ⟨F, by rw [white_val]; ext <;> simp only [dx, dy] <;> omega⟩
  · exact Or.inl (by ext <;> simp only [before] <;> omega)
  · exact Or.inr ⟨U, by rw [white_val]; ext <;> simp only [dx, dy] <;> omega⟩
  · exact Or.inr ⟨D, by rw [white_val]; ext <;> simp only [dx, dy] <;> omega⟩

/-- The neighbours of a white square. -/
lemma neighbour' {c d : Cell} (h : Adj c d) : before d = c ∨ ∃ s, white d s = c := by
  rcases neighbour h.symm with h | ⟨s, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨s, h.symm⟩

lemma white_injective {p : Cell} {s s' : Step} (h : white p s = white p s') : s = s' := by
  rw [white_val, white_val, Prod.mk.injEq] at h
  cases s <;> cases s' <;> simp [dx, dy] at h ⊢

lemma white_ne_before (p : Cell) (s : Step) : white p s ≠ before p := by
  rw [white_val, before]
  intro h
  rw [Prod.mk.injEq] at h
  cases s <;> simp [dx, dy] at h

lemma go_eq_of_white {p p' : Cell} {s s' : Step} (h : white p s = white p' s') :
    go p [s] = go p' [s'] := by
  simp only [white, Prod.mk.injEq] at h
  ext <;> omega

/-! ### Words and their beginnings -/

lemma par (u : List Step) : (wd u + ht u) % 2 = 0 := by
  induction u with
  | nil => simp
  | cons x u ih => rw [wd_cons, ht_cons]; cases x <;> simp only [dx, dy] <;> omega

lemma abs_ht (u : List Step) : ht u ≤ wd u ∧ -ht u ≤ wd u := by
  induction u with
  | nil => simp
  | cons x u ih => rw [wd_cons, ht_cons]; cases x <;> simp only [dx, dy] <;> omega

lemma eq_nil_of_wd {u : List Step} (h : wd u ≤ 0) : u = [] := by
  have := length_le u
  exact List.length_eq_zero_iff.1 (by omega)

/-- Two beginnings of one word of the same width are equal. -/
lemma split_unique {u t u' t' : List Step} (e : u ++ t = u' ++ t') (h : wd u = wd u') :
    u = u' ∧ t = t' := by
  rcases List.append_eq_append_iff.1 e with ⟨c, rfl, h'⟩ | ⟨c, rfl, h'⟩
  · obtain rfl := eq_nil_of_wd (u := c) (by rw [wd_append] at h; omega)
    exact ⟨by simp, by simpa using h'⟩
  · obtain rfl := eq_nil_of_wd (u := c) (by rw [wd_append] at h; omega)
    exact ⟨by simp, by simpa using h'.symm⟩

lemma go_odd {p : Pt} (h : (p.1 + p.2) % 2 = 1) (u : List Step) :
    ((go p u).1 + (go p u).2) % 2 = 1 := by
  have := par u
  simp only [go]; omega

lemma src_odd (i : ℕ) : ((src i).1 + (src i).2) % 2 = 1 := by simp only [src]; omega

/-! ### From a family of paths to a tiling -/

section
variable {n : ℕ} (π : Fin n → List Step)

/-- One of the paths visits `p`. -/
def Visited (p : Cell) : Prop := ∃ i : Fin n, On (src i) (π i) p
/-- One of the paths makes the step `s` at `p`. -/
def Makes (p : Cell) (s : Step) : Prop :=
  ∃ i : Fin n, ∃ u t, π i = u ++ s :: t ∧ go (src i) u = p

/-- The dominoes of the steps, and the dominoes to the left of the black squares that are not
visited. -/
noncomputable def tilingOf : Finset (Finset Cell) :=
  (big n).powerset.filter fun d => (∃ p s, Makes π p s ∧ d = dom p s) ∨
    ∃ p ∈ big n, (p.1 + p.2) % 2 = 1 ∧ ¬ Visited π p ∧ d = {p, before p}

variable {π}

lemma Makes.visited {p : Cell} {s : Step} (h : Makes π p s) : Visited π p := by
  obtain ⟨i, u, t, e, h⟩ := h
  exact ⟨i, u, s :: t, e, h⟩

lemma Makes.next {p : Cell} {s : Step} (h : Makes π p s) : Visited π (go p [s]) := by
  obtain ⟨i, u, t, e, rfl⟩ := h
  exact ⟨i, u ++ [s], t, by simp [e], go_append _ _ _⟩

lemma Makes.odd {p : Cell} {s : Step} (h : Makes π p s) : (p.1 + p.2) % 2 = 1 := by
  obtain ⟨i, u, t, e, rfl⟩ := h
  exact go_odd (src_odd i) u

variable (hπ : π ∈ Family False n)
include hπ

lemma go_end (i : Fin n) : go (src i) (π i) = snk i := ((ok_iff _ _ _).1 (hπ.1 i)).1.symm

lemma same_path {i j : Fin n} {p : Pt} (h : On (src i) (π i) p) (h' : On (src j) (π j) p) :
    i = j := by
  by_contra ne
  exact hπ.2 i j ne p h h'

/-- The points of the axis are visited, and only as ends. -/
lemma on_axis {i : Fin n} {u t : List Step} (e : π i = u ++ t) (h : (go (src i) u).2 = 0) :
    u = [] ∨ t = [] := by
  have w := (hπ.1 i).1.width
  have hh := (hπ.1 i).1.height
  have p := par u
  have wt := wd_nonneg t
  have wu := wd_nonneg u
  have on : On (src i) (π i) (go (src i) u) := ⟨u, t, e, rfl⟩
  rw [e, wd_append] at w
  push_cast at w
  simp only [go, src, zero_add] at h
  by_cases neg : (go (src i) u).1 < 0
  · left
    simp only [go, src] at neg
    have q : go (src i) u = src ((i : ℕ) - (wd u).toNat / 2) := by
      ext <;> simp only [go, src] <;> omega
    have := same_path hπ on (j := ⟨(i : ℕ) - (wd u).toNat / 2, by omega⟩) (by
      rw [q]; exact On.start _ _)
    have := congrArg Fin.val this
    simp only at this
    exact eq_nil_of_wd (by omega)
  · right
    simp only [go, src] at neg
    have q : go (src i) u = snk ((i : ℕ) - (wd t).toNat / 2) := by
      ext <;> simp only [go, src, snk] <;> omega
    have := same_path hπ on (j := ⟨(i : ℕ) - (wd t).toNat / 2, by omega⟩) (by
      rw [q]
      have := go_end hπ ⟨(i : ℕ) - (wd t).toNat / 2, by omega⟩
      simp only at this
      rw [← this]; exact On.last _ _)
    have := congrArg Fin.val this
    simp only at this
    exact eq_nil_of_wd (by omega)

/-- The bounds for the vertices of a path. -/
lemma bounds {i : Fin n} {u t : List Step} (e : π i = u ++ t) : 0 ≤ (go (src i) u).2 ∧
    (go (src i) u).2 ≤ (go (src i) u).1 + (2 * n - 1) ∧
    (go (src i) u).1 + (go (src i) u).2 ≤ 2 * n - 1 := by
  have w := (hπ.1 i).1.width
  have hh := (hπ.1 i).1.height
  have a := (hπ.1 i).1.above u t e
  have b := abs_ht u
  have c := abs_ht t
  rw [e, wd_append] at w
  rw [e, ht_append] at hh
  push_cast at w
  simp only [go, src]
  omega

/-- The domino of a step lies in the region. -/
lemma Makes.inside {p : Cell} {s : Step} (h : Makes π p s) :
    p ∈ big n ∧ white p s ∈ big n := by
  have o := h.odd
  obtain ⟨i, u, t, e, rfl⟩ := h
  have e' : π i = (u ++ [s]) ++ t := by simp [e]
  have b := bounds hπ e
  have b' := bounds hπ e'
  have ax := on_axis hπ e
  have ax' := on_axis hπ e'
  have o' := go_odd (src_odd i) (u ++ [s])
  rw [go_append] at b' ax' o'
  constructor
  · refine mem_big.2 ⟨b.1, by omega, by omega, fun z => ?_⟩
    rcases ax z with rfl | h
    · left; simp only [go_nil, src]; constructor <;> omega
    · simp at h
  · simp only [white]
    generalize hq : go (go (src i) u) [s] = q at b' ax' o'
    refine mem_big.2 ⟨by simp only; omega, by simp only; omega, by simp only; omega, fun z => ?_⟩
    rcases ax' z with h | rfl
    · simp at h
    · have := go_end hπ i
      rw [e', List.append_nil, go_append, hq] at this
      subst this
      right; simp only [snk]; constructor <;> omega

/-- A black square of the region that is visited is left by a step. -/
lemma leaves {p : Cell} (hp : p ∈ big n) (h : Visited π p) : ∃ s, Makes π p s := by
  obtain ⟨i, u, t, e, h⟩ := h
  cases t with
  | cons s t => exact ⟨s, i, u, t, e, h⟩
  | nil =>
    have := go_end hπ i
    rw [e, List.append_nil, h] at this
    subst this
    have := (mem_big.1 hp).2.2.2 rfl
    simp only [snk] at this; omega

omit hπ in
/-- A visited point at the right side of a white square of the region is reached by a step. -/
lemma arrives {p : Cell} (hp : before p ∈ big n) (h : Visited π p) :
    ∃ q s, Makes π q s ∧ go q [s] = p := by
  obtain ⟨i, u, t, e, h⟩ := h
  rcases List.eq_nil_or_concat u with rfl | ⟨u, s, rfl⟩
  · rw [go_nil] at h
    subst h
    have := (mem_big.1 hp).2.2.2 rfl
    simp only [src, before] at this; omega
  · rw [List.concat_eq_append] at e h
    exact ⟨go (src i) u, s, ⟨i, u, t, by simp [e], rfl⟩, by rw [← h, go_append]⟩

lemma one_step {p : Cell} {s s' : Step} (h : Makes π p s) (h' : Makes π p s') : s = s' := by
  obtain ⟨i, u, t, e, rfl⟩ := h
  obtain ⟨j, u', t', e', g⟩ := h'
  obtain rfl : i = j := same_path hπ (p := go (src i) u) ⟨u, _, e, rfl⟩ ⟨u', _, e', g⟩
  have w := congrArg Prod.fst g
  simp only [go] at w
  have := (split_unique (e.symm.trans e') (by omega)).2
  simpa using congrArg List.head? this

/-- Each step can be followed backwards. -/
lemma one_origin {p p' : Cell} {s s' : Step} (h : Makes π p s) (h' : Makes π p' s')
    (g : go p [s] = go p' [s']) : p = p' ∧ s = s' := by
  obtain ⟨i, u, t, e, rfl⟩ := h
  obtain ⟨j, u', t', e', rfl⟩ := h'
  rw [← go_append, ← go_append] at g
  have e1 : π i = (u ++ [s]) ++ t := by simp [e]
  have e2 : π j = (u' ++ [s']) ++ t' := by simp [e']
  obtain rfl : i = j := same_path hπ (p := go (src i) (u ++ [s])) ⟨_, _, e1, rfl⟩
    ⟨_, _, e2, g.symm⟩
  have w := congrArg Prod.fst g
  simp only [go] at w
  have := (split_unique (e1.symm.trans e2) (by omega)).1
  obtain ⟨rfl, h⟩ := List.append_inj' this rfl
  exact ⟨rfl, by simpa using h⟩

omit hπ in
/-- A black square that is not visited has a white square to its left. -/
lemma left_inside {p : Cell} (hp : p ∈ big n) (o : (p.1 + p.2) % 2 = 1) (h : ¬ Visited π p) :
    before p ∈ big n := by
  have b := mem_big.1 hp
  by_cases z : p.2 = 0
  · obtain ⟨k, hk, rfl⟩ : ∃ k < n, p = src k :=
      ⟨((-p.1 - 1) / 2).toNat, by omega, by ext <;> simp only [src] <;> omega⟩
    exact absurd ⟨⟨k, hk⟩, On.start _ _⟩ h
  · refine mem_big.2 ?_
    simp only [before]
    omega

/-- A white square whose right side is not visited has a black square to its right. -/
lemma right_inside {p : Cell} (hp : before p ∈ big n) (o : (p.1 + p.2) % 2 = 1)
    (h : ¬ Visited π p) : p ∈ big n := by
  have b := mem_big.1 hp
  simp only [before] at b
  by_cases z : p.2 = 0
  · have e : snk ((p.1 - 1) / 2).toNat = p := by ext <;> simp only [snk] <;> omega
    have g := (go_end hπ ⟨((p.1 - 1) / 2).toNat, by omega⟩).trans e
    exact absurd ⟨⟨((p.1 - 1) / 2).toNat, by omega⟩, On.last (src _) _⟩ (g.symm ▸ h)
  · refine mem_big.2 ?_
    omega

lemma mem_tilingOf {d : Finset Cell} : d ∈ tilingOf π ↔ (∃ p s, Makes π p s ∧ d = dom p s) ∨
    ∃ p ∈ big n, (p.1 + p.2) % 2 = 1 ∧ ¬ Visited π p ∧ d = {p, before p} := by
  rw [tilingOf, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro (⟨p, s, h, rfl⟩ | ⟨p, hp, o, h, rfl⟩)
  · simp [dom, Finset.insert_subset_iff, h.inside hπ]
  · simp [Finset.insert_subset_iff, hp, left_inside hp o h]

/-- The dominoes of a family tile the region. -/
theorem tilingOf_tiling : IsTiling (big n) (tilingOf π) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun c hc => ?_⟩
  · rcases (mem_tilingOf hπ).1 hd with ⟨p, s, -, rfl⟩ | ⟨p, -, -, -, rfl⟩
    · exact ⟨_, _, white_adj p s, rfl⟩
    · exact ⟨_, _, before_adj p, rfl⟩
  · exact Finset.mem_powerset.1 (Finset.mem_filter.1 hd).1
  have wpar : ∀ p s, (p.1 + p.2) % 2 = 1 → ((white p s).1 + (white p s).2) % 2 = 0 := by
    intro p s h
    rw [white_val]; cases s <;> simp only [dx, dy] <;> omega
  by_cases o : (c.1 + c.2) % 2 = 1
  · -- a black square
    have at_black : ∀ p : Cell, (p.1 + p.2) % 2 = 1 → ∀ q : Cell, (q.1 + q.2) % 2 = 0 →
        c ∈ ({p, q} : Finset Cell) → c = p := by
      intro p _ q hq h
      rcases Finset.mem_insert.1 h with h | h
      · exact h
      · rw [Finset.mem_singleton.1 h] at o; omega
    by_cases v : Visited π c
    · obtain ⟨s, m⟩ := leaves hπ hc v
      refine ⟨dom c s, ⟨(mem_tilingOf hπ).2 (Or.inl ⟨c, s, m, rfl⟩), by simp [dom]⟩, ?_⟩
      rintro d ⟨hd, cd⟩
      rcases (mem_tilingOf hπ).1 hd with ⟨p, s', m', rfl⟩ | ⟨p, -, op, nv, rfl⟩
      · obtain rfl := at_black p m'.odd _ (wpar p s' m'.odd) cd
        rw [one_step hπ m m']
      · obtain rfl := at_black p op _ (by simp only [before]; omega) cd
        exact absurd v nv
    · refine ⟨{c, before c}, ⟨(mem_tilingOf hπ).2 (Or.inr ⟨c, hc, o, v, rfl⟩), by simp⟩, ?_⟩
      rintro d ⟨hd, cd⟩
      rcases (mem_tilingOf hπ).1 hd with ⟨p, s', m', rfl⟩ | ⟨p, -, op, nv, rfl⟩
      · obtain rfl := at_black p m'.odd _ (wpar p s' m'.odd) cd
        exact absurd m'.visited v
      · obtain rfl := at_black p op _ (by simp only [before]; omega) cd
        rfl
  · -- a white square, with the right side `v`
    obtain ⟨v, rfl⟩ : ∃ v, before v = c := ⟨(c.1 + 1, c.2), by simp [before]⟩
    have ov : (v.1 + v.2) % 2 = 1 := by simp only [before] at o; omega
    have at_white : ∀ p : Cell, (p.1 + p.2) % 2 = 1 → ∀ q : Cell,
        before v ∈ ({p, q} : Finset Cell) → before v = q := by
      intro p hp q h
      rcases Finset.mem_insert.1 h with h | h
      · rw [h] at o; exact absurd hp o
      · exact Finset.mem_singleton.1 h
    have back : ∀ p : Cell, before v = before p → v = p := by
      intro p h
      simp only [before, Prod.mk.injEq] at h
      ext <;> omega
    have arr : ∀ p s, before v = white p s → go p [s] = v := by
      intro p s h
      simp only [before, white, Prod.mk.injEq] at h
      ext <;> omega
    by_cases vis : Visited π v
    · obtain ⟨q, s, m, g⟩ := arrives hc vis
      refine ⟨dom q s, ⟨(mem_tilingOf hπ).2 (Or.inl ⟨q, s, m, rfl⟩), ?_⟩, ?_⟩
      · simp [dom, white, g, before]
      · rintro d ⟨hd, cd⟩
        rcases (mem_tilingOf hπ).1 hd with ⟨p, s', m', rfl⟩ | ⟨p, -, op, nv, rfl⟩
        · have := arr p s' (at_white p m'.odd _ cd)
          obtain ⟨rfl, rfl⟩ := one_origin hπ m m' (g.trans this.symm)
          rfl
        · obtain rfl := back p (at_white p op _ cd)
          exact absurd vis nv
    · refine ⟨{v, before v}, ⟨(mem_tilingOf hπ).2
        (Or.inr ⟨v, right_inside hπ hc ov vis, ov, vis, rfl⟩), by simp⟩, ?_⟩
      rintro d ⟨hd, cd⟩
      rcases (mem_tilingOf hπ).1 hd with ⟨p, s', m', rfl⟩ | ⟨p, -, op, nv, rfl⟩
      · have := arr p s' (at_white p m'.odd _ cd)
        exact absurd (this ▸ m'.next) vis
      · obtain rfl := back p (at_white p op _ cd)
        rfl

end

end Arche.Lessons.Tilings.Aztec
