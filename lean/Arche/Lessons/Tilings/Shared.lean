import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Domino tilings: the definitions shared by the files of this folder

A cell `(x, y)` is the unit square `[x, x+1] × [y, y+1]`; it is black if `x + y` is even.
A region is a finite set of cells. A tiling is a finite set of dominoes (pairs of
neighbouring cells) inside the region such that every cell of the region lies in exactly one.
-/

namespace Arche.Lessons.Tilings.Shared

/-- A unit square of the plane, named by its lower left corner. -/
abbrev Cell := ℤ × ℤ

/-- The black squares of the chessboard. -/
def Black (c : Cell) : Prop := (c.1 + c.2) % 2 = 0

instance : DecidablePred Black := fun c => inferInstanceAs (Decidable ((c.1 + c.2) % 2 = 0))

/-- Neighbours in a row. -/
def RowAdj (c d : Cell) : Prop := c.2 = d.2 ∧ (d.1 = c.1 + 1 ∨ c.1 = d.1 + 1)

/-- Neighbours in a column. -/
def ColAdj (c d : Cell) : Prop := c.1 = d.1 ∧ (d.2 = c.2 + 1 ∨ c.2 = d.2 + 1)

instance (c d : Cell) : Decidable (RowAdj c d) := by unfold RowAdj; infer_instance
instance (c d : Cell) : Decidable (ColAdj c d) := by unfold ColAdj; infer_instance

/-- Neighbours: two different cells with a common side. -/
def Adj (c d : Cell) : Prop := RowAdj c d ∨ ColAdj c d

instance (c d : Cell) : Decidable (Adj c d) := by unfold Adj; infer_instance

/-- A domino is a pair of neighbouring cells. -/
def IsDomino (d : Finset Cell) : Prop := ∃ a b, Adj a b ∧ d = {a, b}

/-- A tiling of `R`: dominoes inside `R`, and each cell of `R` lies in exactly one of them. -/
structure IsTiling (R : Finset Cell) (T : Finset (Finset Cell)) : Prop where
  domino : ∀ d ∈ T, IsDomino d
  inside : ∀ d ∈ T, d ⊆ R
  cover : ∀ c ∈ R, ∃! d, d ∈ T ∧ c ∈ d

/-- The two lying dominoes of the `2 × 2` block with lower left cell `a`. -/
def lying (a : Cell) : Finset (Finset Cell) :=
  {{a, (a.1 + 1, a.2)}, {(a.1, a.2 + 1), (a.1 + 1, a.2 + 1)}}

/-- The two upright dominoes of the `2 × 2` block with lower left cell `a`. -/
def upright (a : Cell) : Finset (Finset Cell) :=
  {{a, (a.1, a.2 + 1)}, {(a.1 + 1, a.2), (a.1 + 1, a.2 + 1)}}

/-- `T'` arises from `T` by one flip: the two parallel dominoes that cover a `2 × 2` block
are replaced by the two in the other direction. -/
def Flip (T T' : Finset (Finset Cell)) : Prop :=
  ∃ a, (lying a ⊆ T ∧ T' = (T \ lying a) ∪ upright a) ∨
    (upright a ⊆ T ∧ T' = (T \ upright a) ∪ lying a)

theorem pair_eq {a b c d : Cell} :
    ({a, b} : Finset Cell) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj]
  push_cast
  exact Set.pair_eq_pair_iff

theorem Adj.symm {a b : Cell} (h : Adj a b) : Adj b a := by
  unfold Adj RowAdj ColAdj at *; omega

theorem Adj.ne {a b : Cell} (h : Adj a b) : a ≠ b := by
  rintro rfl; unfold Adj RowAdj ColAdj at h; omega

theorem Adj.black {a b : Cell} (h : Adj a b) : Black a ↔ ¬ Black b := by
  unfold Adj RowAdj ColAdj at h; unfold Black; omega

namespace IsTiling

variable {R : Finset Cell} {T T' : Finset (Finset Cell)}

theorem adj (h : IsTiling R T) {a b : Cell} (hab : ({a, b} : Finset Cell) ∈ T) : Adj a b := by
  obtain ⟨c, d, hcd, he⟩ := h.domino _ hab
  rcases pair_eq.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcd
  · exact hcd.symm

theorem partner (h : IsTiling R T) {c : Cell} (hc : c ∈ R) :
    ∃ d, ({c, d} : Finset Cell) ∈ T := by
  obtain ⟨e, ⟨he, hce⟩, -⟩ := h.cover c hc
  obtain ⟨a, b, -, rfl⟩ := h.domino e he
  rcases Finset.mem_insert.1 hce with rfl | hb
  · exact ⟨b, he⟩
  · obtain rfl := Finset.mem_singleton.1 hb
    exact ⟨a, by rwa [Finset.pair_comm]⟩

theorem eq_of_mem (h : IsTiling R T) {c : Cell} {d e : Finset Cell}
    (hd : d ∈ T) (he : e ∈ T) (cd : c ∈ d) (ce : c ∈ e) : d = e :=
  (h.cover c (h.inside d hd cd)).unique ⟨hd, cd⟩ ⟨he, ce⟩

theorem partner_unique (h : IsTiling R T) {c d e : Cell}
    (hd : ({c, d} : Finset Cell) ∈ T) (he : ({c, e} : Finset Cell) ∈ T) : d = e := by
  have := h.eq_of_mem (c := c) hd he (by simp) (by simp)
  rcases pair_eq.1 this with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

theorem left_mem (h : IsTiling R T) {a b : Cell} (hd : ({a, b} : Finset Cell) ∈ T) : a ∈ R :=
  h.inside _ hd (by simp)

theorem right_mem (h : IsTiling R T) {a b : Cell} (hd : ({a, b} : Finset Cell) ∈ T) : b ∈ R :=
  h.inside _ hd (by simp)

/-- A tiling contained in another one is equal to it. -/
theorem eq_of_subset (h : IsTiling R T) (h' : IsTiling R T') (hs : T ⊆ T') : T = T' := by
  refine Finset.Subset.antisymm hs fun d hd => ?_
  obtain ⟨a, b, -, rfl⟩ := h'.domino d hd
  obtain ⟨c, hc⟩ := h.partner (h'.left_mem hd)
  rwa [← h'.partner_unique (hs hc) hd]

/-- Replacing two dominoes `{a,b}`, `{c,d}` by `{a,c}`, `{b,d}` gives a tiling again. -/
theorem exchange (h : IsTiling R T) {a b c d : Cell} (hab : ({a, b} : Finset Cell) ∈ T)
    (hcd : ({c, d} : Finset Cell) ∈ T) (hac : Adj a c) (hbd : Adj b d) (hne : a ≠ d) :
    IsTiling R ((T \ {{a, b}, {c, d}}) ∪ {{a, c}, {b, d}}) := by
  have ha := h.left_mem hab
  have hb := h.right_mem hab
  have hc := h.left_mem hcd
  have hd := h.right_mem hcd
  have nab := (h.adj hab).ne
  have ncd := (h.adj hcd).ne
  have nac := hac.ne
  have nbd := hbd.ne
  have nbc : b ≠ c := by
    rintro rfl
    exact hne (h.partner_unique (by rwa [Finset.pair_comm]) hcd)
  have key : ∀ x e, e ∈ T → x ∈ e → (x = a ∨ x = b ∨ x = c ∨ x = d) →
      e = {a, b} ∨ e = {c, d} := by
    rintro x e he hx (rfl | rfl | rfl | rfl)
    · exact Or.inl (h.eq_of_mem he hab hx (by simp))
    · exact Or.inl (h.eq_of_mem he hab hx (by simp))
    · exact Or.inr (h.eq_of_mem he hcd hx (by simp))
    · exact Or.inr (h.eq_of_mem he hcd hx (by simp))
  constructor
  · intro e he
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | rfl | rfl
    · exact h.domino e he.1
    · exact ⟨_, _, hac, rfl⟩
    · exact ⟨_, _, hbd, rfl⟩
  · intro e he
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | rfl | rfl
    · exact h.inside e he.1
    · simp [Finset.insert_subset_iff, ha, hc]
    · simp [Finset.insert_subset_iff, hb, hd]
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : x = a ∨ x = c
    · refine ⟨{a, c}, ⟨by simp, by simpa using h1⟩, ?_⟩
      rintro e ⟨⟨he, hn⟩ | rfl | rfl, hxe⟩
      · exact absurd (key x e he hxe (by tauto)) hn
      · rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases h1 with rfl | rfl <;> rcases hxe with rfl | rfl <;> contradiction
    by_cases h2 : x = b ∨ x = d
    · refine ⟨{b, d}, ⟨by simp, by simpa using h2⟩, ?_⟩
      rintro e ⟨⟨he, hn⟩ | rfl | rfl, hxe⟩
      · exact absurd (key x e he hxe (by tauto)) hn
      · exact absurd (by simpa using hxe) h1
      · rfl
    obtain ⟨e, ⟨he, hxe⟩, hu⟩ := h.cover x hx
    refine ⟨e, ⟨Or.inl ⟨he, ?_⟩, hxe⟩, ?_⟩
    · rintro (rfl | rfl) <;> simp at hxe <;> tauto
    · rintro e' ⟨⟨he', -⟩ | rfl | rfl, hxe'⟩
      · exact hu e' ⟨he', hxe'⟩
      · exact absurd (by simpa using hxe') h1
      · exact absurd (by simpa using hxe') h2

/-- A flip of a tiling is a tiling. -/
theorem flip (h : IsTiling R T) (hf : Flip T T') : IsTiling R T' := by
  obtain ⟨⟨x, y⟩, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ := hf
  · refine h.exchange (hs (by simp [lying])) (hs (by simp [lying])) ?_ ?_ (by simp) <;>
      simp [Adj, RowAdj, ColAdj]
  · refine h.exchange (hs (by simp [upright])) (hs (by simp [upright])) ?_ ?_ (by simp) <;>
      simp [Adj, RowAdj, ColAdj]

end IsTiling

theorem lying_disjoint_upright (a : Cell) : Disjoint (lying a) (upright a) := by
  obtain ⟨x, y⟩ := a
  simp [lying, upright, pair_eq]

/-- In a tiling, a flip is undone by a flip. -/
theorem Flip.symm {R : Finset Cell} {T T' : Finset (Finset Cell)} (h : IsTiling R T)
    (hf : Flip T T') : Flip T' T := by
  -- a domino of the other direction meets a domino of the block, so it is not in `T`
  have aux : ∀ (A B : Finset (Finset Cell)), Disjoint A B → A ⊆ T →
      (∀ e ∈ B, ∃ d ∈ A, ∃ c, c ∈ d ∧ c ∈ e) → T = (((T \ A) ∪ B) \ B) ∪ A := by
    intro A B hAB hA hm
    have hB : Disjoint T B := by
      rw [Finset.disjoint_left]
      intro e he heB
      obtain ⟨d, hd, c, hc, hc'⟩ := hm e heB
      have := h.eq_of_mem (hA hd) he hc hc'
      exact Finset.disjoint_left.1 hAB (this ▸ hd) heB
    ext e
    have h1 : e ∈ T → e ∉ B := fun h => Finset.disjoint_left.1 hB h
    have h2 : e ∈ A → e ∈ T := fun h => hA h
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  obtain ⟨a, ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ := hf
  · refine ⟨a, Or.inr ⟨Finset.subset_union_right,
      aux _ _ (lying_disjoint_upright a) hs ?_⟩⟩
    intro e he
    refine ⟨{a, (a.1 + 1, a.2)}, by simp [lying], ?_⟩
    simp only [upright, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨a, by simp, by simp⟩
    · exact ⟨(a.1 + 1, a.2), by simp, by simp⟩
  · refine ⟨a, Or.inl ⟨Finset.subset_union_right,
      aux _ _ (lying_disjoint_upright a).symm hs ?_⟩⟩
    intro e he
    refine ⟨{a, (a.1, a.2 + 1)}, by simp [upright], ?_⟩
    simp only [lying, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨a, by simp, by simp⟩
    · exact ⟨(a.1, a.2 + 1), by simp, by simp⟩

end Arche.Lessons.Tilings.Shared
