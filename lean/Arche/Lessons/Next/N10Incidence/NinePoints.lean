import Arche.Lessons.Next.N10Incidence.RichLines
import Mathlib.Data.ZMod.Basic

/-! geo.incidence.eg-nine-points: nine points in the real plane and in the plane modulo three. -/

noncomputable section
open Finset
namespace Arche.Lessons.Next.N10Incidence.NinePoints

open Arche.Lessons.Probabilistic.Incidences (Point IsLine)
open RichLines (line_unique)

/-- The nine pairs, read as the points of `𝔽₃²`. -/
abbrev G := ZMod 3 × ZMod 3

/-- The same pair on paper: the point of the real plane with the coordinates `0, 1, 2`. -/
def paper (z : G) : Point := ((z.1.val : ℝ), (z.2.val : ℝ))

open scoped Classical in
/-- The points among the nine that lie on a line of the real plane. -/
def trace (ℓ : Set Point) : Finset G := univ.filter fun z => paper z ∈ ℓ

/-- The pairs of two of the nine points. -/
abbrev pairs : Finset (Finset G) := powersetCard 2 univ

/-- The three rows, the three columns and the two diagonals on paper. -/
def eightLines : Set (Set Point) :=
  {ℓ | (∃ j : ZMod 3, ℓ = {p | p.2 = (j.val : ℝ)}) ∨ (∃ i : ZMod 3, ℓ = {p | p.1 = (i.val : ℝ)}) ∨
    ℓ = {p | p.1 = p.2} ∨ ℓ = {p | p.1 + p.2 = 2}}

/-- Their points. -/
abbrev row (j : ZMod 3) : Finset G := univ.filter fun z => z.2 = j
abbrev column (i : ZMod 3) : Finset G := univ.filter fun z => z.1 = i
abbrev diag : Finset G := univ.filter fun z => z.1.val = z.2.val
abbrev diag' : Finset G := univ.filter fun z => z.1.val + z.2.val = 2
abbrev eight : Finset (Finset G) := univ.image row ∪ univ.image column ∪ {diag, diag'}

/-- The other pairs: those on none of the eight lines. -/
abbrev others : Finset (Finset G) := pairs.filter fun s => ∀ e ∈ eight, ¬ s ⊆ e

lemma paper_inj : Function.Injective paper := by
  intro z w h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (ZMod.val_injective 3 (by exact_mod_cast h1))
    (ZMod.val_injective 3 (by exact_mod_cast h2))

lemma mem_trace {ℓ : Set Point} {z : G} : z ∈ trace ℓ ↔ paper z ∈ ℓ := by simp [trace]

/-! ### On paper -/

lemma trace_row (j : ZMod 3) : trace {p | p.2 = (j.val : ℝ)} = row j := by
  ext z
  simp only [mem_trace, paper, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Nat.cast_inj]
  exact (ZMod.val_injective 3).eq_iff

lemma trace_column (i : ZMod 3) : trace {p | p.1 = (i.val : ℝ)} = column i := by
  ext z
  simp only [mem_trace, paper, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Nat.cast_inj]
  exact (ZMod.val_injective 3).eq_iff

lemma trace_diag : trace {p | p.1 = p.2} = diag := by
  ext z
  simp only [mem_trace, paper, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Nat.cast_inj]

lemma trace_diag' : trace {p | p.1 + p.2 = 2} = diag' := by
  ext z
  simp only [mem_trace, paper, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
  exact_mod_cast Iff.rfl

lemma eight_isLine {ℓ : Set Point} (h : ℓ ∈ eightLines) : IsLine ℓ := by
  rcases h with ⟨j, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl
  · exact ⟨0, 1, j.val, by norm_num, by ext; simp⟩
  · exact ⟨1, 0, i.val, by norm_num, by ext; simp⟩
  · refine ⟨1, -1, 0, by norm_num, ?_⟩
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · exact ⟨1, 1, 2, by norm_num, by ext; simp⟩

lemma trace_eight {ℓ : Set Point} (h : ℓ ∈ eightLines) : trace ℓ ∈ eight := by
  simp only [eight, mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  rcases h with ⟨j, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl
  · exact Or.inl (Or.inl ⟨j, (trace_row j).symm⟩)
  · exact Or.inl (Or.inr ⟨i, (trace_column i).symm⟩)
  · exact Or.inr (Or.inl trace_diag)
  · exact Or.inr (Or.inr trace_diag')

lemma exists_eight {e : Finset G} (h : e ∈ eight) : ∃ ℓ ∈ eightLines, trace ℓ = e := by
  simp only [eight, mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton] at h
  rcases h with (⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl
  · exact ⟨_, Or.inl ⟨j, rfl⟩, trace_row j⟩
  · exact ⟨_, Or.inr (Or.inl ⟨i, rfl⟩), trace_column i⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), trace_diag⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), trace_diag'⟩

/-- Two lines with two common points among the nine are equal. -/
lemma eq_of_two {ℓ m : Set Point} (hℓ : IsLine ℓ) (hm : IsLine m) {s : Finset G}
    (hs : 2 ≤ s.card) (h1 : s ⊆ trace ℓ) (h2 : s ⊆ trace m) : ℓ = m := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hs
  exact line_unique hℓ hm (paper_inj.ne hab) (mem_trace.mp (h1 ha)) (mem_trace.mp (h1 hb))
    (mem_trace.mp (h2 ha)) (mem_trace.mp (h2 hb))

/-- The points of the nine on the line through `a` and `b`, by a calculation with integers. -/
abbrev join (a b : G) : Finset G := univ.filter fun c =>
  ((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) =
    ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val)

/-- Two of the points lie on a line of the plane, and its points among the nine are `join a b`. -/
lemma exists_line {a b : G} (hab : a ≠ b) : ∃ ℓ, IsLine ℓ ∧ trace ℓ = join a b := by
  refine ⟨{p | ((b.1.val : ℝ) - a.1.val) * (p.2 - a.2.val) =
    ((b.2.val : ℝ) - a.2.val) * (p.1 - a.1.val)}, ⟨-((b.2.val : ℝ) - a.2.val),
    (b.1.val : ℝ) - a.1.val, ((b.1.val : ℝ) - a.1.val) * a.2.val -
      ((b.2.val : ℝ) - a.2.val) * a.1.val, ?_, ?_⟩, ?_⟩
  · by_contra! h
    exact hab (paper_inj (Prod.ext (by simp only [paper]; linarith [h.2])
      (by simp only [paper]; linarith [h.1])))
  · ext p
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · ext c
    simp only [mem_trace, paper, Set.mem_ofPred_eq, join, mem_filter, mem_univ, true_and]
    exact_mod_cast Iff.rfl

/-- The nine points on the line of two of them: one of the eight, or only these two. -/
lemma join_cases : ∀ a b : G, a ≠ b → join a b ∈ eight ∨ join a b = {a, b} := by decide +kernel

lemma mem_join (a b : G) : {a, b} ⊆ join a b := by
  intro c hc
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl <;> simp [join, mul_comm]

/-- Every line other than the eight contains at most two of the points. -/
lemma at_most_two {ℓ : Set Point} (hℓ : IsLine ℓ) (h : ℓ ∉ eightLines) : (trace ℓ).card ≤ 2 := by
  by_contra! h3
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (trace ℓ).card by omega)
  obtain ⟨m, hm, e⟩ := exists_line hab
  have : ℓ = m := eq_of_two hℓ hm (card_pair hab).ge (by simp [insert_subset_iff, ha, hb])
    (e ▸ mem_join a b)
  subst this
  rcases join_cases a b hab with c | c
  · obtain ⟨m, h1, h2⟩ := exists_eight c
    have : ℓ = m := eq_of_two hℓ (eight_isLine h1) (s := trace ℓ) (by omega) (Subset.refl _)
      (by rw [h2, e])
    exact h (this ▸ h1)
  · rw [e, c, card_pair hab] at h3
    omega

lemma eight_three : ∀ e ∈ eight, e.card = 3 ∧ (powersetCard 2 e).card = 3 := by decide +kernel

/-- The eight lines are exactly the lines with three of the points. -/
lemma three_iff {ℓ : Set Point} : (IsLine ℓ ∧ (trace ℓ).card = 3) ↔ ℓ ∈ eightLines := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    have := at_most_two h1 h
    omega
  · intro h
    exact ⟨eight_isLine h, (eight_three _ (trace_eight h)).1⟩

lemma eightLines_card : eightLines.ncard = 8 := by
  have b : Set.BijOn trace eightLines (eight : Set (Finset G)) :=
    ⟨fun ℓ h => mem_coe.mpr (trace_eight h),
      fun ℓ h m hm e => eq_of_two (eight_isLine h) (eight_isLine hm) (s := trace ℓ)
        (by rw [(eight_three _ (trace_eight h)).1]; omega) (Subset.refl _) e.subset,
      fun e h => exists_eight (mem_coe.mp h)⟩
  rw [b.ncard_eq, Set.ncard_coe_finset]
  decide +kernel

/-- `36` pairs, `24` of them on the eight lines, and `12` others. -/
lemma pair_numbers : pairs.card = 36 ∧ (pairs.filter fun s => ∃ e ∈ eight, s ⊆ e).card = 24 ∧
    others.card = 12 := by decide +kernel

/-- The other `12` pairs lie on `12` lines with exactly two points. -/
lemma others_bij : Set.BijOn trace {ℓ | IsLine ℓ ∧ (trace ℓ).card = 2} (others : Set (Finset G)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ℓ ⟨h1, h2⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h2⟩, ?_⟩)
    intro e he hs
    obtain ⟨m, hm, rfl⟩ := exists_eight he
    have : ℓ = m := eq_of_two h1 (eight_isLine hm) h2.ge (Subset.refl _) hs
    rw [this, (eight_three _ he).1] at h2
    omega
  · rintro ℓ ⟨h1, h2⟩ m ⟨h3, _⟩ e
    exact eq_of_two h1 h3 h2.ge (Subset.refl _) e.subset
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hs)
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp h1).2
    obtain ⟨ℓ, hℓ, e⟩ := exists_line hab
    have c := (join_cases a b hab).resolve_left fun c => h2 _ c (mem_join a b)
    exact ⟨ℓ, ⟨hℓ, by rw [e, c, card_pair hab]⟩, e.trans c⟩

/-- The line through `(0,0)` and `(1,2)`. -/
lemma example_line : IsLine {p : Point | p.2 = 2 * p.1} ∧
    trace {p | p.2 = 2 * p.1} = {(0, 0), (1, 2)} := by
  constructor
  · refine ⟨2, -1, 0, by norm_num, ?_⟩
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · have d : (univ.filter fun z : G => z.2.val = 2 * z.1.val) = {(0, 0), (1, 2)} := by
      decide +kernel
    rw [← d]
    ext z
    simp only [mem_trace, paper, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
    exact_mod_cast Iff.rfl

/-! ### Modulo three -/

/-- The line `u x + v y = w` of `𝔽₃²`. -/
abbrev line3 (u v w : ZMod 3) : Finset G := univ.filter fun z => u * z.1 + v * z.2 = w

/-- The lines of `𝔽₃²`. -/
abbrev lines3 : Finset (Finset G) :=
  ((univ : Finset (ZMod 3 × ZMod 3 × ZMod 3)).filter fun t => t.1 ≠ 0 ∨ t.2.1 ≠ 0).image
    fun t => line3 t.1 t.2.1 t.2.2

/-- The four new lines. -/
abbrev four : Finset (Finset G) :=
  {{(0, 0), (1, 2), (2, 1)}, {(1, 0), (0, 1), (2, 2)}, {(1, 0), (2, 1), (0, 2)},
    {(2, 0), (0, 1), (1, 2)}}

lemma line3_card : ∀ ℓ ∈ lines3, ℓ.card = 3 := by decide +kernel

lemma line3_unique : ∀ a b : G, a ≠ b → ∃! ℓ, ℓ ∈ lines3 ∧ a ∈ ℓ ∧ b ∈ ℓ := by
  have ex : ∀ a b : G, a ≠ b → ∃ ℓ ∈ lines3, a ∈ ℓ ∧ b ∈ ℓ := by decide +kernel
  have un : ∀ ℓ ∈ lines3, ∀ m ∈ lines3, ℓ ≠ m → (ℓ ∩ m).card ≤ 1 := by decide +kernel
  intro a b hab
  obtain ⟨ℓ, h1, h2, h3⟩ := ex a b hab
  refine ⟨ℓ, ⟨h1, h2, h3⟩, fun m ⟨k1, k2, k3⟩ => ?_⟩
  by_contra hne
  have := un m k1 ℓ h1 hne
  have := one_lt_card.mpr ⟨a, mem_inter.mpr ⟨k2, h2⟩, b, mem_inter.mpr ⟨k3, h3⟩, hab⟩
  omega

/-- There are `36 / 3` lines: each pair is on one line, and each line has three pairs. -/
lemma lines3_card : lines3.card = 12 := by
  have e : pairs = lines3.biUnion fun ℓ => powersetCard 2 ℓ := by
    ext s
    simp only [mem_biUnion]
    constructor
    · intro h
      obtain ⟨-, h2⟩ := mem_powersetCard.mp h
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      obtain ⟨ℓ, ⟨h1, ha, hb⟩, _⟩ := line3_unique a b hab
      exact ⟨ℓ, h1, mem_powersetCard.mpr ⟨by simp [insert_subset_iff, ha, hb], h2⟩⟩
    · rintro ⟨ℓ, _, h⟩
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp h).2⟩
  have disj : (lines3 : Set (Finset G)).PairwiseDisjoint fun ℓ => powersetCard 2 ℓ := by
    intro ℓ h1 m h2 hne
    refine disjoint_left.mpr fun s s1 s2 => hne ?_
    obtain ⟨t1, c⟩ := mem_powersetCard.mp s1
    have t2 := (mem_powersetCard.mp s2).1
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp c
    exact (line3_unique a b hab).unique ⟨h1, t1 (by simp), t1 (by simp)⟩
      ⟨h2, t2 (by simp), t2 (by simp)⟩
  have c : pairs.card = ∑ ℓ ∈ lines3, 3 := by
    rw [e, card_biUnion disj]
    refine sum_congr rfl fun ℓ h => ?_
    rw [card_powersetCard, line3_card ℓ h]; rfl
  rw [pair_numbers.1, sum_const, smul_eq_mul] at c
  omega

/-- The twelve lines are the eight from above and the four new ones, with their equations. -/
lemma lines3_list : lines3 = eight ∪ four ∧ Disjoint eight four ∧ four.card = 4 ∧
    four = {line3 1 1 0, line3 1 1 1, line3 1 (-1) 1, line3 1 (-1) 2} := by decide +kernel

/-- Each of the four lines contains three of the `12` other pairs, and each of these pairs lies on
exactly one of the four. -/
lemma bent : (∀ ℓ ∈ four, (others.filter (· ⊆ ℓ)).card = 3) ∧
    ∀ s ∈ others, (four.filter (s ⊆ ·)).card = 1 := by decide +kernel

/-- geo.incidence.eg-nine-points. On paper: nine points, `36` pairs. The rows, the columns and the
two diagonals are eight lines, and they are exactly the lines with three of the points; each contains
three pairs, so `24` pairs are used. Every other line contains at most two of the points, and the
other `12` pairs are exactly the pairs on the `12` lines with exactly two points; one of these goes
through `(0,0)` and `(1,2)`. Modulo three: every line has three points, two points lie on exactly
one line, there are `12` lines, namely the eight from above and the four listed ones, and each of the
four contains three of the `12` other pairs, each of which lies on exactly one of the four. -/
theorem nine_points :
    (Function.Injective paper ∧ Fintype.card G = 9 ∧
      Set.range paper = {p | (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2)} ∧
      pairs.card = 36) ∧
    (eightLines.ncard = 8 ∧ {ℓ | IsLine ℓ ∧ (trace ℓ).card = 3} = eightLines ∧
      (∀ ℓ ∈ eightLines, (powersetCard 2 (trace ℓ)).card = 3) ∧
      trace '' eightLines = (eight : Set (Finset G)) ∧
      (pairs.filter fun s => ∃ e ∈ eight, s ⊆ e).card = 24) ∧
    (∀ ℓ, IsLine ℓ → ℓ ∉ eightLines → (trace ℓ).card ≤ 2) ∧
    (others.card = 12 ∧ {ℓ | IsLine ℓ ∧ (trace ℓ).card = 2}.ncard = 12 ∧
      Set.BijOn trace {ℓ | IsLine ℓ ∧ (trace ℓ).card = 2} (others : Set (Finset G)) ∧
      ∃ ℓ, IsLine ℓ ∧ trace ℓ = {(0, 0), (1, 2)}) ∧
    ((∀ ℓ ∈ lines3, ℓ.card = 3) ∧ (∀ a b : G, a ≠ b → ∃! ℓ, ℓ ∈ lines3 ∧ a ∈ ℓ ∧ b ∈ ℓ) ∧
      lines3.card = 12) ∧
    (lines3 = eight ∪ four ∧ Disjoint eight four ∧ four.card = 4 ∧
      four = {line3 1 1 0, line3 1 1 1, line3 1 (-1) 1, line3 1 (-1) 2}) ∧
    (∀ ℓ ∈ four, (others.filter (· ⊆ ℓ)).card = 3) ∧
      ∀ s ∈ others, (four.filter (s ⊆ ·)).card = 1 := by
  refine ⟨⟨paper_inj, by decide +kernel, ?_, pair_numbers.1⟩,
    ⟨eightLines_card, Set.ext fun ℓ => three_iff,
      fun ℓ h => (eight_three _ (trace_eight h)).2, ?_, pair_numbers.2.1⟩,
    fun ℓ => at_most_two, ⟨pair_numbers.2.2, ?_, others_bij, _, example_line⟩,
    ⟨line3_card, line3_unique, lines3_card⟩, lines3_list, bent⟩
  · have v : ∀ x : ℝ, (∃ i : ZMod 3, (i.val : ℝ) = x) ↔ (x = 0 ∨ x = 1 ∨ x = 2) := by
      intro x
      constructor
      · rintro ⟨i, rfl⟩
        have : ∀ i : ZMod 3, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by decide
        exact_mod_cast this i
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by exact_mod_cast (by decide : (0 : ZMod 3).val = 0)⟩
        · exact ⟨1, by exact_mod_cast (by decide : (1 : ZMod 3).val = 1)⟩
        · exact ⟨2, by exact_mod_cast (by decide : (2 : ZMod 3).val = 2)⟩
    ext p
    change (∃ z, paper z = p) ↔
      ((p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2))
    rw [← v, ← v]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z.1, rfl⟩, ⟨z.2, rfl⟩⟩
    · rintro ⟨⟨i, h1⟩, ⟨j, h2⟩⟩
      exact ⟨(i, j), Prod.ext h1 h2⟩
  · ext e
    constructor
    · rintro ⟨ℓ, h, rfl⟩; exact mem_coe.mpr (trace_eight h)
    · intro h; exact exists_eight (mem_coe.mp h)
  · rw [others_bij.ncard_eq, Set.ncard_coe_finset]; exact pair_numbers.2.2

end Arche.Lessons.Next.N10Incidence.NinePoints
