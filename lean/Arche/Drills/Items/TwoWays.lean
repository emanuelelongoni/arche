import Arche.Lessons.First.W9Counting.Table
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Drills.Items.TwoWays

open Finset Arche.Lessons.First.W9Counting.Table

/-!
Certificates for the drills of `library/drills/dev.comb.tally.double-count.two-ways.yaml`.

A table has a finite set `X` of rows, a finite set `Y` of columns and a set `R ⊆ X × Y` of marks.
`row Y R x` is the number of marks in the row `x`, `col X R y` the number of marks in the column `y`,
and `average` is the sum divided by the number of summands.
-/

/-- If every row has exactly `a` marks, there are `a` times as many marks as rows. -/
lemma marks_of_rows {α β : Type*} [DecidableEq α] [DecidableEq β] {X : Finset α} {Y : Finset β}
    {R : Finset (α × β)} (hR : R ⊆ X ×ˢ Y) {a : ℕ} (ha : ∀ x ∈ X, row Y R x = a) :
    #R = a * #X := by
  rw [← sum_row hR, sum_congr rfl ha, sum_const, smul_eq_mul, mul_comm]

/-- If every column has exactly `b` marks, there are `b` times as many marks as columns. -/
lemma marks_of_cols {α β : Type*} [DecidableEq α] [DecidableEq β] {X : Finset α} {Y : Finset β}
    {R : Finset (α × β)} (hR : R ⊆ X ×ˢ Y) {b : ℕ} (hb : ∀ y ∈ Y, col X R y = b) :
    #R = b * #Y := by
  rw [← sum_col hR, sum_congr rfl hb, sum_const, smul_eq_mul, mul_comm]

/-! ### Where is the table? -/

/-- Drill `dev.comb.tally.double-count.two-ways/averages-at-a-ball`. If `40` leaders danced with `6`
different followers on average, then `240` pairs danced together, and `60` followers danced with `4`
different leaders on average, whoever danced with whom. Such balls exist. -/
theorem averages_at_a_ball :
    (∀ (α β : Type*) [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β)
      (R : Finset (α × β)), R ⊆ X ×ˢ Y → #X = 40 → #Y = 60 → average X (row Y R) = 6 →
      #R = 240 ∧ average Y (col X R) = 4) ∧
    (∃ (X Y : Finset ℕ) (R : Finset (ℕ × ℕ)), R ⊆ X ×ˢ Y ∧ #X = 40 ∧ #Y = 60 ∧
      average X (row Y R) = 6) := by
  constructor
  · intro α β _ _ X Y R hR hX hY h
    rw [(averages hR).1, hX, div_eq_iff (by norm_num)] at h
    have hM : (#R : ℚ) = 240 := by rw [h]; norm_num
    refine ⟨by exact_mod_cast hM, ?_⟩
    rw [(averages hR).2, hM, hY]
    norm_num
  · let R : Finset (ℕ × ℕ) := range 40 ×ˢ range 6
    have hR : R ⊆ range 40 ×ˢ range 60 :=
      product_subset_product_right (range_subset_range.2 (by norm_num))
    refine ⟨range 40, range 60, R, hR, card_range _, card_range _, ?_⟩
    rw [(averages hR).1, card_product, card_range, card_range]
    norm_num

/-- If `f` takes every value exactly `d ≥ 1` times on a finite set, there are `d` times as many
elements as values. -/
lemma card_of_fibres {A V : Type*} [Finite A] (f : A → V) {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ v, Nat.card {x // f x = v} = d) : Nat.card A = d * Nat.card V := by
  have surj : Function.Surjective f := fun v => by
    have : Nonempty {x // f x = v} := (Nat.card_pos_iff.1 (by rw [h v]; omega)).1
    exact ⟨this.some.1, this.some.2⟩
  have : Finite V := Finite.of_surjective f surj
  have : Fintype V := Fintype.ofFinite V
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, sum_congr rfl fun v _ => h v,
    sum_const, card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- Drill `dev.comb.tally.double-count.two-ways/football`. The pieces are `12` pentagons and `20`
hexagons; the corners of a piece with `s` sides are numbered by `Fin s`, and so are its edges. They have
`180` corners and `180` edges. For all maps `f` from the corners of the pieces to the corners of the ball
and `g` from the edges of the pieces to the seams, if every corner of the ball is met by exactly three
and every seam by exactly two, the ball has `60` corners and `90` seams. -/
theorem football (P : Type*) [Fintype P] (sides : P → ℕ)
    (two_kinds : ∀ p, sides p = 5 ∨ sides p = 6)
    (pentagons : #{p | sides p = 5} = 12) (hexagons : #{p | sides p = 6} = 20) :
    Nat.card (Σ p, Fin (sides p)) = 180 ∧
    (∀ (V : Type*) (f : (Σ p, Fin (sides p)) → V),
      (∀ v, Nat.card {c // f c = v} = 3) → Nat.card V = 60) ∧
    (∀ (S : Type*) (g : (Σ p, Fin (sides p)) → S),
      (∀ s, Nat.card {e // g e = s} = 2) → Nat.card S = 90) := by
  have total : Nat.card (Σ p, Fin (sides p)) = 180 := by
    have split : ∀ p, sides p =
        (if sides p = 5 then 5 else 0) + if sides p = 6 then 6 else 0 := by
      intro p
      rcases two_kinds p with h | h <;> simp [h]
    rw [Nat.card_sigma, sum_congr rfl fun p _ => Nat.card_fin (sides p),
      sum_congr rfl fun p _ => split p, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
      sum_const, pentagons, hexagons]
    norm_num
  refine ⟨total, fun V f h => ?_, fun S g h => ?_⟩
  · have := card_of_fibres f (by norm_num) h
    omega
  · have := card_of_fibres g (by norm_num) h
    omega

/-! ### Is it possible? -/

/-- Student `s` joins the clubs `3s`, `3s + 1`, `3s + 2`, counted modulo the number `n` of clubs. -/
def joins (n : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ range 40 ×ˢ range n | ∃ j < 3, p.2 = (3 * p.1 + j) % n}

/-- Drill `dev.comb.tally.double-count.two-ways/students-and-clubs`. With `40` students, each in at
least `3` clubs, there are at least `120` marks; if no club has more than `12` members, there are at
least `10` clubs. Ten are enough, with every student in exactly `3` clubs and exactly `12` members in
every club. If every student is in exactly `3` clubs and every club has exactly `8` members, there are
`120` marks and `15` clubs, and this is possible. -/
theorem students_and_clubs :
    (∀ (α β : Type*) [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β)
      (R : Finset (α × β)), R ⊆ X ×ˢ Y → #X = 40 → (∀ x ∈ X, 3 ≤ row Y R x) →
      120 ≤ #R ∧ ((∀ y ∈ Y, col X R y ≤ 12) → #R ≤ 12 * #Y ∧ 10 ≤ #Y)) ∧
    (∃ (X Y : Finset ℕ) (R : Finset (ℕ × ℕ)), R ⊆ X ×ˢ Y ∧ #X = 40 ∧ #Y = 10 ∧
      (∀ x ∈ X, row Y R x = 3) ∧ ∀ y ∈ Y, col X R y = 12) ∧
    (∀ (α β : Type*) [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β)
      (R : Finset (α × β)), R ⊆ X ×ˢ Y → #X = 40 → (∀ x ∈ X, row Y R x = 3) →
      (∀ y ∈ Y, col X R y = 8) → #R = 120 ∧ #Y = 15) ∧
    (∃ (X Y : Finset ℕ) (R : Finset (ℕ × ℕ)), R ⊆ X ×ˢ Y ∧ #X = 40 ∧ #Y = 15 ∧
      (∀ x ∈ X, row Y R x = 3) ∧ ∀ y ∈ Y, col X R y = 8) := by
  refine ⟨fun α β _ _ X Y R hR hX h3 => ?_, ?_, fun α β _ _ X Y R hR hX h3 h8 => ?_, ?_⟩
  · have many : 120 ≤ #R := by
      rw [← sum_row hR]
      calc 120 = #X • 3 := by rw [hX]; rfl
        _ ≤ _ := card_nsmul_le_sum _ _ _ h3
    refine ⟨many, fun h12 => ?_⟩
    have few : #R ≤ 12 * #Y := by
      rw [← sum_col hR, mul_comm]
      exact sum_le_card_nsmul _ _ _ h12
    exact ⟨few, by omega⟩
  · refine ⟨range 40, range 10, joins 10, filter_subset _ _, card_range _, card_range _, ?_⟩
    decide +kernel
  · have h1 := marks_of_rows hR h3
    have h2 := marks_of_cols hR h8
    omega
  · refine ⟨range 40, range 15, joins 15, filter_subset _ _, card_range _, card_range _, ?_⟩
    decide +kernel

/-- A plan of walks: `w i` is the group of the walk `i`. Every group has three people, and any two
people walk together exactly once. -/
def IsPlan {A I : Type*} (w : I → Finset A) : Prop :=
  (∀ i, #(w i) = 3) ∧ ∀ a b, a ≠ b → ∃! i, a ∈ w i ∧ b ∈ w i

/-- One person `p` meets two others on each of their walks, so the number of others is even. -/
lemma even_others {A I : Type*} [Fintype A] {w : I → Finset A} (h : IsPlan w) (p : A) :
    Even (Fintype.card A - 1) := by
  classical
  obtain ⟨three, once⟩ := h
  -- the walk with `p` on which each of the others is met
  choose walk met only using fun b : {b // b ≠ p} => once p b b.2.symm
  have fibre : ∀ i ∈ univ.image walk, #{b | walk b = i} = 2 := by
    intro i hi
    obtain ⟨b, -, rfl⟩ := mem_image.1 hi
    have two : #((w (walk b)).erase p) = 2 := by rw [card_erase_of_mem (met b).1, three]
    rw [← two]
    refine card_bij (fun c _ => c.1) (fun c hc => ?_) (fun _ _ _ _ e => Subtype.ext e) fun c hc => ?_
    · rw [← (mem_filter.1 hc).2]
      exact mem_erase.2 ⟨c.2, (met c).2⟩
    · obtain ⟨ne, mem⟩ := mem_erase.1 hc
      exact ⟨⟨c, ne⟩, mem_filter.2 ⟨mem_univ _, (only ⟨c, ne⟩ _ ⟨(met b).1, mem⟩).symm⟩, rfl⟩
  have others : Fintype.card {b // b ≠ p} = Fintype.card A - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← others, ← card_univ, card_eq_sum_card_image walk, sum_congr rfl fibre, sum_const,
    smul_eq_mul]
  exact even_two.mul_left _

/-- Drill `dev.comb.tally.double-count.two-ways/walks-in-threes`. For eight people there is no plan of
walks, with any number of walks: seven others would have to be met in twos, and `7` is odd. For seven
people there is a plan with seven walks. -/
theorem walks_in_threes :
    (∀ (A I : Type*) [Fintype A], Fintype.card A = 8 → ¬ ∃ w : I → Finset A, IsPlan w) ∧
    ¬ Even 7 ∧
    (∃ w : Fin 7 → Finset (Fin 7), IsPlan w) := by
  refine ⟨fun A I _ hA ⟨w, hw⟩ => ?_, by decide, ?_⟩
  · obtain ⟨p⟩ : Nonempty A := Fintype.card_pos_iff.1 (by omega)
    have := even_others hw p
    rw [hA] at this
    exact absurd this (by decide)
  · refine ⟨fun i => {i, i + 1, i + 3}, ?_⟩
    unfold IsPlan ExistsUnique
    decide

/-! ### What is certain? -/

/-- A statement `Q` about the numbers of marks in the columns is certain if it holds for every table
with `12` columns, any finite set of rows and altogether `100` marks. -/
def Certain (Q : (Fin 12 → ℕ) → Prop) : Prop :=
  ∀ (α : Type) [DecidableEq α] (X : Finset α) (R : Finset (α × Fin 12)),
    R ⊆ X ×ˢ univ → #R = 100 → Q (col X R)

/-- Drill `dev.comb.tally.double-count.two-ways/hundred-marks`. Options 0, 1 and 4 are certain, options 2
and 3 are not. The average lies between `8` and `9`. All marks may lie in one column; then no column has
`8`, and only one has `9` or more. -/
theorem hundred_marks :
    Certain (fun c => ∃ y, 9 ≤ c y) ∧
    Certain (fun c => ∃ y, c y ≤ 8) ∧
    ¬ Certain (fun c => ∃ y, c y = 8) ∧
    ¬ Certain (fun c => ∃ y z, y ≠ z ∧ 9 ≤ c y ∧ 9 ≤ c z) ∧
    Certain (fun c => ¬ ∀ y z, c y = c z) ∧
    ((8 : ℚ) < 100 / 12 ∧ (100 / 12 : ℚ) < 9 ∧ 12 * 8 = 96 ∧ 12 * 9 = 108) ∧
    (∃ (X : Finset ℕ) (R : Finset (ℕ × Fin 12)), R ⊆ X ×ˢ univ ∧ #R = 100 ∧
      col X R 0 = 100 ∧ ∀ y, y ≠ 0 → col X R y = 0) := by
  have one : ∃ (X : Finset ℕ) (R : Finset (ℕ × Fin 12)), R ⊆ X ×ˢ univ ∧ #R = 100 ∧
      col X R 0 = 100 ∧ ∀ y, y ≠ 0 → col X R y = 0 := by
    refine ⟨range 100, range 100 ×ˢ {0}, product_subset_product_right (subset_univ _), by simp,
      ?_, fun y hy => ?_⟩
    · rw [col, filter_true_of_mem fun x hx => by simpa using hx, card_range]
    · simp [col, hy.symm]
  have total : ∀ (α : Type) [DecidableEq α] (X : Finset α) (R : Finset (α × Fin 12)),
      R ⊆ X ×ˢ univ → #R = 100 → ∑ y, col X R y = 100 := fun α _ X R hR h => (sum_col hR).trans h
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, one⟩
  · intro α _ X R hR h
    by_contra! small
    have := sum_le_card_nsmul univ (col X R) 8 fun y _ => Nat.le_of_lt_succ (small y)
    rw [total α X R hR h] at this
    simp at this
  · intro α _ X R hR h
    by_contra! large
    have := card_nsmul_le_sum univ (col X R) 9 fun y _ => large y
    rw [total α X R hR h] at this
    simp at this
  · intro h
    obtain ⟨X, R, hR, hM, h0, hy⟩ := one
    obtain ⟨y, e⟩ := h ℕ X R hR hM
    by_cases c : y = 0
    · subst c; omega
    · have := hy y c; omega
  · intro h
    obtain ⟨X, R, hR, hM, -, hy⟩ := one
    obtain ⟨y, z, ne, h1, h2⟩ := h ℕ X R hR hM
    by_cases c : y = 0
    · have := hy z fun e => ne (c.trans e.symm); omega
    · have := hy y c; omega
  · intro α _ X R hR h same
    have := total α X R hR h
    rw [sum_congr rfl fun y _ => same y 0, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at this
    omega

/-- A pack of cards: a card has one of four suits and one of thirteen values. -/
abbrev Card := Fin 4 × Fin 13

/-- Drill `dev.comb.tally.double-count.two-ways/draw-cards`. `17` is the smallest number `n` such that
among any `n` cards of the pack there are at least five of the same suit, and `27` the smallest such that
there are at least three of the same value. Some `16` cards have four from each suit, and some `26` cards
have two of each value. -/
theorem draw_cards :
    Fintype.card Card = 52 ∧
    IsLeast {n | n ≤ 52 ∧ ∀ S : Finset Card, #S = n → ∃ s, 5 ≤ #{c ∈ S | c.1 = s}} 17 ∧
    IsLeast {n | n ≤ 52 ∧ ∀ S : Finset Card, #S = n → ∃ v, 3 ≤ #{c ∈ S | c.2 = v}} 27 ∧
    (∃ S : Finset Card, #S = 16 ∧ ∀ s, #{c ∈ S | c.1 = s} = 4) ∧
    (∃ S : Finset Card, #S = 26 ∧ ∀ v, #{c ∈ S | c.2 = v} = 2) := by
  have h16 : ∃ S : Finset Card, #S = 16 ∧ ∀ s, #{c ∈ S | c.1 = s} = 4 :=
    ⟨({c | c.2.val < 4} : Finset Card), by decide +kernel⟩
  have h26 : ∃ S : Finset Card, #S = 26 ∧ ∀ v, #{c ∈ S | c.2 = v} = 2 :=
    ⟨({c | c.1.val < 2} : Finset Card), by decide +kernel⟩
  refine ⟨by simp, ⟨⟨by norm_num, fun S hS => ?_⟩, fun n hn => ?_⟩,
    ⟨⟨by norm_num, fun S hS => ?_⟩, fun n hn => ?_⟩, h16, h26⟩
  · obtain ⟨s, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := S)
      (t := (univ : Finset (Fin 4))) (f := Prod.fst) (n := 4) (fun _ _ => mem_univ _) (by simp [hS])
    exact ⟨s, h⟩
  · by_contra! small
    obtain ⟨S, hS, h⟩ := h16
    obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (s := S) (n := n) (by omega)
    obtain ⟨s, hs⟩ := hn.2 T cT
    have := card_le_card (filter_subset_filter (fun c : Card => c.1 = s) hT)
    have := h s
    omega
  · obtain ⟨v, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := S)
      (t := (univ : Finset (Fin 13))) (f := Prod.snd) (n := 2) (fun _ _ => mem_univ _) (by simp [hS])
    exact ⟨v, h⟩
  · by_contra! small
    obtain ⟨S, hS, h⟩ := h26
    obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (s := S) (n := n) (by omega)
    obtain ⟨v, hv⟩ := hn.2 T cT
    have := card_le_card (filter_subset_filter (fun c : Card => c.2 = v) hT)
    have := h v
    omega

/-! ### Two ways for one set -/

/-- Drill `dev.comb.tally.double-count.two-ways/tell-it-differently`. The two sums are `84 = C(9, 3)` and
`192 = 6 · 2 ^ 5`. Of `5` women and `4` men, `C(9, 3)` teams of `3` can be chosen, `C(5, i) C(4, 3 - i)` of
them with `i` women, for `i = 0, 1, 2, 3`. The teams from six people with a captain, sorted by their
size `k`, are `k C(6, k)`; every person is the captain of `2 ^ 5` teams; there are `192`. -/
theorem tell_it_differently :
    (Nat.choose 5 0 * Nat.choose 4 3 + Nat.choose 5 1 * Nat.choose 4 2 +
      Nat.choose 5 2 * Nat.choose 4 1 + Nat.choose 5 3 * Nat.choose 4 0 = 84 ∧
      Nat.choose 9 3 = 84) ∧
    (1 * Nat.choose 6 1 + 2 * Nat.choose 6 2 + 3 * Nat.choose 6 3 + 4 * Nat.choose 6 4 +
      5 * Nat.choose 6 5 + 6 * Nat.choose 6 6 = 192 ∧ 6 * 2 ^ 5 = 192) ∧
    -- the teams of three: `Fin 5` are the women, `Fin 4` the men
    (let teams := powersetCard 3 (univ : Finset (Fin 5 ⊕ Fin 4));
      #teams = Nat.choose 9 3 ∧
      ∀ i ∈ range 4, #{T ∈ teams | #{x ∈ T | x.isLeft} = i} =
        Nat.choose 5 i * Nat.choose 4 (3 - i)) ∧
    -- the teams with a captain
    (let captained := ({p | p.2 ∈ p.1} : Finset (Finset (Fin 6) × Fin 6));
      #captained = 192 ∧
      (∀ p ∈ captained, 1 ≤ #p.1 ∧ #p.1 ≤ 6) ∧
      (∀ k ∈ Icc 1 6, #{p ∈ captained | #p.1 = k} = k * Nat.choose 6 k) ∧
      ∀ x, #{p ∈ captained | p.2 = x} = 2 ^ 5) := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> decide +kernel

/-! ### Without end -/

/-- Drill `dev.comb.tally.double-count.two-ways/two-in-each-row`. Mark in the row `n` the columns `2n` and
`2n + 1`. Every row has exactly two marks and every column exactly one, in the row `k / 2` rounded down.
With finitely many rows and columns there are twice as many columns as rows. -/
theorem two_in_each_row :
    (∃ R : ℕ → ℕ → Prop, (∀ n, Nat.card {k // R n k} = 2) ∧ ∀ k, Nat.card {n // R n k} = 1) ∧
    (∀ n k : ℕ, (k = 2 * n ∨ k = 2 * n + 1) ↔ n = k / 2) ∧
    (∀ (α β : Type*) [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β)
      (R : Finset (α × β)), R ⊆ X ×ˢ Y → (∀ x ∈ X, row Y R x = 2) → (∀ y ∈ Y, col X R y = 1) →
      #Y = 2 * #X) := by
  refine ⟨⟨fun n k => k = 2 * n ∨ k = 2 * n + 1, fun n => ?_, fun k => ?_⟩, by omega,
    fun α β _ _ X Y R hR h2 h1 => ?_⟩
  · have : Nat.card ({2 * n, 2 * n + 1} : Set ℕ) = 2 := by
      rw [Nat.card_coe_set_eq, Set.ncard_pair (by omega)]
    exact this
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩, ⟨k / 2, by omega⟩⟩
  · have := marks_of_rows hR h2
    have := marks_of_cols hR h1
    omega

end Arche.Drills.Items.TwoWays
