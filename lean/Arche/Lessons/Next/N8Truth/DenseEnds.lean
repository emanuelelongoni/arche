import Arche.Lessons.Next.N8Truth.RationalReal

/-!
# Two questions that decide all others

Certificate for `x.logic.truth.dense-ends.solution`. The language of `<`, the sentences for dense total
orders and their models are taken from `RationalReal.lean`.
-/

namespace Arche.Lessons.Next.N8Truth.DenseEnds

open Function
open Arche.Lessons.Next.N8Truth.Renaming (isSentence_not)
open Arche.Lessons.Next.N8Truth.ModelExists (consistent_of_model)
open Arche.Lessons.First.W1Sentences Syntax Rules Symmetry
open Arche.Lessons.First.W1Sentences.Quantifiers (ordLang lt same free_lt free_same hasLeast
  holds_hasLeast)
open Arche.Lessons.Next.N8Truth.Lists Arche.Lessons.Next.N8Truth.OneCountable
open Arche.Lessons.Next.N8Truth.RationalReal (str denseOrder sentences_denseOrder denseOrder_iff
  iso_iff countable_ordLang)
open Arche.Lessons.TruthInStructures

universe u v w w'

/-! ### Step 1: take off the ends -/

section Ends

variable {A : Type u} [LinearOrder A] [DenselyOrdered A] {B : Type v} [LinearOrder B]
  [DenselyOrdered B]

/-- `A'`: the set `A` without its least and its greatest element, as far as there are such. -/
abbrev Inner (A : Type u) [LinearOrder A] : Type u := {x : A // ¬ IsBot x ∧ ¬ IsTop x}

omit [DenselyOrdered A] in
/-- An element between two others is no end. -/
theorem inner_of_between {a b c : A} (h1 : a < c) (h2 : c < b) : ¬ IsBot c ∧ ¬ IsTop c :=
  ⟨fun h => (h a).not_gt h1, fun h => (h b).not_gt h2⟩

instance inner_nonempty [Nontrivial A] : Nonempty (Inner A) := by
  obtain ⟨a, b, hab⟩ := exists_pair_lt A
  obtain ⟨c, h1, h2⟩ := exists_between hab
  exact ⟨⟨c, inner_of_between h1 h2⟩⟩

instance inner_dense : DenselyOrdered (Inner A) := ⟨fun x y h => by
  obtain ⟨c, h1, h2⟩ := exists_between (show x.1 < y.1 from h)
  exact ⟨⟨c, inner_of_between h1 h2⟩, h1, h2⟩⟩

instance inner_noMin : NoMinOrder (Inner A) := ⟨fun m => by
  -- `m` is not the least element of `A`
  obtain ⟨k, hk⟩ : ∃ k, k < m.1 := by simpa [IsBot] using m.2.1
  by_cases hb : IsBot k
  · obtain ⟨c, h1, h2⟩ := exists_between hk
    exact ⟨⟨c, inner_of_between h1 h2⟩, h2⟩
  · exact ⟨⟨k, hb, fun h => (h m.1).not_gt hk⟩, hk⟩⟩

instance inner_noMax : NoMaxOrder (Inner A) := ⟨fun m => by
  obtain ⟨k, hk⟩ : ∃ k, m.1 < k := by simpa [IsTop] using m.2.2
  by_cases hb : IsTop k
  · obtain ⟨c, h1, h2⟩ := exists_between hk
    exact ⟨⟨c, inner_of_between h1 h2⟩, h1⟩
  · exact ⟨⟨k, fun h => (h m.1).not_gt hk, hb⟩, hk⟩⟩

/-! ### Step 2: put them back -/

omit [DenselyOrdered A] in
theorem bot_lt_top [Nontrivial A] {x y : A} (hx : IsBot x) (hy : IsTop y) : x < y := by
  obtain ⟨a, b, hab⟩ := exists_pair_lt A
  exact ((hx a).trans_lt hab).trans_le (hy b)

omit [DenselyOrdered A] in
theorem ne_bot {x y : A} (hx : IsBot x) (hy : ¬ IsBot y) : x < y :=
  lt_of_le_of_ne (hx y) fun e => hy (e ▸ hx)

omit [DenselyOrdered A] in
theorem ne_top {x y : A} (hx : ¬ IsTop x) (hy : IsTop y) : x < y :=
  lt_of_le_of_ne (hy x) fun e => hx (e ▸ hy)

/-- The extended map as a relation: the least element goes to the least, the greatest to the greatest,
and the others are matched by `e`. -/
def Match (e : Inner A ≃o Inner B) (x : A) (y : B) : Prop :=
  (IsBot x ∧ IsBot y) ∨ (IsTop x ∧ IsTop y) ∨ ∃ hx hy, e ⟨x, hx⟩ = ⟨y, hy⟩

omit [DenselyOrdered A] [DenselyOrdered B] in
/-- It respects the order. -/
theorem match_lt [Nontrivial A] [Nontrivial B] (e : Inner A ≃o Inner B) {x x' : A} {y y' : B}
    (h : Match e x y) (h' : Match e x' y') : x < x' ↔ y < y' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
    rcases h' with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
  · exact iff_of_false (k1 x).not_gt (k2 y).not_gt
  · exact iff_of_true (bot_lt_top h1 k1) (bot_lt_top h2 k2)
  · exact iff_of_true (ne_bot h1 k1.1) (ne_bot h2 k2.1)
  · exact iff_of_false (k1 x).not_gt (k2 y).not_gt
  · exact iff_of_false (h1 x').not_gt (h2 y').not_gt
  · exact iff_of_false (h1 x').not_gt (h2 y').not_gt
  · exact iff_of_false (k1 x).not_gt (k2 y).not_gt
  · exact iff_of_true (ne_top h1.2 k1) (ne_top h2.2 k2)
  · have h4 := e.lt_iff_lt (x := ⟨x, h1⟩) (y := ⟨x', k1⟩)
    rw [h3, k3] at h4
    exact h4.symm

/-- Let `A` and `B` be countable and dense, with at least two elements and the same kinds of ends. Then
they are isomorphic: `A'` and `B'` are, by Cantor's theorem, and the ends are sent to the ends. -/
theorem extend [Nontrivial A] [Nontrivial B] [Countable A] [Countable B]
    (hb : (∃ x : A, IsBot x) ↔ ∃ y : B, IsBot y) (ht : (∃ x : A, IsTop x) ↔ ∃ y : B, IsTop y) :
    ∃ h : A → B, IsIso (str A) (str B) h := by
  obtain ⟨e⟩ : Nonempty (Inner A ≃o Inner B) := DenseOrders.backAndForth
  have h1 : ∀ x, ∃ y, Match e x y := by
    intro x
    by_cases hx : IsBot x
    · obtain ⟨y, hy⟩ := hb.1 ⟨x, hx⟩
      exact ⟨y, .inl ⟨hx, hy⟩⟩
    by_cases hx' : IsTop x
    · obtain ⟨y, hy⟩ := ht.1 ⟨x, hx'⟩
      exact ⟨y, .inr (.inl ⟨hx', hy⟩)⟩
    · exact ⟨e ⟨x, hx, hx'⟩, .inr (.inr ⟨⟨hx, hx'⟩, (e ⟨x, hx, hx'⟩).2, rfl⟩)⟩
  have h2 : ∀ y, ∃ x, Match e x y := by
    intro y
    by_cases hy : IsBot y
    · obtain ⟨x, hx⟩ := hb.2 ⟨y, hy⟩
      exact ⟨x, .inl ⟨hx, hy⟩⟩
    by_cases hy' : IsTop y
    · obtain ⟨x, hx⟩ := ht.2 ⟨y, hy'⟩
      exact ⟨x, .inr (.inl ⟨hx, hy'⟩)⟩
    · exact ⟨e.symm ⟨y, hy, hy'⟩, .inr (.inr ⟨(e.symm ⟨y, hy, hy'⟩).2, ⟨hy, hy'⟩,
        e.apply_symm_apply _⟩)⟩
  choose h hh using h1
  have mono : ∀ x x', x < x' ↔ h x < h x' := fun x x' => match_lt e (hh x) (hh x')
  refine ⟨h, iso_iff.2 ⟨⟨fun x x' hxx => ?_, fun y => ?_⟩, mono⟩⟩
  · rcases lt_trichotomy x x' with l | l | l
    · exact absurd ((mono _ _).1 l) hxx.not_lt
    · exact l
    · exact absurd ((mono _ _).1 l) hxx.not_gt
  · obtain ⟨x, hx⟩ := h2 y
    refine ⟨x, le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)⟩
    · exact lt_irrefl x ((match_lt e hx (hh x)).2 l)
    · exact lt_irrefl x ((match_lt e (hh x) hx).2 l)

end Ends

/-! ### The sentences -/

/-- `∃ x ∃ y ¬ x = y`. -/
def two : Formula ordLang := .ex 0 (.ex 1 (same 0 1).not)

/-- `∃ x ∀ y (x = y ∨ y < x)`. -/
def hasGreatest : Formula ordLang := .ex 0 (.all 1 ((same 0 1).or (lt 1 0)))

/-- `T`: a total order with at least two elements, and a third one between any two different ones. -/
def T : Set (Formula ordLang) := insert two denseOrder

/-- An answer to a question: the sentence or its negation. -/
def answer (φ : Formula ordLang) : Bool → Formula ordLang
  | true => φ
  | false => φ.not

/-- `T₁`: the sentences of `T`, and an answer to each of the two questions. -/
def T₁ (l g : Bool) : Set (Formula ordLang) :=
  insert (answer hasLeast l) (insert (answer hasGreatest g) T)

theorem isSentence_hasLeast : IsSentence hasLeast := by
  ext x
  simp only [hasLeast, Formula.free, free_lt, free_same, Set.mem_sdiff, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  tauto

theorem isSentence_hasGreatest : IsSentence hasGreatest := by
  ext x
  simp only [hasGreatest, Formula.free, free_lt, free_same, Set.mem_sdiff, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  tauto

theorem isSentence_answer {φ : Formula ordLang} (hφ : IsSentence φ) : ∀ b, IsSentence (answer φ b)
  | true => hφ
  | false => isSentence_not hφ

theorem sentences_T : Sentences T := by
  refine Set.forall_mem_insert.2 ⟨?_, sentences_denseOrder⟩
  ext x
  simp only [two, Formula.not, Formula.free, free_same, Set.mem_sdiff, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  tauto

theorem sentences_T₁ (l g : Bool) : Sentences (T₁ l g) :=
  Set.forall_mem_insert.2 ⟨isSentence_answer isSentence_hasLeast l,
    Set.forall_mem_insert.2 ⟨isSentence_answer isSentence_hasGreatest g, sentences_T⟩⟩

theorem true_answer {M : Type w} [Nonempty M] {S : Str ordLang M} {φ : Formula ordLang}
    (hφ : IsSentence φ) : ∀ b, True' S (answer φ b) ↔ (True' S φ ↔ b = true)
  | true => by simp [answer]
  | false => by simp [answer, true_not hφ]

theorem true_hasLeast {M : Type w} [Nonempty M] [LinearOrder M] :
    True' (str M) hasLeast ↔ ∃ x : M, IsBot x :=
  ⟨fun h => (holds_hasLeast _).1 (h fun _ => Classical.arbitrary M),
    fun h _ => (holds_hasLeast _).2 h⟩

theorem true_hasGreatest {M : Type w} [Nonempty M] [LinearOrder M] :
    True' (str M) hasGreatest ↔ ∃ x : M, IsTop x := by
  have key : ∀ a : ℕ → M, hasGreatest.Holds (str M) a ↔ ∃ x : M, IsTop x := fun a => by
    simp [hasGreatest, Formula.Holds, IsTop, le_iff_eq_or_lt, eq_comm]
  exact ⟨fun h => (key fun _ => Classical.arbitrary M).1 (h _), fun h a => (key a).2 h⟩

/-- The models of `T`. -/
theorem T_iff {M : Type w} [Nonempty M] (S : Str ordLang M) :
    IsModel S T ↔ ∃ _ : LinearOrder M, S = str M ∧ DenselyOrdered M ∧ Nontrivial M := by
  have key : True' S two ↔ Nontrivial M := by
    have h : ∀ a : ℕ → M, two.Holds S a ↔ ∃ x y : M, x ≠ y := fun a => by
      simp [two, Formula.not, Formula.Holds]
    exact ⟨fun k => ⟨(h fun _ => Classical.arbitrary M).1 (k _)⟩, fun k a => (h a).2 k.1⟩
  rw [T, isModel_insert, denseOrder_iff, key]
  exact ⟨fun ⟨h1, i, h2, h3⟩ => ⟨i, h2, h3, h1⟩, fun ⟨i, h2, h3, h1⟩ => ⟨h1, i, h2, h3⟩⟩

/-- The models of `T₁`. -/
theorem T₁_iff {M : Type w} [Nonempty M] (S : Str ordLang M) (l g : Bool) :
    IsModel S (T₁ l g) ↔ ∃ _ : LinearOrder M, S = str M ∧ DenselyOrdered M ∧ Nontrivial M ∧
      ((∃ x : M, IsBot x) ↔ l = true) ∧ ((∃ x : M, IsTop x) ↔ g = true) := by
  rw [T₁, isModel_insert, isModel_insert, true_answer isSentence_hasLeast,
    true_answer isSentence_hasGreatest, T_iff]
  constructor
  · rintro ⟨h1, h2, i, rfl, h3, h4⟩
    exact ⟨i, rfl, h3, h4, true_hasLeast.symm.trans h1, true_hasGreatest.symm.trans h2⟩
  · rintro ⟨i, rfl, h3, h4, h1, h2⟩
    exact ⟨true_hasLeast.trans h1, true_hasGreatest.trans h2, i, rfl, h3, h4⟩

/-! ### The four intervals -/

/-- `[0,1]`, `[0,1)`, `(0,1]` and `(0,1)` in the rational numbers: `l` says whether `0` belongs to the
interval, and `g` whether `1` does. -/
def interval : Bool → Bool → Set ℚ
  | true, true => Set.Icc 0 1
  | true, false => Set.Ico 0 1
  | false, true => Set.Ioc 0 1
  | false, false => Set.Ioo 0 1

theorem mem_interval (l g : Bool) (q : ℚ) :
    q ∈ interval l g ↔ (0 ≤ q ∧ (q = 0 → l = true)) ∧ q ≤ 1 ∧ (q = 1 → g = true) := by
  have h0 : 0 < q ↔ 0 ≤ q ∧ q ≠ 0 := by rw [lt_iff_le_and_ne, ne_comm]
  have h1 : q < 1 ↔ q ≤ 1 ∧ q ≠ 1 := lt_iff_le_and_ne
  cases l <;> cases g <;> simp [interval, h0, h1]

theorem interior {l g : Bool} {q : ℚ} (h0 : 0 < q) (h1 : q < 1) : q ∈ interval l g :=
  (mem_interval l g q).2 ⟨⟨h0.le, fun h => absurd h h0.ne'⟩, h1.le, fun h => absurd h h1.ne⟩

/-- Each interval is a model of the set `T₁` with the matching answers. -/
theorem interval_model (l g : Bool) :
    Nonempty (interval l g) ∧ IsModel (str (interval l g)) (T₁ l g) := by
  let p : interval l g := ⟨1 / 2, interior (by norm_num) (by norm_num)⟩
  let q : interval l g := ⟨1 / 3, interior (by norm_num) (by norm_num)⟩
  have hne : Nonempty (interval l g) := ⟨p⟩
  have hpq : p ≠ q := fun h => by
    have : (1 / 2 : ℚ) = 1 / 3 := congrArg Subtype.val h
    norm_num at this
  refine ⟨hne, (T₁_iff _ l g).2 ⟨inferInstance, rfl, ⟨fun x y h => ?_⟩, ⟨p, q, hpq⟩, ?_, ?_⟩⟩
  · -- the middle between two elements
    have hx := (mem_interval l g x).1 x.2
    have hy := (mem_interval l g y).1 y.2
    have h' : x.1 < y.1 := h
    refine ⟨⟨(x.1 + y.1) / 2, interior ?_ ?_⟩, ?_, ?_⟩
    · linarith [hx.1.1]
    · linarith [hy.2.1]
    · change x.1 < (x.1 + y.1) / 2; linarith
    · change (x.1 + y.1) / 2 < y.1; linarith
  · constructor
    · rintro ⟨x, hx⟩
      have h := ((mem_interval l g x).1 x.2)
      refine h.1.2 (by_contra fun h0 => ?_)
      have h1 : 0 < x.1 := lt_of_le_of_ne h.1.1 (Ne.symm h0)
      have h2 : x.1 ≤ x.1 / 2 := hx ⟨x.1 / 2, interior (by linarith) (by linarith [h.2.1])⟩
      linarith
    · intro hl
      exact ⟨⟨0, (mem_interval l g 0).2 ⟨⟨le_rfl, fun _ => hl⟩, zero_le_one, by simp⟩⟩,
        fun y => ((mem_interval l g y).1 y.2).1.1⟩
  · constructor
    · rintro ⟨x, hx⟩
      have h := ((mem_interval l g x).1 x.2)
      refine h.2.2 (by_contra fun h0 => ?_)
      have h1 : x.1 < 1 := lt_of_le_of_ne h.2.1 h0
      have h2 : (x.1 + 1) / 2 ≤ x.1 :=
        hx ⟨(x.1 + 1) / 2, interior (by linarith [h.1.1]) (by linarith)⟩
      linarith
    · intro hg
      exact ⟨⟨1, (mem_interval l g 1).2 ⟨⟨zero_le_one, by simp⟩, le_rfl, fun _ => hg⟩⟩,
        fun y => ((mem_interval l g y).1 y.2).2.1⟩

/-! ### The theorem applies -/

/-- The models of `T₁` are infinite, because `A'` is. -/
theorem no_finite_model (l g : Bool) (M : Type w) [Nonempty M] [Finite M] (S : Str ordLang M) :
    ¬ IsModel S (T₁ l g) := by
  intro h
  obtain ⟨_, -, _, _, -, -⟩ := (T₁_iff S l g).1 h
  have : Infinite (Inner M) := NoMaxOrder.infinite
  exact not_finite (Inner M)

/-- Two countable models of `T₁` are isomorphic. -/
theorem countable_iso (l g : Bool) (M : Type w) (N : Type w') [Nonempty M] [Countable M] [Nonempty N]
    [Countable N] (S : Str ordLang M) (S' : Str ordLang N) (h : IsModel S (T₁ l g))
    (h' : IsModel S' (T₁ l g)) : ∃ f : M → N, IsIso S S' f := by
  obtain ⟨_, rfl, _, _, h1, h2⟩ := (T₁_iff S l g).1 h
  obtain ⟨_, rfl, _, _, k1, k2⟩ := (T₁_iff S' l g).1 h'
  exact extend (h1.trans k1.symm) (h2.trans k2.symm)

theorem consistent_T₁ (l g : Bool) : Consistent (T₁ l g) :=
  have := (interval_model l g).1
  consistent_of_model (interval_model l g).2

/-- `logic.truth.one-countable` for `T₁`. -/
theorem decided (l g : Bool) :
    (∀ φ : Formula ordLang, IsSentence φ →
      (Derives (T₁ l g) φ ∨ Derives (T₁ l g) φ.not) ∧
        ¬ (Derives (T₁ l g) φ ∧ Derives (T₁ l g) φ.not)) ∧
    ∀ (M : Type w) (N : Type w') [Nonempty M] [Nonempty N] (S : Str ordLang M) (S' : Str ordLang N),
      IsModel S (T₁ l g) → IsModel S' (T₁ l g) →
        ∀ φ : Formula ordLang, IsSentence φ → (True' S φ ↔ True' S' φ) :=
  one_countable countable_ordLang (sentences_T₁ l g) (consistent_T₁ l g)
    (fun M _ _ S => no_finite_model l g M S) fun M N _ _ _ _ S S' => countable_iso l g M N S S'

/-- A model of `T` gives one answer to each of the two questions. -/
theorem answers {M : Type w} [Nonempty M] {S : Str ordLang M} (h : IsModel S T) :
    ∃ l g, IsModel S (T₁ l g) := by
  classical
  refine ⟨decide (True' S hasLeast), decide (True' S hasGreatest), ?_⟩
  rw [T₁, isModel_insert, isModel_insert, true_answer isSentence_hasLeast,
    true_answer isSentence_hasGreatest]
  exact ⟨by simp, by simp, h⟩

/-- Certifies `x.logic.truth.dense-ends.solution`. Here `T₁ l g` is `T` with the answers `l` and `g` to
the questions for a least and a greatest element.
* The models of `T` are the dense total orders with at least two elements, and those of `T₁ l g` are the
  ones with the ends that `l` and `g` prescribe.
* (a) `T₁ l g` is consistent, and exactly one of `φ` and `¬φ` is derivable from it, for each sentence `φ`.
* (b) For each model of `T`, of any size, there is exactly one among the four intervals `[0,1]`, `[0,1)`,
  `(0,1]` and `(0,1)` of rational numbers that has the same true sentences. -/
theorem dense_ends :
    ((∀ (M : Type w) [Nonempty M] (S : Str ordLang M), IsModel S T ↔
      ∃ _ : LinearOrder M, S = str M ∧ DenselyOrdered M ∧ Nontrivial M) ∧
    ∀ (l g : Bool) (M : Type w) [Nonempty M] (S : Str ordLang M), IsModel S (T₁ l g) ↔
      ∃ _ : LinearOrder M, S = str M ∧ DenselyOrdered M ∧ Nontrivial M ∧
        ((∃ x : M, IsBot x) ↔ l = true) ∧ ((∃ x : M, IsTop x) ↔ g = true)) ∧
    (∀ l g, Sentences (T₁ l g) ∧ Consistent (T₁ l g) ∧ ∀ φ : Formula ordLang, IsSentence φ →
      (Derives (T₁ l g) φ ∨ Derives (T₁ l g) φ.not) ∧
        ¬ (Derives (T₁ l g) φ ∧ Derives (T₁ l g) φ.not)) ∧
    (interval true true = Set.Icc 0 1 ∧ interval true false = Set.Ico 0 1 ∧
      interval false true = Set.Ioc 0 1 ∧ interval false false = Set.Ioo 0 1) ∧
    ∀ (M : Type w) [Nonempty M] (S : Str ordLang M), IsModel S T →
      ∃! p : Bool × Bool, ∀ φ : Formula ordLang, IsSentence φ →
        (True' S φ ↔ True' (str (interval p.1 p.2)) φ) := by
  refine ⟨⟨fun M _ S => T_iff S, fun l g M _ S => T₁_iff S l g⟩,
    fun l g => ⟨sentences_T₁ l g, consistent_T₁ l g, (decided.{0, 0} l g).1⟩,
    ⟨rfl, rfl, rfl, rfl⟩, fun M _ S hS => ?_⟩
  -- Step 3
  obtain ⟨l, g, h⟩ := answers hS
  have := (interval_model l g).1
  refine ⟨(l, g), (decided l g).2 M (interval l g) S _ h (interval_model l g).2, ?_⟩
  -- another interval gives another answer to one of the two questions
  rintro ⟨l', g'⟩ H
  have := (interval_model l' g').1
  have h1 := isModel_insert.1 h
  have h2 := isModel_insert.1 h1.2
  have k1 := isModel_insert.1 (interval_model l' g').2
  have k2 := isModel_insert.1 k1.2
  rw [true_answer isSentence_hasLeast] at h1 k1
  rw [true_answer isSentence_hasGreatest] at h2 k2
  have e1 : l' = true ↔ l = true := k1.1.symm.trans ((H _ isSentence_hasLeast).symm.trans h1.1)
  have e2 : g' = true ↔ g = true := k2.1.symm.trans ((H _ isSentence_hasGreatest).symm.trans h2.1)
  exact Prod.ext (Bool.eq_iff_iff.2 e1) (Bool.eq_iff_iff.2 e2)

end Arche.Lessons.Next.N8Truth.DenseEnds
