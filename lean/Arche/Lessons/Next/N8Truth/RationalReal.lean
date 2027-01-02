import Arche.Lessons.First.W1Sentences.Quantifiers
import Arche.Lessons.Next.N8Truth.OneCountable
import Arche.Lessons.TruthInStructures.DenseOrders
import Arche.Lessons.TruthInStructures.FalseDense

/-!
# The rational and the real numbers agree on every sentence about their order

Certificate for `logic.truth.eg-rational-real`. The sentences that say that `<` is a dense total order are
used in `DenseEnds.lean` too.
-/

namespace Arche.Lessons.Next.N8Truth.RationalReal

open Function
open Arche.Lessons.Next.N8Truth.ModelExists (consistent_of_model)
open Arche.Lessons.First.W1Sentences Syntax Rules Symmetry
open Arche.Lessons.Next.N8Truth.Lists Arche.Lessons.Next.N8Truth.OneCountable
open Arche.Lessons.First.W1Sentences.Quantifiers (ordLang LtSymbol lt same isDense free_lt free_same
  holds_isDense)
open Arche.Lessons.TruthInStructures

universe u v w w'

/-- A set with an order as a structure for the language of `<`. -/
abbrev str (M : Type w) [LT M] : Str ordLang M := Quantifiers.ordStr M

/-! ### Dense total orders -/

/-- `∀ x ¬ x < x`. -/
def irreflexive : Formula ordLang := .all 0 (lt 0 0).not

/-- `∀ x ∀ y ∀ z (x < y → (y < z → x < z))`. -/
def transitive : Formula ordLang := .all 0 (.all 1 (.all 2 ((lt 0 1).imp ((lt 1 2).imp (lt 0 2)))))

/-- `∀ x ∀ y (x < y ∨ (x = y ∨ y < x))`. -/
def total : Formula ordLang := .all 0 (.all 1 ((lt 0 1).or ((same 0 1).or (lt 1 0))))

/-- The sentences that say that `<` is a total order and that there is a third element between any two
different ones. -/
def denseOrder : Set (Formula ordLang) := {irreflexive, transitive, total, isDense}

/-- `∀ x ∃ y x < y`. -/
def larger : Formula ordLang := .all 0 (.ex 1 (lt 0 1))

/-- `∀ x ∃ y y < x`. -/
def smaller : Formula ordLang := .all 0 (.ex 1 (lt 1 0))

/-- The axioms `T` of the example. -/
def T : Set (Formula ordLang) := insert larger (insert smaller denseOrder)

theorem sentences_denseOrder : Sentences denseOrder := by
  rintro φ (rfl | rfl | rfl | rfl) <;> ext x <;>
    simp only [irreflexive, transitive, total, isDense, Formula.not, Formula.free, free_lt, free_same,
      Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false] <;> tauto

theorem sentences_T : Sentences T := by
  refine Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_insert.2 ⟨?_, sentences_denseOrder⟩⟩ <;> ext x <;>
    simp only [larger, smaller, Formula.free, free_lt, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false] <;> tauto

theorem finite_T : T.Finite := by simp [T, denseOrder]

theorem countable_ordLang : CountableLanguage ordLang := by
  refine ⟨fun _ => inferInstanceAs (Countable Empty), fun k => ?_⟩
  have : Subsingleton (ordLang.Rel k) := ⟨fun a b => by cases a; cases b; rfl⟩
  infer_instance

/-- Every structure for this language comes from a relation `<`. -/
theorem eq_str {M : Type w} (S : Str ordLang M) :
    S = @str M ⟨fun x y => ![x, y] ∈ S.rel LtSymbol.lt⟩ := by
  obtain ⟨f, r⟩ := S
  unfold str Quantifiers.ordStr
  congr 1
  · funext k g; exact nomatch g
  · funext k R
    cases R
    ext p
    have h : p = ![p 0, p 1] := by funext i; fin_cases i <;> rfl
    exact Eq.to_iff (congrArg (fun q => q ∈ r LtSymbol.lt) h)

/-- The models of `denseOrder` are the dense total orders. -/
theorem denseOrder_iff {M : Type w} [Nonempty M] (S : Str ordLang M) :
    IsModel S denseOrder ↔ ∃ _ : LinearOrder M, S = str M ∧ DenselyOrdered M := by
  classical
  constructor
  · intro h
    let l : LT M := ⟨fun x y => ![x, y] ∈ S.rel LtSymbol.lt⟩
    have e : S = str M := eq_str S
    rw [e] at h
    let a : ℕ → M := fun _ => Classical.arbitrary M
    have h1 : ∀ x : M, ¬ x < x := by
      simpa [irreflexive, Formula.not, Formula.Holds] using h irreflexive (by simp [denseOrder]) a
    have h2 : ∀ x y z : M, x < y → y < z → x < z := by
      simpa [transitive, Formula.Holds] using h transitive (by simp [denseOrder]) a
    have h3 : ∀ x y : M, x < y ∨ x = y ∨ y < x := by
      simpa [total, Formula.Holds] using h total (by simp [denseOrder]) a
    have h4 : ∀ x y : M, x < y → ∃ z, x < z ∧ z < y := by
      simpa [isDense, Formula.Holds] using h isDense (by simp [denseOrder]) a
    have : IsStrictTotalOrder M (· < ·) :=
      { irrefl := h1, trans := h2, trichotomous := fun x y p q => ((h3 x y).resolve_left p).resolve_right q }
    exact ⟨linearOrderOfSTO (· < ·), e, ⟨h4⟩⟩
  · rintro ⟨i, rfl, hd⟩
    rintro φ (rfl | rfl | rfl | rfl) a
    · simp [irreflexive, Formula.not, Formula.Holds]
    · simpa [transitive, Formula.Holds] using fun x y z : M => lt_trans (a := x) (b := y) (c := z)
    · simpa [total, Formula.Holds] using fun x y : M => lt_trichotomy x y
    · simpa [isDense, Formula.Holds] using fun x y : M => exists_between (a₁ := x) (a₂ := y)

/-- The models of `T` are the dense total orders without ends. -/
theorem T_iff {M : Type w} [Nonempty M] (S : Str ordLang M) :
    IsModel S T ↔ ∃ _ : LinearOrder M, S = str M ∧ DenselyOrdered M ∧ NoMaxOrder M ∧ NoMinOrder M := by
  rw [T, isModel_insert, isModel_insert, denseOrder_iff]
  constructor
  · rintro ⟨h1, h2, i, rfl, hd⟩
    have h1' : ∀ x : M, ∃ y, x < y := by
      simpa [larger, Formula.Holds] using h1 fun _ => Classical.arbitrary M
    have h2' : ∀ x : M, ∃ y, y < x := by
      simpa [smaller, Formula.Holds] using h2 fun _ => Classical.arbitrary M
    exact ⟨i, rfl, hd, ⟨h1'⟩, ⟨h2'⟩⟩
  · rintro ⟨i, rfl, hd, hM, hm⟩
    refine ⟨fun a => ?_, fun a => ?_, i, rfl, hd⟩
    · simpa [larger, Formula.Holds] using fun x : M => exists_gt x
    · simpa [smaller, Formula.Holds] using fun x : M => exists_lt x

/-- Isomorphisms of ordered sets as structures are the bijections that respect `<` both ways. -/
theorem iso_iff {A : Type w} {B : Type w'} [LT A] [LT B] {h : A → B} :
    IsIso (str A) (str B) h ↔ Bijective h ∧ ∀ x y, x < y ↔ h x < h y := by
  constructor
  · exact fun hh => ⟨hh.bij, fun x y => hh.map_rel LtSymbol.lt ![x, y]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f => (nomatch f), fun R m => ?_⟩
    cases R
    exact h2 (m 0) (m 1)

theorem iso_iff_orderIso {A : Type w} {B : Type w'} [LinearOrder A] [LinearOrder B] :
    (∃ h, IsIso (str A) (str B) h) ↔ Nonempty (A ≃o B) := by
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨h1, h2⟩ := iso_iff.1 hh
    exact ⟨⟨Equiv.ofBijective h h1, fun {x y} => by
      rw [← not_lt, ← not_lt]; exact not_congr (h2 y x).symm⟩⟩
  · rintro ⟨e⟩
    exact ⟨e, iso_iff.2 ⟨e.bijective, fun x y => e.lt_iff_lt.symm⟩⟩

/-! ### Everything is decided -/

/-- A model of `T` is not finite, since every element has a larger one. -/
theorem no_finite_model (M : Type w) [Nonempty M] [Finite M] (S : Str ordLang M) :
    ¬ IsModel S T := by
  intro h
  obtain ⟨i, -, -, hM, -⟩ := (T_iff S).1 h
  obtain ⟨x, hx⟩ := Finite.exists_max (id : M → M)
  obtain ⟨y, hy⟩ := exists_gt x
  exact (hx y).not_gt hy

/-- Two countable models are isomorphic, by Cantor's theorem. -/
theorem countable_iso (M : Type w) (N : Type w') [Nonempty M] [Countable M] [Nonempty N] [Countable N]
    (S : Str ordLang M) (S' : Str ordLang N) (h : IsModel S T) (h' : IsModel S' T) :
    ∃ f : M → N, IsIso S S' f := by
  obtain ⟨i, rfl, _, _, _⟩ := (T_iff S).1 h
  obtain ⟨j, rfl, _, _, _⟩ := (T_iff S').1 h'
  exact iso_iff_orderIso.2 DenseOrders.backAndForth

theorem model_of_order (M : Type w) [LinearOrder M] [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M]
    [Nonempty M] : IsModel (str M) T :=
  (T_iff _).2 ⟨inferInstance, rfl, inferInstance, inferInstance, inferInstance⟩

theorem consistent_T : Consistent T := consistent_of_model (model_of_order ℚ)

/-- `logic.truth.one-countable` for `T`. -/
theorem decided :
    (∀ φ : Formula ordLang, IsSentence φ →
      (Derives T φ ∨ Derives T φ.not) ∧ ¬ (Derives T φ ∧ Derives T φ.not)) ∧
    ∀ (M : Type w) (N : Type w') [Nonempty M] [Nonempty N] (S : Str ordLang M) (S' : Str ordLang N),
      IsModel S T → IsModel S' T → ∀ φ : Formula ordLang, IsSentence φ → (True' S φ ↔ True' S' φ) :=
  one_countable countable_ordLang sentences_T consistent_T
    (fun M _ _ S => no_finite_model M S) fun M N _ _ _ _ S S' => countable_iso M N S S'

/-! ### Three models -/

/-- `ℝ` without `0`. -/
abbrev Punctured : Type := FalseDense.P

instance : DenselyOrdered Punctured := FalseDense.dense
instance : NoMinOrder Punctured := FalseDense.lower
instance : NoMaxOrder Punctured := FalseDense.upper
instance : Nonempty Punctured := ⟨⟨1, one_ne_zero⟩⟩

theorem uncountable_punctured : Uncountable Punctured := by
  rw [← Cardinal.aleph0_lt_mk_iff, FalseDense.punctured.2.2.2.2.2.2.1, Cardinal.mk_real]
  exact Cardinal.aleph0_lt_continuum

/-- An uncountable set is not the image of `ℚ`. -/
theorem rat_not_iso {M : Type} [LT M] [Uncountable M] : ¬ ∃ h, IsIso (str ℚ) (str M) h :=
  fun ⟨_, hh⟩ => not_countable (α := M) hh.bij.surjective.countable

/-- Every non-empty set that has an upper bound has a least upper bound. -/
def LeastUpperBounds (M : Type w) [Preorder M] : Prop :=
  ∀ s : Set M, s.Nonempty → BddAbove s → ∃ x, IsLUB s x

theorem real_lub : LeastUpperBounds ℝ := fun _ h1 h2 => ⟨_, isLUB_csSup h1 h2⟩

/-- The rational numbers below `√2` have no least upper bound in `ℚ`. -/
theorem rat_no_lub : ¬ LeastUpperBounds ℚ := by
  intro H
  have h0 : (0 : ℝ) < √2 := by positivity
  obtain ⟨b, hb⟩ := exists_rat_gt (√2)
  obtain ⟨x, hx⟩ := H {q : ℚ | (q : ℝ) < √2} ⟨0, by simp⟩
    ⟨b, fun q (hq : (q : ℝ) < √2) => by exact_mod_cast (hq.trans hb).le⟩
  rcases lt_trichotomy (x : ℝ) (√2) with h | h | h
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    have h3 : q ≤ x := hx.1 h2
    exact absurd (show x < q by exact_mod_cast h1) h3.not_gt
  · exact irrational_sqrt_two ⟨x, h⟩
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    have h3 : x ≤ q := hx.2 fun r (hr : (r : ℝ) < √2) => by exact_mod_cast (hr.trans h1).le
    exact absurd (show q < x by exact_mod_cast h2) h3.not_gt

/-- The negative numbers have no least upper bound in `ℝ` without `0`. -/
theorem punctured_no_lub : ¬ LeastUpperBounds Punctured := by
  intro H
  obtain ⟨x, hx⟩ := H FalseDense.negatives ⟨⟨-1, by simp⟩, show (-1 : ℝ) < 0 by norm_num⟩
    ⟨⟨1, by simp⟩, fun y hy => show y.val ≤ 1 from (lt_trans hy zero_lt_one).le⟩
  exact FalseDense.noSup x hx

/-- Certifies `logic.truth.eg-rational-real`. For the finite set `T` of sentences that say that `<` is a
total order, dense and without ends:
* its models are the ordered sets of this kind; none is finite, and any two countable ones are isomorphic;
* `T` is consistent and decides every sentence;
* `ℚ`, `ℝ` and `ℝ ∖ {0}` are models, the same sentences are true in all three, and no two of them are
  isomorphic;
* the statement on least upper bounds is true in `ℝ` and false in the other two; so it is equivalent
  to no sentence about `<` and to no set of such sentences, not even among the dense total orders without
  ends. -/
theorem rational_real :
    (T.Finite ∧ Sentences T ∧ ∀ (M : Type w) [Nonempty M] (S : Str ordLang M), IsModel S T ↔
      ∃ _ : LinearOrder M, S = str M ∧ DenselyOrdered M ∧ NoMaxOrder M ∧ NoMinOrder M) ∧
    (∀ (M : Type w) [Nonempty M] (S : Str ordLang M), IsModel S T → Infinite M) ∧
    (∀ (M N : Type w) [Nonempty M] [Countable M] [Nonempty N] [Countable N] (S : Str ordLang M)
      (S' : Str ordLang N), IsModel S T → IsModel S' T → ∃ f : M → N, IsIso S S' f) ∧
    Consistent T ∧
    (∀ φ : Formula ordLang, IsSentence φ →
      (Derives T φ ∨ Derives T φ.not) ∧ ¬ (Derives T φ ∧ Derives T φ.not)) ∧
    (IsModel (str ℚ) T ∧ IsModel (str ℝ) T ∧ IsModel (str Punctured) T) ∧
    (∀ φ : Formula ordLang, IsSentence φ →
      (True' (str ℚ) φ ↔ True' (str ℝ) φ) ∧ (True' (str ℝ) φ ↔ True' (str Punctured) φ)) ∧
    ((¬ ∃ h, IsIso (str ℚ) (str ℝ) h) ∧ (¬ ∃ h, IsIso (str ℚ) (str Punctured) h) ∧
      ¬ ∃ h, IsIso (str ℝ) (str Punctured) h) ∧
    (LeastUpperBounds ℝ ∧ ¬ LeastUpperBounds ℚ ∧ ¬ LeastUpperBounds Punctured) ∧
    (¬ ∃ φ : Formula ordLang, IsSentence φ ∧ ∀ (M : Type) [LinearOrder M] [Nonempty M]
      [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M], True' (str M) φ ↔ LeastUpperBounds M) ∧
    ¬ ∃ Γ : Set (Formula ordLang), Sentences Γ ∧ ∀ (M : Type) [LinearOrder M] [Nonempty M]
      [DenselyOrdered M] [NoMaxOrder M] [NoMinOrder M], IsModel (str M) Γ ↔ LeastUpperBounds M := by
  have := uncountable_punctured
  have same : ∀ φ : Formula ordLang, IsSentence φ → (True' (str ℚ) φ ↔ True' (str ℝ) φ) :=
    (decided).2 ℚ ℝ _ _ (model_of_order ℚ) (model_of_order ℝ)
  refine ⟨⟨finite_T, sentences_T, fun M _ S => T_iff S⟩,
    fun M _ S h => not_finite_iff_infinite.1 fun _ => no_finite_model M S h,
    fun M N _ _ _ _ S S' => countable_iso M N S S', consistent_T, (decided.{0, 0}).1,
    ⟨model_of_order ℚ, model_of_order ℝ, model_of_order Punctured⟩,
    fun φ hφ => ⟨same φ hφ, (decided).2 ℝ Punctured _ _ (model_of_order ℝ)
      (model_of_order Punctured) φ hφ⟩,
    ⟨rat_not_iso, rat_not_iso, fun h => FalseDense.punctured.2.2.2.2.2.2.2 (iso_iff_orderIso.1 h)⟩,
    ⟨real_lub, rat_no_lub, punctured_no_lub⟩, ?_, ?_⟩
  · rintro ⟨φ, hφ, H⟩
    exact rat_no_lub ((H ℚ).1 ((same φ hφ).2 ((H ℝ).2 real_lub)))
  · rintro ⟨Γ, hΓ, H⟩
    exact rat_no_lub ((H ℚ).1 fun φ h => (same φ (hΓ φ h)).2 ((H ℝ).2 real_lub φ h))

end Arche.Lessons.Next.N8Truth.RationalReal
