import Arche.Lessons.RealClosed.Elimination
import Arche.Lessons.RealClosed.Embeddings
import Mathlib.FieldTheory.IsRealClosed.Real

/-! # The same sentences are true (logic.real.transfer.proof) -/

open FirstOrder FirstOrder.Language
namespace Arche.Lessons.RealClosed.Transfer
open Formulas Conditions Closed Embeddings Elimination

/-- The sentence `φ` with constants from `A` is true in `M`, where the constant `a` stands for `v a`. -/
def TrueWith {A M : Type*} [L.Structure M] (v : A → M) (φ : L[[A]].Sentence) : Prop :=
  @Sentence.Realize _ M (@Language.withConstantsStructure L M _ A (constantsOn.structure v)) φ

/-! ### The procedure for sentences -/

universe u
variable {α β : Type u}

/-- Evaluate a condition at a point with integral coordinates. -/
def check (v : β → ℤ) : Comb β → Bool
  | .tt => true
  | .ff => false
  | .zero p => decide (p.eval v = 0)
  | .pos p => decide (0 < p.eval v)
  | .and c d => check v c && check v d
  | .or c d => check v c || check v d

/-- The method that decides whether a sentence is true: remove the quantifiers and compute the signs of
the integers. The function is compiled, so it is an algorithm. -/
def decideSentence (φ : L.Sentence) : Bool := check Empty.elim (eliminate φ)

section Fields
variable {R S : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S]

lemma check_eq (v : β → ℤ) (c : Comb β) : check v c = true ↔ c.Holds v := by
  induction c <;> simp_all [check, Comb.Holds]

/-- Step 1 for a formula `φ₀(y)` at a point `c` of the smaller field. -/
theorem realize_comp [IsRealClosed R] [IsRealClosed S] (i : R →+* S) (φ : L.Formula α) (c : α → R) :
    φ.Realize c ↔ φ.Realize fun a => i (c a) := by
  rw [← holds_eliminate, ← holds_eliminate, holds_comp i (strictMono i)]

/-- Steps 2 and 3: without constants only signs of integers are left. -/
theorem decideSentence_iff [IsRealClosed R] (φ : L.Sentence) :
    decideSentence φ = true ↔ R ⊨ φ := by
  have h : (default : Empty → R) = fun b => Int.castRingHom R (Empty.elim b : ℤ) :=
    Subsingleton.elim _ _
  rw [decideSentence, check_eq, ← holds_comp (Int.castRingHom R) Int.cast_strictMono, ← h]
  exact holds_eliminate φ default

end Fields

/-- Step 2: a sentence without constants has the same truth value in every real closed field. -/
theorem same_sentences (φ : L.Sentence) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] : ℝ ⊨ φ ↔ R ⊨ φ := (decideSentence_iff φ).symm.trans (decideSentence_iff φ)

/-- logic.real.transfer.proof. (a) If `R ⊆ S` are real closed fields, a sentence with constants from
`R` is true in `R` if and only if it is true in `S`. (b) A sentence without constants is true in `ℝ` if
and only if it is true in every real closed field. (c) The function `decideSentence` decides whether a
sentence is true in `ℝ`. In (b) the fields are first in the universe of `ℝ`; the next claim is about each
single field in an arbitrary universe. -/
theorem transfer :
    (∀ (R S : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
      [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S] [Algebra R S]
      (φ : L[[R]].Sentence), TrueWith (id : R → R) φ ↔ TrueWith (algebraMap R S) φ) ∧
    (∀ φ : L.Sentence, ℝ ⊨ φ ↔ ∀ (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
      [IsRealClosed R], R ⊨ φ) ∧
    (∀ (φ : L.Sentence) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R],
      ℝ ⊨ φ ↔ R ⊨ φ) ∧
    ∀ φ : L.Sentence, decideSentence φ = true ↔ ℝ ⊨ φ := by
  refine ⟨fun R S _ _ _ _ _ _ _ _ _ φ => ?_, fun φ => ⟨fun h R _ _ _ _ => (same_sentences φ R).1 h, fun h => h ℝ⟩,
    same_sentences, decideSentence_iff⟩
  unfold TrueWith
  rw [← Formula.realize_equivSentence_symm, ← Formula.realize_equivSentence_symm]
  exact realize_comp (algebraMap R S) _ id

end Arche.Lessons.RealClosed.Transfer
