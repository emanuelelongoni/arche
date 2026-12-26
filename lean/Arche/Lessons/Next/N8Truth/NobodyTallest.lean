import Arche.Lessons.Next.N8Truth.Lists

/-!
# A sentence that is false somewhere, but in no finite structure
-/

namespace Arche.Lessons.Next.N8Truth.NobodyTallest

open Arche.Lessons.First.W1Sentences Syntax Rules Lists

universe w

/-- The only symbol: "taller", with two places. -/
inductive Symbol : ℕ → Type
  | taller : Symbol 2

def L : Language.{0, 0} := ⟨fun _ => Empty, Symbol⟩

/-- "`x` is taller than `y`". -/
def taller (x y : ℕ) : Formula L := .rel (k := 2) Symbol.taller ![.var x, .var y]

/-- If nobody is taller than themselves, and if `x` taller than `y` and `y` taller than `z` always
implies `x` taller than `z`, then there is somebody such that nobody is taller. -/
def sentence : Formula L :=
  .imp (.and (.all 0 (taller 0 0).not)
      (.all 0 (.all 1 (.all 2 (.imp (.and (taller 0 1) (taller 1 2)) (taller 0 2))))))
    (.ex 0 (.all 1 (taller 1 0).not))

theorem sentence_isSentence : IsSentence sentence := by
  ext x
  simp only [sentence, taller, Formula.not, Formula.free, Set.mem_union, Set.mem_sdiff,
    Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Term.vars]
  tauto

/-- The relation "taller" of a structure. -/
def Taller {M : Type w} (S : Str L M) (x y : M) : Prop := ![x, y] ∈ S.rel (k := 2) Symbol.taller

theorem holds_taller {M : Type w} (S : Str L M) (a : ℕ → M) (x y : ℕ) :
    (taller x y).Holds S a ↔ Taller S (a x) (a y) := by
  have h : (fun i => ((![.var x, .var y] : Fin 2 → Term L) i).value S a) = ![a x, a y] := by
    funext i
    fin_cases i <;> rfl
  change (fun i => ((![.var x, .var y] : Fin 2 → Term L) i).value S a) ∈ _ ↔ _
  rw [h]
  rfl

/-- What the sentence says in a structure. -/
theorem holds_sentence {M : Type w} (S : Str L M) (a : ℕ → M) :
    sentence.Holds S a ↔
      ((∀ x, ¬ Taller S x x) ∧ ∀ x y z, Taller S x y ∧ Taller S y z → Taller S x z) →
        ∃ x, ∀ y, ¬ Taller S y x := by
  simp [sentence, Formula.not, Formula.Holds, holds_taller]

/-- The natural numbers, with `x` taller than `y` if `x > y`. -/
def numbers : Str L ℕ where
  fn f := f.elim
  rel R := match R with
    | Symbol.taller => {t | t 0 > t 1}

theorem taller_numbers (x y : ℕ) : Taller numbers x y ↔ x > y := Iff.rfl

/-- In `ℕ` the two assumptions are true and the conclusion is false. -/
theorem false_in_numbers (a : ℕ → ℕ) : ¬ sentence.Holds numbers a := by
  rw [holds_sentence]
  simp only [taller_numbers]
  intro h
  obtain ⟨x, hx⟩ := h ⟨fun x => lt_irrefl x, fun x y z h => h.2.trans h.1⟩
  exact hx (x + 1) (Nat.lt_succ_self x)

/-- In a finite structure the sentence is true: go again and again to somebody taller. -/
theorem true_in_finite {M : Type w} [Nonempty M] [Finite M] (S : Str L M) : True' S sentence := by
  intro a
  rw [holds_sentence]
  rintro ⟨hirr, htrans⟩
  by_contra hno
  push Not at hno
  choose next hnext using hno
  let walk : ℕ → M := fun n => next^[n] (a 0)
  have hstep : ∀ n, Taller S (walk (n + 1)) (walk n) := fun n => by
    change Taller S (next^[n + 1] (a 0)) (next^[n] (a 0))
    rw [Function.iterate_succ_apply']
    exact hnext _
  -- by the second assumption everybody later in the walk is taller
  have hlater : ∀ m n, m < n → Taller S (walk n) (walk m) := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact hstep m
    | succ n _ ih => exact htrans _ _ _ ⟨hstep n, ih⟩
  -- somebody occurs twice, and is taller than themselves
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite walk
  rcases lt_or_gt_of_ne hne with h | h
  · have := hlater m n h
    rw [heq] at this
    exact hirr _ this
  · have := hlater n m h
    rw [heq] at this
    exact hirr _ this

/-- **logic.truth.false-finite-counterexample.witness.** The claim is false: the sentence of the prose
is false in `ℕ` with `>`, where both assumptions are true and the conclusion is not, and it is true in
every finite structure. Neither search stops: the sentence has no derivation, and no finite structure is
a counterexample. -/
theorem nobody_tallest :
    (¬ ∀ (L : Language.{0, 0}) (φ : Formula L), IsSentence φ →
      (∃ (M : Type) (_ : Nonempty M) (S : Str L M), ¬ True' S φ) →
      ∃ (M : Type) (_ : Nonempty M) (_ : Finite M) (S : Str L M), ¬ True' S φ) ∧
    IsSentence sentence ∧
    (∀ {M : Type w} (S : Str L M) (a : ℕ → M), sentence.Holds S a ↔
      ((∀ x, ¬ Taller S x x) ∧ ∀ x y z, Taller S x y ∧ Taller S y z → Taller S x z) →
        ∃ x, ∀ y, ¬ Taller S y x) ∧
    ((∀ x y, Taller numbers x y ↔ x > y) ∧ ∀ a, ¬ sentence.Holds numbers a) ∧
    (∀ (M : Type w) [Nonempty M] [Finite M] (S : Str L M), True' S sentence) ∧
    ¬ Derivable ∅ sentence := by
  refine ⟨fun h => ?_, sentence_isSentence, holds_sentence, ⟨taller_numbers, false_in_numbers⟩,
    fun M _ _ S => true_in_finite S, fun h => ?_⟩
  · obtain ⟨M, _, _, S, hS⟩ := h L sentence sentence_isSentence
      ⟨ℕ, inferInstance, numbers, fun h => false_in_numbers id (h id)⟩
    exact hS (true_in_finite S)
  · exact false_in_numbers id ((soundness L).2.1 _ sentence_isSentence h ℕ numbers id)

end Arche.Lessons.Next.N8Truth.NobodyTallest
