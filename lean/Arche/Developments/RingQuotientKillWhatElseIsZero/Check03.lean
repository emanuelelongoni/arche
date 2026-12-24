import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

namespace Arche.Developments.RingQuotientKillWhatElseIsZero.Check03

/-- The four sets offered, read inside `ℤ`, in the order of the check. -/
def offeredInt : Fin 4 → Set ℤ :=
  ![{0}, {x | Even x}, {x | (12 : ℤ) ∣ x}, Set.univ]

/-- The four sets offered, read inside `ℚ`, in the order of the check. -/
def offeredRat : Fin 4 → Set ℚ :=
  ![{0}, {q | ∃ k : ℤ, Even k ∧ q = k}, {q | ∃ k : ℤ, (12 : ℤ) ∣ k ∧ q = k}, Set.univ]

theorem span_four_six :
    (Ideal.span ({4, 6} : Set ℤ) : Set ℤ) = {x | Even x} := by
  ext x
  simp only [SetLike.mem_coe, Ideal.mem_span_pair, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨2 * a + 3 * b, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k, k, by ring⟩

theorem span_nine_ten : (Ideal.span ({9, 10} : Set ℤ) : Set ℤ) = Set.univ := by
  ext x
  simp only [SetLike.mem_coe, Ideal.mem_span_pair, Set.mem_univ, iff_true]
  exact ⟨-x, x, by ring⟩

theorem span_zero : (Ideal.span ({0} : Set ℤ) : Set ℤ) = {0} := by
  rw [Ideal.span_singleton_eq_bot.mpr rfl]
  rfl

theorem span_third : (Ideal.span ({1 / 3} : Set ℚ) : Set ℚ) = Set.univ := by
  ext x
  simp only [SetLike.mem_coe, Ideal.mem_span_singleton', Set.mem_univ, iff_true]
  exact ⟨3 * x, by ring⟩

/-- The sets offered are told apart by which of `1`, `2`, `4` they contain. -/
theorem offeredInt_injective : Function.Injective offeredInt := by
  intro i j h
  have h1 := Set.ext_iff.mp h 1
  have h2 := Set.ext_iff.mp h 2
  have h12 := Set.ext_iff.mp h 12
  fin_cases i <;> fin_cases j <;> simp [offeredInt, Int.even_iff] at h1 h2 h12 ⊢

theorem offeredRat_injective : Function.Injective offeredRat := by
  have mem (P : ℤ → Prop) (n : ℤ) : (∃ k : ℤ, P k ∧ (n : ℚ) = k) ↔ P n :=
    ⟨fun ⟨k, hk, e⟩ => by rwa [Int.cast_inj.mp e], fun h => ⟨n, h, rfl⟩⟩
  have key (i : Fin 4) (n : ℤ) :
      (n : ℚ) ∈ offeredRat i ↔ ![n = 0, Even n, (12 : ℤ) ∣ n, True] i := by
    fin_cases i
    · exact Int.cast_eq_zero
    · exact mem _ n
    · exact mem _ n
    · exact Iff.rfl
  intro i j h
  have same (n : ℤ) := (key i n).symm.trans ((Set.ext_iff.mp h _).trans (key j n))
  have h1 := same 1
  have h2 := same 2
  have h12 := same 12
  clear same key h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (revert h1 h2 h12; simp [Int.even_iff])

theorem keyed {α : Type*} {offered : Fin 4 → Set α} (inj : Function.Injective offered)
    {s : Set α} {k : Fin 4} (h : s = offered k) (i : Fin 4) : s = offered i ↔ i = k := by
  subst h
  exact ⟨fun e => (inj e).symm, fun e => by rw [e]⟩

/-- In each row the generated ideal is the keyed set and none of the other three.
The sets are numbered `0` to `3` as listed; the keys are `1, 3, 0, 3`. -/
theorem certificate :
    (∀ i, (Ideal.span ({4, 6} : Set ℤ) : Set ℤ) = offeredInt i ↔ i = 1) ∧
    (∀ i, (Ideal.span ({9, 10} : Set ℤ) : Set ℤ) = offeredInt i ↔ i = 3) ∧
    (∀ i, (Ideal.span ({0} : Set ℤ) : Set ℤ) = offeredInt i ↔ i = 0) ∧
    (∀ i, (Ideal.span ({1 / 3} : Set ℚ) : Set ℚ) = offeredRat i ↔ i = 3) :=
  ⟨keyed offeredInt_injective span_four_six, keyed offeredInt_injective span_nine_ten,
    keyed offeredInt_injective span_zero, keyed offeredRat_injective span_third⟩

#print axioms certificate
end Arche.Developments.RingQuotientKillWhatElseIsZero.Check03
