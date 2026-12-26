import Arche.Lessons.Undecidable.Halting

namespace Arche.Lessons.Astra.LogicProceduresComputation4.Sevens

open Arche.Lessons.Undecidable.Halting (DecSet)

/-- Position zero is the units digit. Each shift of the decimal point to
the right advances one place, and the final remainder extracts the digit. -/
noncomputable def piDigit (j : ℕ) : ℕ := ⌊Real.pi * 10^j⌋₊ % 10

/-- A row of length n starts somewhere, including inside a longer row. -/
def runs (digits : ℕ → ℕ) : Set ℕ :=
  {n | ∃ start, ∀ i : ℕ, i < n → digits (start + i) = 7}

/-- Complete classification, allowing the empty set as the cut at zero. -/
private theorem classify (S : Set ℕ) (down : ∀ n : ℕ, n+1 ∈ S → n ∈ S) :
    S = Set.univ ∨ ∃ m, S = Set.Iio m := by
  classical
  by_cases full : ∀ n, n ∈ S
  · exact Or.inl (Set.eq_univ_of_forall full)
  have miss := not_forall.mp full
  let m := Nat.find miss
  have absent (k : ℕ) (hk : m ≤ k) : k ∉ S := by
    induction k,hk using Nat.le_induction with
    | base => exact Nat.find_spec miss
    | succ k _ ih => exact fun h => ih (down k h)
  refine Or.inr ⟨m,Set.ext fun n => ⟨fun hn => lt_of_not_ge (fun h => absent n h hn),?_⟩⟩
  intro hn
  exact of_not_not (Nat.find_min miss hn)

/-- No information about the digits is needed to choose the form of a
decision procedure. The zero-length run rules out an empty initial segment. -/
private theorem procedures (digits : ℕ → ℕ) :
    (∀ n : ℕ, n+1 ∈ runs digits → n ∈ runs digits) ∧
    ((runs digits = Set.univ ∧ Computable (fun _ : ℕ => true)) ∨
      ∃ c : ℕ, runs digits = Set.Iic c ∧ Computable (fun n => decide (n ≤ c))) := by
  have down : ∀ n : ℕ, n+1 ∈ runs digits → n ∈ runs digits := by
    rintro n ⟨start,h⟩
    exact ⟨start,fun i hi => h i (Nat.lt_succ_of_lt hi)⟩
  refine ⟨down,?_⟩
  rcases classify _ down with h | ⟨m,h⟩
  · exact Or.inl ⟨h,Computable.const true⟩
  have zero : 0 ∈ runs digits := ⟨0,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  rw [h,Set.mem_Iio] at zero
  refine Or.inr ⟨m-1,?_,?_⟩
  · rw [h]
    ext n
    simp only [Set.mem_Iio,Set.mem_Iic]
    omega
  · have cut : Computable (fun n => decide (n < m)) :=
      Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const m)
    exact cut.of_eq fun n => by rw [show (n < m) = (n ≤ m-1) by exact propext (by omega)]

/-- Check the decimal convention on the first seven of π, in position 13. -/
theorem digitCheck : piDigit 13 = 7 := by
  have h : ⌊Real.pi * 10^13⌋₊ = 31415926535897 := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> norm_num <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  rw [piDigit,h]
  decide

/-- logic.procedures.eg-sevens. The alternatives describe the two kinds
of programs without deciding which one works for the digits of π. -/
theorem sevens :
    (∀ S : Set ℕ, (∀ n : ℕ, n+1 ∈ S → n ∈ S) → DecSet S) ∧
    (∀ digits : ℕ → ℕ, DecSet (runs digits)) ∧
    (∀ n : ℕ, n+1 ∈ runs piDigit → n ∈ runs piDigit) ∧
    DecSet (runs piDigit) ∧
    ((runs piDigit = Set.univ ∧ Computable (fun _ : ℕ => true)) ∨
      ∃ c : ℕ, runs piDigit = Set.Iic c ∧ Computable (fun n => decide (n ≤ c))) := by
  have general (S : Set ℕ) (down : ∀ n : ℕ, n+1 ∈ S → n ∈ S) : DecSet S := by
    rcases classify _ down with rfl | ⟨m,rfl⟩
    · exact ComputablePred.computable_iff.mpr ⟨_,Computable.const true,by ext; simp⟩
    · exact (Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const m)).computablePred
  have allRuns (d : ℕ → ℕ) := general _ (procedures d).1
  exact ⟨general,allRuns,(procedures piDigit).1,allRuns piDigit,(procedures piDigit).2⟩

end Arche.Lessons.Astra.LogicProceduresComputation4.Sevens
