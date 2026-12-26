import Arche.Lessons.Next.N13Procedures.Exceptions
import Mathlib.Analysis.Real.Pi.Bounds

namespace Arche.Lessons.Next.N13Procedures.Sevens
open Arche.Lessons.Undecidable.Halting
open Reducible Exceptions

/-- The digits of the decimal expansion of `π`; the digit number `0` is the `3` before the point. -/
noncomputable def piDigit (j : ℕ) : ℕ := ⌊Real.pi * 10 ^ j⌋₊ % 10

/-- There are `n` digits `7` in a row somewhere in the sequence `d`. -/
def Row (d : ℕ → ℕ) (n : ℕ) : Prop := ∃ k, ∀ i < n, d (k + i) = 7

/-- A row of `n+1` sevens contains a row of `n` sevens. -/
theorem row_down (d : ℕ → ℕ) (n : ℕ) : Row d (n + 1) → Row d n :=
  fun ⟨k, hk⟩ => ⟨k, fun i hi => hk i (hi.trans n.lt_succ_self)⟩

/-- The two possibilities for a set that contains with `n+1` also `n`, and that contains `0`. -/
theorem two_cases {S : Set ℕ} (h : ∀ n, n + 1 ∈ S → n ∈ S) (h0 : 0 ∈ S) :
    S = Set.univ ∨ ∃ c, S = {n | n ≤ c} := by
  classical
  by_cases hS : S = Set.univ
  · exact Or.inl hS
  right
  have ex : ∃ m, m ∉ S := (Set.ne_univ_iff_exists_notMem S).mp hS
  obtain ⟨c, hc⟩ : ∃ c, Nat.find ex = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun e => Nat.find_spec ex (e ▸ h0)
  refine ⟨c, Set.ext fun n => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · by_contra hlt
    exact none_above h (Nat.find_spec ex) n (by simp at hlt; omega) hn
  · by_contra hno
    have := Nat.find_min' ex hno
    simp at hn
    omega

/-- The program that always says yes. -/
theorem always_yes : Computable fun _ : ℕ => true := Computable.const true

/-- The program that says yes exactly for `n ≤ c`. -/
theorem yes_up_to (c : ℕ) : Computable fun n : ℕ => decide (n ≤ c) :=
  Primrec.nat_le.decide.to_comp.comp Computable.id (Computable.const c)

/-- One of the programs is right, for every sequence of digits. -/
theorem some_program_right (d : ℕ → ℕ) :
    (∀ n, Row d n ↔ true = true) ∨ ∃ c, ∀ n, Row d n ↔ decide (n ≤ c) = true := by
  rcases two_cases (S := {n | Row d n}) (row_down d) ⟨0, fun i hi => absurd hi i.not_lt_zero⟩
    with h | ⟨c, h⟩
  · exact Or.inl fun n => by simpa using Set.ext_iff.mp h n
  · exact Or.inr ⟨c, fun n => by simpa using Set.ext_iff.mp h n⟩

theorem row_dec (d : ℕ → ℕ) : DecSet {n | Row d n} := by
  rcases some_program_right d with h | ⟨c, h⟩
  · exact decSet_iff.mpr ⟨_, always_yes, h⟩
  · exact decSet_iff.mpr ⟨_, yes_up_to c, h⟩

/-- logic.procedures.eg-sevens. The set for the digits of `π` contains with `n+1` also `n`, it is
everything or an initial segment, and it is decidable. The last two parts say that nothing about
`π` is used. -/
theorem sevens :
    (∀ n, Row piDigit (n + 1) → Row piDigit n) ∧
    ({n | Row piDigit n} = Set.univ ∨ ∃ c, {n | Row piDigit n} = {n | n ≤ c}) ∧
    (∀ m, ¬ Row piDigit m → ∀ k, m ≤ k → ¬ Row piDigit k) ∧
    DecSet {n | Row piDigit n} ∧
    (∀ d : ℕ → ℕ, DecSet {n | Row d n}) ∧
    (∀ S : Set ℕ, (∀ n, n + 1 ∈ S → n ∈ S) → DecSet S) :=
  ⟨row_down _, two_cases (S := {n | Row piDigit n}) (row_down _)
      ⟨0, fun i hi => absurd hi i.not_lt_zero⟩,
    fun _ hm => none_above (S := {n | Row piDigit n}) (row_down _) hm,
    row_dec _, row_dec, fun _ => closed_downwards⟩

end Arche.Lessons.Next.N13Procedures.Sevens
