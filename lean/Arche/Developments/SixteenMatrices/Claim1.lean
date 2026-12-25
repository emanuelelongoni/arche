import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.SixteenMatrices.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.rank.normal.sixteen-matrices`: the opening and the
section "A list without gaps". The field with two elements is `ZMod 2`.
-/

/-- The 2 by 2 matrices over the field with two elements. -/
abbrev Mat : Type := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- Exchange the two rows. -/
def swapRows (A : Mat) : Mat := !![A 1 0, A 1 1; A 0 0, A 0 1]

/-- Exchange the two columns. -/
def swapCols (A : Mat) : Mat := !![A 0 1, A 0 0; A 1 1, A 1 0]

/-- Add row `i` to the other row. -/
def addRow (i : Fin 2) (A : Mat) : Mat := fun k j => if k = i then A k j else A k j + A i j

/-- Add column `j` to the other column. -/
def addCol (j : Fin 2) (A : Mat) : Mat := fun i k => if k = j then A i k else A i k + A i j

/-- One step leads from `A` to `B`: the two rows or the two columns are exchanged, one row is added
to the other, or one column is added to the other. -/
def Step (A B : Mat) : Prop :=
  B = swapRows A ∨ B = swapCols A ∨ (∃ i, B = addRow i A) ∨ ∃ j, B = addCol j A

instance (A B : Mat) : Decidable (Step A B) := by unfold Step; infer_instance

/-- Finitely many steps (perhaps none) lead from `A` to `B`. -/
def Leads : Mat → Mat → Prop := Relation.ReflTransGen Step

/-- The rank in terms of the entries: 0 for the zero matrix, 2 if the determinant is not 0, and 1
for the others. -/
def rankByEntries (A : Mat) : ℕ :=
  if A = 0 then 0 else if A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 then 1 else 2

/-- A singular 2 by 2 matrix over the field with two elements is a column times a row. -/
theorem exists_column_row : ∀ A : Mat, A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 →
    ∃ u w : Fin 2 → ZMod 2, A = vecMulVec u w := by
  decide

/-- Only the zero matrix has rank 0. -/
theorem eq_zero_of_rank {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (h : M.rank = 0) :
    M = 0 := by
  have h' : LinearMap.range M.mulVecLin = ⊥ := by
    rw [← finrank_range_mulVecLin] at h
    exact Submodule.finrank_eq_zero.1 h
  rw [LinearMap.range_eq_bot] at h'
  ext i j
  simpa using congrFun (LinearMap.congr_fun h' (Pi.single j 1)) i

/-- The rank is what `rankByEntries` says. -/
theorem rank_eq (A : Mat) : A.rank = rankByEntries A := by
  unfold rankByEntries
  split_ifs with h0 h1
  · rw [h0, rank_zero]
  · obtain ⟨u, w, h⟩ := exists_column_row A h1
    have hle : A.rank ≤ 1 := by rw [h]; exact rank_vecMulVec_le u w
    have hne : A.rank ≠ 0 := fun h => h0 (eq_zero_of_rank A h)
    omega
  · have hu : IsUnit A := by
      rw [isUnit_iff_isUnit_det, det_fin_two]
      exact isUnit_iff_ne_zero.2 h1
    simpa using rank_of_isUnit A hu

/-- Every step can be undone by a step. -/
theorem step_symm : ∀ A B : Mat, Step A B → Step B A := by
  rintro A B (rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inl (by revert A; decide)
  · exact Or.inr (Or.inl (by revert A; decide))
  · exact Or.inr (Or.inr (Or.inl ⟨i, by revert A i; decide⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, by revert A i; decide⟩))

/-- A step does not change the rank. -/
theorem step_rank (A B : Mat) (h : Step A B) : rankByEntries B = rankByEntries A := by
  rcases h with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · revert A; decide
  · revert A; decide
  · revert A i; decide
  · revert A i; decide

/-- The matrix with `r` ones on the diagonal and zeros elsewhere. -/
def normalForm (r : ℕ) : Mat := !![if 0 < r then 1 else 0, 0; 0, if 1 < r then 1 else 0]

/-- The six steps, by number. -/
def move : Fin 6 → Mat → Mat :=
  ![swapRows, swapCols, addRow 0, addRow 1, addCol 0, addCol 1]

/-- Each of the six moves is a step. -/
theorem step_move (k : Fin 6) (A : Mat) : Step A (move k A) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))

/-- At most two steps lead from a matrix to the normal form of its rank. -/
theorem exists_moves : ∀ A : Mat, A = normalForm (rankByEntries A) ∨
    (∃ k, move k A = normalForm (rankByEntries A)) ∨
    ∃ k l, move l (move k A) = normalForm (rankByEntries A) := by
  decide +kernel

/-- Steps lead from a matrix to the normal form of its rank. -/
theorem leads_normalForm (A : Mat) : Leads A (normalForm (rankByEntries A)) := by
  rcases exists_moves A with h | ⟨k, h⟩ | ⟨k, l, h⟩
  · rw [← h]; exact .refl
  · rw [← h]; exact .single (step_move k A)
  · rw [← h]; exact (Relation.ReflTransGen.single (step_move k A)).tail (step_move l _)

/-- What steps lead to leads back by steps. -/
theorem leads_symm {A B : Mat} (h : Leads A B) : Leads B A := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head (step_symm _ _ hs)

/-- Steps lead from one matrix to another exactly if the ranks agree. -/
theorem leads_iff (A B : Mat) : Leads A B ↔ A.rank = B.rank := by
  rw [rank_eq, rank_eq]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hs ih => rw [step_rank _ _ hs, ih]
  · intro h
    have hB : Leads (normalForm (rankByEntries B)) B := leads_symm (leads_normalForm B)
    exact (h ▸ leads_normalForm A).trans hB

/-- The number of matrices of a rank can be counted by the entries. -/
theorem card_rank (r : ℕ) : Nat.card {A : Mat // A.rank = r} =
    (Finset.univ.filter fun A : Mat => rankByEntries A = r).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun A => by rw [rank_eq A]),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The claim `m1`. -/
theorem certificate :
    -- there are sixteen matrices, and 1, 9 and 6 of them have rank 0, 1 and 2
    Nat.card Mat = 16 ∧
    Nat.card {A : Mat // A.rank = 0} = 1 ∧
    Nat.card {A : Mat // A.rank = 1} = 9 ∧
    Nat.card {A : Mat // A.rank = 2} = 6 ∧
    -- two matrices have the same rank exactly if steps lead from one to the other
    (∀ A B : Mat, A.rank = B.rank ↔ Leads A B) ∧
    -- a nonzero column times a nonzero row: a bijection onto the matrices of rank 1
    Set.BijOn (fun p : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) => (of fun i j => p.1 i * p.2 j : Mat))
      {p | p.1 ≠ 0 ∧ p.2 ≠ 0} {A | A.rank = 1} ∧
    -- the ten by ten matrices
    10 ^ 30 < Nat.card (Matrix (Fin 10) (Fin 10) (ZMod 2)) := by
  refine ⟨?_, ?_, ?_, ?_, fun A B => (leads_iff A B).symm, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [card_rank]; decide
  · rw [card_rank]; decide
  · rw [card_rank]; decide
  · rintro ⟨u, w⟩ ⟨hu, hw⟩
    change Matrix.rank _ = 1
    rw [rank_eq]
    revert u w
    decide
  · rintro ⟨u, w⟩ ⟨hu, hw⟩ ⟨u', w'⟩ ⟨hu', hw'⟩ h
    have key : ∀ p q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2),
        ((p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ q.1 ≠ 0 ∧ q.2 ≠ 0) ∧ (∀ i j, p.1 i * p.2 j = q.1 i * q.2 j) →
          p = q := by decide +kernel
    exact key (u, w) (u', w') ⟨⟨⟨hu, hw⟩, hu', hw'⟩, fun i j => congrFun (congrFun h i) j⟩
  · intro A hA
    change A.rank = 1 at hA
    rw [rank_eq] at hA
    have key : ∀ A : Mat, rankByEntries A = 1 → ∃ u w : Fin 2 → ZMod 2, (u ≠ 0 ∧ w ≠ 0) ∧
        (of fun i j => u i * w j : Mat) = A := by decide
    obtain ⟨u, w, h, e⟩ := key A hA
    exact ⟨(u, w), h, e⟩
  · change 10 ^ 30 < Nat.card (Fin 10 → Fin 10 → ZMod 2)
    simp

end Arche.Developments.SixteenMatrices.Claim1
