import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Matrix Finset
namespace Arche.Lessons.CombSecondProofs.OddDeterminant

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- The table of common members, with whole numbers as entries. -/
def table (A : I → Finset V) : Matrix I I ℤ := fun i j => ((A i ∩ A j).card : ℤ)

/-- The real matrix with a row for each club and a column for each person. -/
def member (A : I → Finset V) : Matrix I V ℝ := fun i x => if x ∈ A i then 1 else 0

omit [Fintype I] [DecidableEq I] in
/-- The product of the member matrix with its transpose counts common members. -/
lemma member_mul_transpose (A : I → Finset V) :
    member A * (member A)ᵀ = (table A).map (Int.castRingHom ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  have e : univ.filter (fun x => x ∈ A i ∧ x ∈ A j) = A i ∩ A j := by ext; simp
  have h (x : V) : member A i x * (member A)ᵀ x j = if x ∈ A i ∧ x ∈ A j then 1 else 0 := by
    by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [member, hi, hj]
  rw [sum_congr rfl fun x _ => h x, sum_boole, e]
  simp [table]

omit [Fintype V] [Fintype I] in
/-- Modulo 2 the table is the identity matrix. -/
lemma table_mod_two (A : I → Finset V) (ho : ∀ i, Odd (A i).card)
    (he : ∀ i j, i ≠ j → Even (A i ∩ A j).card) :
    (table A).map (Int.castRingHom (ZMod 2)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [table, (ho i).natCast_zmod_two]
  · simp [table, h, (he i j h).natCast_zmod_two]

omit [Fintype V] in
/-- Step 1. The determinant is a whole number and it is odd. -/
lemma det_odd (A : I → Finset V) (ho : ∀ i, Odd (A i).card)
    (he : ∀ i j, i ≠ j → Even (A i ∩ A j).card) : Odd (table A).det := by
  have h : (((table A).det : ℤ) : ZMod 2) = 1 := by
    have e := (Int.castRingHom (ZMod 2)).map_det (table A)
    rw [RingHom.mapMatrix_apply, table_mod_two A ho he, det_one] at e
    exact e
  rw [← Int.not_even_iff_odd]
  intro ev
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast ev.two_dvd)] at h
  exact zero_ne_one h

omit [DecidableEq I] in
/-- comb.algebraic.oddtown.proof-by-a-determinant. The table of common members has an odd
determinant, so it has full rank, and it is a product through the space of the people. -/
theorem oddtown (A : I → Finset V) (ho : ∀ i, Odd (A i).card)
    (he : ∀ i j, i ≠ j → Even (A i ∩ A j).card) : Fintype.card I ≤ Fintype.card V := by
  classical
  -- Step 2. The real determinant is not zero.
  have nz : (member A * (member A)ᵀ).det ≠ 0 := by
    rw [member_mul_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    have z : (table A).det = 0 := by simpa using h
    have o := det_odd A ho he
    rw [z] at o
    exact absurd o (by decide)
  have full : (member A * (member A)ᵀ).rank = Fintype.card I :=
    rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  calc Fintype.card I = (member A * (member A)ᵀ).rank := full.symm
    _ ≤ (member A).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card V := rank_le_card_width _

end Arche.Lessons.CombSecondProofs.OddDeterminant
