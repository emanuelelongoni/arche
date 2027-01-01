import Mathlib
import Arche.Developments.HundredBoxes.Claim3

namespace Arche.Lessons.Astra.PermutationsBoxesAndNails2.Witness

open Finset Equiv
abbrev R := Perm (Fin 4)
set_option maxHeartbeats 2000000
theorem firstCount : #{s : R | s 0 = 0 ∨ s 1 = 0} = 12 := by decide +kernel

abbrev Row (n : ℕ) := Perm (Fin n)
variable {n : ℕ}

/-- A completed plan orders all fresh openings. The next box is
determined by the prefix, even if previous box numbers are remembered. -/
structure Plan (n : ℕ) where
  order : Row n → Row n
  next : ∀ a b i, (∀ j, j < i → a (order a j) = b (order b j)) →
    order a i = order b i

def reveal (p : Plan n) (s : Row n) := (p.order s).trans s

theorem unique (p : Plan n) : Function.Bijective (reveal p) := by
  apply Finite.injective_iff_bijective.mp
  intro a b e
  have h (i : Fin n) : a (p.order a i) = b (p.order b i) := DFunLike.congr_fun e i
  ext x
  obtain ⟨i,rfl⟩ := (p.order a).surjective x
  rw [h i, p.next a b i (fun j _ => h j)]

/-- Just before person i, exactly the prefix through the last
appearance of a smaller name is visible. Name i must already be
there or appear within m more openings. -/
def before (r : Row n) (i : Fin n) :=
  (Iio i).sup fun j => (r.symm j).val + 1

abbrev Short (m : ℕ) (r : Row n) : Prop :=
  ∀ i, (r.symm i).val + 1 ≤ before r i + m

theorem stopCount : #{s : R | Short 2 s} = 10 := by decide +kernel

theorem same (m : ℕ) (p : Plan n) :
    #{s : Row n | Short m (reveal p s)} = #{s : Row n | Short m s} := by
  exact card_equiv (Equiv.ofBijective _ (unique p)) (by simp)

open Arche.Developments.HundredBoxes.Claim3
theorem closed :
    (#{s : R | ∀ C ∈ cycles s, #C ≤ 2} : ℚ) / 24 = 5/12 := by
  rw [noLong 2 (X := Fin 4) (by decide)]
  have t : tail 2 = 1/3 + 1/4 := by
    unfold tail
    rw [show Icc (2+1) (2*2 : ℕ) = {3,4} by decide]
    norm_num
  rw [t]
  norm_num [Nat.factorial]

/-- Open 0 and 1 even on an immediate hit. The first later player
missing from these two opens 2 and 3, and nobody opens anything else. -/
def afterTurn (s : R) (i : Fin 4) : ℕ :=
  if ∀ j : Fin 4, 0 < j → j ≤ i → s 0 = j ∨ s 1 = j then 2 else 4

abbrev Win (s : R) : Prop := ∀ i, (s.symm i).val < afterTurn s i

theorem play (s : R) :
    afterTurn s 0 = 2 ∧
    (∀ i, afterTurn s i ≤ 4) ∧
    (∀ i j : Fin 4, i.val + 1 = j.val →
      afterTurn s i ≤ afterTurn s j ∧ afterTurn s j ≤ afterTurn s i + 2) ∧
    (Win s ↔ s 0 = 0 ∨ s 1 = 0) := by
  revert s
  decide +kernel

theorem certificate :
    Fintype.card R = 24 ∧
    (#{s : R | ∀ C ∈ cycles s, #C ≤ 2} : ℚ) / 24 = 5/12 ∧
    (∀ s : R, afterTurn s 0 = 2 ∧
      (∀ i, afterTurn s i ≤ 4) ∧
      (∀ i j : Fin 4, i.val + 1 = j.val →
        afterTurn s i ≤ afterTurn s j ∧ afterTurn s j ≤ afterTurn s i + 2) ∧
      (Win s ↔ s 0 = 0 ∨ s 1 = 0)) ∧
    (#{s : R | s 0 = 0 ∨ s 1 = 0} : ℚ) / 24 = 1/2 ∧
    (#{s : R | Win s} : ℚ) / 24 = 1/2 ∧ (5/12 : ℚ) < 1/2 ∧
    (∀ p : Plan 4, (#{s : R | Short 2 (reveal p s)} : ℚ) / 24 = 5/12) ∧
    ∀ (k m : ℕ) (p q : Plan k),
      #{s : Row k | Short m (reveal p s)} = #{s : Row k | Short m (reveal q s)} := by
  refine ⟨by rw [Fintype.card_perm, Fintype.card_fin]; decide, closed, play,
    by rw [firstCount]; norm_num, ?_, by norm_num, ?_, ?_⟩
  · have e : (univ.filter Win : Finset R) = (univ.filter fun s : R => s 0 = 0 ∨ s 1 = 0 : Finset R) := by
      ext s
      simp only [mem_filter, mem_univ, true_and]
      exact (play s).2.2.2
    rw [e, firstCount]
    norm_num
  · intro p
    rw [same, stopCount]
    norm_num
  · intro k m p q
    rw [same, same]

end Arche.Lessons.Astra.PermutationsBoxesAndNails2.Witness
