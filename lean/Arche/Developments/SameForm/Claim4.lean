import Arche.Drills.Items.SameForm

set_option autoImplicit false

namespace Arche.Developments.SameForm.Claim4

open Matrix
open Arche.Lessons.Linear.PivotPositions (rowSpace FirstAt)
open Arche.Drills.Items.SameForm (Road exists_firstAt)

/-!
Certificate for the claim `m4` of `dev.lin.pivot.unique.same-form`, stated in the section
"Which conditions were needed?".

`Road A B` says that a finite sequence of row operations turns `A` into `B`, `rowSpace A` is the set of all
combinations of the rows of `A`, and `FirstAt v j` says that the first nonzero entry of `v` stands in the
column `j`.
-/

/-- A staircase: the zero rows come last, and each other row has its first nonzero entry further to the
right than the row just above it. -/
def Staircase {K : Type*} [Field K] {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) : Prop :=
  (∀ i k, i < k → B i = 0 → B k = 0) ∧
  (∀ (i k : Fin m) (j l : Fin n), (k : ℕ) = i + 1 → FirstAt (B i) j → FirstAt (B k) l → j < l)

/-- In a staircase each nonzero row begins further to the right than all rows above it. -/
lemma Staircase.all_above {K : Type*} [Field K] {m n : ℕ} {B : Matrix (Fin m) (Fin n) K}
    (hB : Staircase B) : Arche.Drills.Items.SameForm.Staircase B := by
  refine ⟨hB.1, ?_⟩
  have key (d : ℕ) : ∀ (i k : Fin m) (j l : Fin n), (k : ℕ) = i + d + 1 →
      FirstAt (B i) j → FirstAt (B k) l → j < l := by
    induction d with
    | zero => exact fun i k j l e => hB.2 i k j l e
    | succ d ih =>
      intro i k j l e hj hl
      have hk := k.2
      let a : Fin m := ⟨i + d + 1, by omega⟩
      have ak : a < k := Fin.lt_def.mpr (by simp only [a]; omega)
      obtain ⟨q, hq⟩ := exists_firstAt.mp fun z => exists_firstAt.mpr ⟨l, hl⟩ (hB.1 a k ak z)
      exact (ih i a j q rfl hj hq).trans (hB.2 a k q l (by simp only [a]; omega) hq hl)
  intro i k j l lt
  exact key (k - i - 1) i k j l (by have := Fin.lt_def.mp lt; omega)

/-- The claim `m4`. -/
theorem certificate :
    -- two staircases of the same shape with the same row space: in each row the first nonzero entry
    -- stands in the same column (and a row is zero in both or in none)
    (∀ (K : Type*) [Field K] (m n : ℕ) (B C : Matrix (Fin m) (Fin n) K),
      Staircase B → Staircase C → rowSpace B = rowSpace C →
        ∀ i, (∀ j, FirstAt (B i) j ↔ FirstAt (C i) j) ∧ (B i = 0 ↔ C i = 0)) ∧
    -- two different staircases that row operations reach from one matrix over the rational numbers
    (let A : Matrix (Fin 2) (Fin 3) ℚ := !![1, 2, 3; 3, 4, 5]
      let B : Matrix (Fin 2) (Fin 3) ℚ := !![1, 2, 3; 0, -2, -4]
      let C : Matrix (Fin 2) (Fin 3) ℚ := !![3, 4, 5; 0, 2 / 3, 4 / 3]
      Road A B ∧ Road A C ∧ Staircase B ∧ Staircase C ∧ rowSpace B = rowSpace C ∧ B ≠ C) ∧
    -- over the integers no invertible matrix takes `(2)` to `(1)`
    (¬ ∃ P : Matrix (Fin 1) (Fin 1) ℤ, IsUnit P ∧ P * !![2] = !![1]) := by
  refine ⟨fun K _ m n B C hB hC same i => ?_, ?_, ?_⟩
  · have starts := hB.all_above.same_starts hC.all_above same i
    refine ⟨starts, not_iff_not.mp ?_⟩
    exact exists_firstAt.trans ((exists_congr starts).trans exists_firstAt.symm)
  · intro A B C
    have ab : Road A B := by
      refine .single (.inr (.inr ⟨1, 0, -3, by decide, ?_⟩))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, updateRow_apply] <;> norm_num
    have ac : Road A C := by
      refine .tail (b := !![3, 4, 5; 1, 2, 3]) (.single (.inl ⟨0, 1, by decide, ?_⟩))
        (.inr (.inr ⟨1, 0, -1 / 3, by decide, ?_⟩))
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [A, updateRow_apply]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [C, updateRow_apply] <;> norm_num
    -- a matrix whose first row begins in the first column and whose second row has a `0` there
    have stair (M : Matrix (Fin 2) (Fin 3) ℚ) (h0 : M 0 0 ≠ 0) (h1 : M 1 0 = 0) :
        Staircase M := by
      refine ⟨fun i k lt z => ?_, fun i k j l e hj hl => ?_⟩
      · have : i = 0 := Fin.ext (by have := Fin.lt_def.mp lt; have := k.2; simp only [Fin.val_zero]; omega)
        subst this
        exact absurd (congrFun z 0) h0
      · have hi : i = 0 := Fin.ext (by have := k.2; simp only [Fin.val_zero]; omega)
        have hk : k = 1 := Fin.ext (by have := k.2; simp only [Fin.val_one]; omega)
        subst hi hk
        have j0 : j = 0 := by
          by_contra ne
          exact h0 (hj.2 0 (Fin.pos_of_ne_zero ne))
        subst j0
        refine Fin.pos_of_ne_zero ?_
        rintro rfl
        exact hl.1 h1
    refine ⟨ab, ac, stair B (by simp [B]) (by simp [B]), stair C (by simp [C]) (by simp [C]),
      ab.rowSpace_eq.symm.trans ac.rowSpace_eq, fun h => ?_⟩
    have := congrFun (congrFun h 0) 0
    norm_num [B, C] at this
  · rintro ⟨P, -, h⟩
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply] at this
    omega

end Arche.Developments.SameForm.Claim4
