import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.HowManySolutions

open Matrix

/-!
Certificates for the drills of `library/drills/dev.lin.systems.how-many-solutions.yaml` that are not
older checks. Rows, columns and unknowns are counted from `0` here.
-/

/-! ### Read a reduced matrix -/

section Reduced

variable {K : Type*} [Field K] {m n : ℕ}

/-- The entry in row `i` and column `j` is the first nonzero entry of its row, the pivot. -/
def IsPivot (R : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) : Prop :=
  R i j ≠ 0 ∧ ∀ b < j, R i b = 0

/-- A matrix is reduced, in the words of the drill: the first nonzero entry of each nonzero row is
`1`; it is the only nonzero entry of its column; it stands further to the right than that of the row
above; and the zero rows come last. -/
def IsReduced (R : Matrix (Fin m) (Fin n) K) : Prop :=
  (∀ i j, IsPivot R i j → R i j = 1) ∧
  (∀ i j, IsPivot R i j → ∀ a, a ≠ i → R a j = 0) ∧
  (∀ i k j l, i.val + 1 = k.val → IsPivot R i j → IsPivot R k l → j < l) ∧
  (∀ i k, i < k → (∀ j, R i j = 0) → ∀ j, R k j = 0)

/-- Drill `dev.lin.systems.how-many-solutions/reduced-or-not`, over every field.
The matrices of options 0 and 2 are reduced, those of options 3 and 4 are not. The matrix of option 1
is reduced exactly when `2 = 0` in the field, so it is not reduced over the rational or the real
numbers. Then the reasons: the only pivot of the first matrix is in the second column, and the other
entry of this column is `0`; the pivots of the third are in the columns 1 and 3, and its `5` is in the
column without a pivot; the second has a `2` above its second pivot; in the fourth a zero row stands
above a nonzero one; and in the last, if `2 ≠ 0`, the first pivot is `2`, which is not `1`. -/
theorem reduced_or_not (K : Type*) [Field K] :
    let M₀ : Matrix (Fin 2) (Fin 3) K := !![0, 1, 3; 0, 0, 0]
    let M₁ : Matrix (Fin 2) (Fin 3) K := !![1, 2, 0; 0, 1, 3]
    let M₂ : Matrix (Fin 2) (Fin 3) K := !![1, 5, 0; 0, 0, 1]
    let M₃ : Matrix (Fin 2) (Fin 3) K := !![0, 0, 0; 1, 0, 2]
    let M₄ : Matrix (Fin 2) (Fin 2) K := !![2, 0; 0, 1]
    (IsReduced M₀ ∧ (IsReduced M₁ ↔ (2 : K) = 0) ∧ IsReduced M₂ ∧ ¬ IsReduced M₃ ∧
      ¬ IsReduced M₄) ∧
    ((∀ i j, IsPivot M₀ i j ↔ i = 0 ∧ j = 1) ∧ M₀ 1 1 = 0) ∧
    ((∀ i j, IsPivot M₂ i j ↔ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2)) ∧ M₂ 0 1 = 5) ∧
    (IsPivot M₁ 1 1 ∧ M₁ 0 1 = 2) ∧
    ((∀ j, M₃ 0 j = 0) ∧ M₃ 1 0 ≠ 0) ∧
    ((2 : K) ≠ 0 → IsPivot M₄ 0 0 ∧ M₄ 0 0 = 2 ∧ (2 : K) ≠ 1) := by
  intro M₀ M₁ M₂ M₃ M₄
  have two : (2 : K) ≠ 1 := fun h => one_ne_zero (α := K) (by linear_combination h)
  have p₀ : ∀ i j, IsPivot M₀ i j ↔ i = 0 ∧ j = 1 := by
    simp [Fin.forall_fin_succ, IsPivot, M₀]
  have p₁ : ∀ i j, IsPivot M₁ i j ↔ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by
    simp [Fin.forall_fin_succ, IsPivot, M₁]
  have p₂ : ∀ i j, IsPivot M₂ i j ↔ (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) := by
    simp [Fin.forall_fin_succ, IsPivot, M₂]
  refine ⟨⟨?_, ⟨fun h => ?_, fun h => ?_⟩, ?_, fun h => ?_, fun h => ?_⟩, ⟨p₀, rfl⟩, ⟨p₂, rfl⟩,
    ⟨(p₁ 1 1).2 (by simp), rfl⟩, ⟨by simp [Fin.forall_fin_succ, M₃], by simp [M₃]⟩,
    fun h => ⟨⟨h, by simp⟩, rfl, two⟩⟩
  · simp only [IsReduced, p₀]
    simp [Fin.forall_fin_succ, M₀]
  · exact h.2.1 1 1 ((p₁ 1 1).2 (by simp)) 0 (by decide)
  · simp only [IsReduced, p₁]
    simp [Fin.forall_fin_succ, M₁, h]
  · simp only [IsReduced, p₂]
    simp [Fin.forall_fin_succ, M₂]
  · have := h.2.2.2 0 1 (by decide) (by simp [Fin.forall_fin_succ, M₃]) 0
    simp [M₃] at this
  · by_cases h2 : (2 : K) = 0
    · have := h.2.2.2 0 1 (by decide) (by simp [Fin.forall_fin_succ, M₄, h2]) 1
      simp [M₄] at this
    · exact two (h.1 0 0 ⟨h2, by simp⟩)

end Reduced

/-! ### Count over a finite field -/

/-- Drill `dev.lin.systems.how-many-solutions/possible-numbers`, for every field `K` with 3 elements. A
system of two equations for three unknowns is `Av = b` with a matrix `A` of 2 rows and 3 columns; its
coefficients may be `0`. The numbers of solutions that occur are exactly `0, 3, 9, 27`, so `1` and `6`
do not occur. If there is a solution, there are `3^(3 - r)` of them, where `r` is the rank, and
`r ≤ 2`; the solutions of `Av = 0` have dimension at least `1`. The systems named in the explanation
have `3`, `9`, `27` and `0` solutions. A field with 3 elements exists. -/
theorem possible_numbers :
    (∀ (K : Type*) [Field K], Nat.card K = 3 →
      {k | ∃ (A : Matrix (Fin 2) (Fin 3) K) (b : Fin 2 → K), {v | A *ᵥ v = b}.ncard = k} =
        ({0, 3, 9, 27} : Set ℕ) ∧
      (∀ (A : Matrix (Fin 2) (Fin 3) K) (b : Fin 2 → K),
        {v | A *ᵥ v = b}.ncard ≠ 1 ∧ {v | A *ᵥ v = b}.ncard ≠ 6) ∧
      (∀ A : Matrix (Fin 2) (Fin 3) K, A.rank ≤ 2 ∧
        1 ≤ Module.finrank K (LinearMap.ker A.mulVecLin) ∧
        ∀ b, (∃ v, A *ᵥ v = b) → {v | A *ᵥ v = b}.ncard = 3 ^ (3 - A.rank)) ∧
      {v : Fin 3 → K | v 0 = 0 ∧ v 1 = 0}.ncard = 3 ∧
      {v : Fin 3 → K | v 0 = 0 ∧ v 0 = 0}.ncard = 9 ∧
      {_v : Fin 3 → K | (0 : K) = 0 ∧ (0 : K) = 0}.ncard = 27 ∧
      {v : Fin 3 → K | v 0 = 0 ∧ v 0 = 1}.ncard = 0) ∧
    Nat.card (ZMod 3) = 3 := by
  refine ⟨fun K _ hK => ?_, Nat.card_zmod 3⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; decide)
  have hr : ∀ A : Matrix (Fin 2) (Fin 3) K, A.rank ≤ 2 := fun A => by
    simpa using A.rank_le_card_height
  have hd : ∀ A : Matrix (Fin 2) (Fin 3) K,
      A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = 3 := fun A => by
    rw [← A.finrank_range_mulVecLin]
    exact A.mulVecLin.finrank_range_add_finrank_ker.trans (Module.finrank_fin_fun K)
  have count : ∀ (A : Matrix (Fin 2) (Fin 3) K) b, (∃ v, A *ᵥ v = b) →
      {v | A *ᵥ v = b}.ncard = 3 ^ (3 - A.rank) := by
    rintro A _ ⟨u, rfl⟩
    have e : {v | A *ᵥ v = A *ᵥ u} = (fun k => u + k) '' (LinearMap.ker A.mulVecLin : Set _) := by
      ext v
      constructor
      · intro h
        have h : A *ᵥ v = A *ᵥ u := h
        exact ⟨v - u, by simp [mulVec_sub, h], by simp⟩
      · rintro ⟨k, hk, rfl⟩
        have hk : A *ᵥ k = 0 := hk
        simp [mulVec_add, hk]
    rw [e, Set.ncard_image_of_injective _ (add_right_injective u)]
    have := Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker A.mulVecLin)
    rw [hK] at this
    rw [show 3 - A.rank = Module.finrank K (LinearMap.ker A.mulVecLin) by have := hd A; omega]
    exact this
  have c1 : {v : Fin 3 → K | v 0 = 0 ∧ v 1 = 0}.ncard = 3 := by
    have e : {v : Fin 3 → K | v 0 = 0 ∧ v 1 = 0} = Set.range fun t : K => ![0, 0, t] := by
      ext v
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨v 2, funext fun i => ?_⟩
        fin_cases i
        exacts [h0.symm, h1.symm, rfl]
      · rintro ⟨t, rfl⟩
        exact ⟨rfl, rfl⟩
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ fun s t h => congrFun h 2,
      Set.ncard_univ, hK]
  have c2 : {v : Fin 3 → K | v 0 = 0 ∧ v 0 = 0}.ncard = 9 := by
    have e : {v : Fin 3 → K | v 0 = 0 ∧ v 0 = 0} =
        Set.range fun t : K × K => ![0, t.1, t.2] := by
      ext v
      constructor
      · rintro ⟨h0, -⟩
        refine ⟨(v 1, v 2), funext fun i => ?_⟩
        fin_cases i
        exacts [h0.symm, rfl, rfl]
      · rintro ⟨t, rfl⟩
        exact ⟨rfl, rfl⟩
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _
      fun s t h => Prod.ext (congrFun h 1) (congrFun h 2), Set.ncard_univ, Nat.card_prod, hK]
  have c3 : {v : Fin 3 → K | (0 : K) = 0 ∧ (0 : K) = 0}.ncard = 27 := by
    simp [Set.ncard_univ, Nat.card_fun, hK]
  have c4 : {v : Fin 3 → K | v 0 = 0 ∧ v 0 = 1}.ncard = 0 := by
    have e : {v : Fin 3 → K | v 0 = 0 ∧ v 0 = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro v ⟨h, h'⟩
      exact zero_ne_one (h.symm.trans h')
    rw [e, Set.ncard_empty]
  -- the only possible numbers
  have only : ∀ (A : Matrix (Fin 2) (Fin 3) K) b,
      {v | A *ᵥ v = b}.ncard ∈ ({0, 3, 9, 27} : Set ℕ) := by
    intro A b
    by_cases h : ∃ v, A *ᵥ v = b
    · rw [count A b h]
      have := hr A
      interval_cases A.rank <;> simp
    · have e : {v | A *ᵥ v = b} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun v hv => h ⟨v, hv⟩
      simp [e]
  refine ⟨Set.Subset.antisymm ?_ ?_, fun A b => ?_, fun A => ⟨hr A, ?_, count A⟩, c1, c2, c3, c4⟩
  · rintro _ ⟨A, b, rfl⟩
    exact only A b
  · rintro k (rfl | rfl | rfl | rfl)
    · refine ⟨!![1, 0, 0; 1, 0, 0], ![0, 1], ?_⟩
      refine Eq.trans (congrArg Set.ncard ?_) c4
      ext v
      simp [funext_iff, Fin.forall_fin_succ, dotProduct, Fin.sum_univ_succ]
    · refine ⟨!![1, 0, 0; 0, 1, 0], ![0, 0], ?_⟩
      refine Eq.trans (congrArg Set.ncard ?_) c1
      ext v
      simp [funext_iff, Fin.forall_fin_succ, dotProduct, Fin.sum_univ_succ]
    · refine ⟨!![1, 0, 0; 1, 0, 0], ![0, 0], ?_⟩
      refine Eq.trans (congrArg Set.ncard ?_) c2
      ext v
      simp [funext_iff, Fin.forall_fin_succ, dotProduct, Fin.sum_univ_succ]
    · refine ⟨!![0, 0, 0; 0, 0, 0], ![0, 0], ?_⟩
      refine Eq.trans (congrArg Set.ncard ?_) c3
      ext v
      simp [dotProduct, Fin.sum_univ_succ]
  · have := only A b
    constructor <;> intro h <;> simp [h] at this
  · have := hr A
    have := hd A
    omega

end Arche.Drills.Items.HowManySolutions
