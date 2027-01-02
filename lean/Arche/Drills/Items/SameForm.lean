import Arche.Lessons.Linear.UniqueByPivots
import Arche.Lessons.Rings.RowRepresentatives
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SameForm

/-!
Certificates for the drills of `library/drills/dev.lin.pivot.unique.same-form.yaml`.

Rows and columns are numbered from `0` here and from `1` in the drills. `rowSpace A` is the set of all
combinations of the rows of `A`, `Reduced A` says that `A` is a reduced matrix, `Leads A i j` that the
row `i` has its pivot in the column `j`, and `FirstAt v j` that the first nonzero entry of `v` stands in
the place `j`.
-/

open Matrix
open Arche.Pivots (Leads Reduced)
open Arche.RowRepresentatives (Moves Rel swapRows addRows equivalence existence elementary)
open Arche.Lessons.Linear.PivotPositions (rowSpace FirstAt positions pivots occurs firstPositions)
open Arche.Lessons.Linear.UniqueByPivots (equal_of_rowSpace rowSpace_mul_subset rowSpace_eq_iff)

section General

variable {K : Type*} [Field K] {m n : ℕ}

/-- One step: exchange two rows, multiply a row by a number other than `0`, or add a multiple of one
row to another. -/
def Step (A B : Matrix (Fin m) (Fin n) K) : Prop :=
  (∃ i j, i ≠ j ∧ B = (A.updateRow i (A j)).updateRow j (A i)) ∨
  (∃ i, ∃ c : K, c ≠ 0 ∧ B = A.updateRow i (c • A i)) ∨
  (∃ i j, ∃ c : K, i ≠ j ∧ B = A.updateRow i (A i + c • A j))

/-- Row operations turn `A` into `B`: there is a finite sequence of steps, possibly empty. -/
def Road (A B : Matrix (Fin m) (Fin n) K) : Prop := Relation.ReflTransGen Step A B

/-- The product with `swapRows` exchanges two rows. -/
lemma swapRows_mul (A : Matrix (Fin m) (Fin n) K) {i j : Fin m} (h : i ≠ j) :
    swapRows (K := K) i j * A = (A.updateRow i (A j)).updateRow j (A i) := by
  ext a b
  have e : (swapRows (K := K) i j * A) a b = A (Equiv.swap i j a) b := by
    simp [swapRows, Matrix.mul_apply]
  rw [e]
  by_cases hj : a = j
  · subst hj; simp
  by_cases hi : a = i
  · subst hi; simp [updateRow_apply, h]
  · simp [updateRow_apply, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The product with `addRows` adds multiples of the row `k` to the rows. -/
lemma addRows_mul (A : Matrix (Fin m) (Fin n) K) (k a : Fin m) (c : Fin m → K) (b : Fin n) :
    (addRows k c * A) a b = A a b + c a * A k b := by
  rw [addRows, Matrix.add_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, ite_mul]

/-- A step is an elementary operation in the sense of `Moves`. -/
lemma Step.moves {A B : Matrix (Fin m) (Fin n) K} (h : Step A B) : Moves A B := by
  obtain ⟨i, j, h, rfl⟩ | ⟨i, c, hc, rfl⟩ | ⟨i, j, c, h, rfl⟩ := h
  · rw [← swapRows_mul A h]
    exact .swap A i j h
  · have e : A.updateRow i (c • A i) = addRows i (Pi.single i (c - 1)) * A := by
      ext a b
      rw [addRows_mul]
      by_cases ha : a = i
      · subst ha; simp; ring
      · simp [updateRow_apply, ha]
    rw [e]
    exact .change A i i _ (fun a ha => by simp [ha]) (by simpa using hc)
  · have e : A.updateRow i (A i + c • A j) = addRows j (Pi.single i c) * A := by
      ext a b
      rw [addRows_mul]
      by_cases ha : a = i
      · subst ha; simp
      · simp [updateRow_apply, ha]
    rw [e]
    exact .change A j i _ (fun a ha => by simp [ha]) (by simp [h.symm])

/-- An elementary operation in the sense of `Moves` is a sequence of steps. -/
lemma road_of_moves {A B : Matrix (Fin m) (Fin n) K} (h : Moves A B) : Road A B := by
  induction h with
  | refl A => exact .refl
  | swap A i j h => exact .single (.inl ⟨i, j, h, swapRows_mul A h⟩)
  | change A k t c support unit =>
    refine .single (.inr ?_)
    by_cases h : k = t
    · subst h
      refine .inl ⟨k, 1 + c k, unit, ?_⟩
      ext a b
      rw [addRows_mul]
      by_cases ha : a = k
      · subst ha; simp; ring
      · simp [updateRow_apply, ha, support a ha]
    · refine .inr ⟨t, k, c t, fun e => h e.symm, ?_⟩
      ext a b
      rw [addRows_mul]
      by_cases ha : a = t
      · subst ha; simp
      · simp [updateRow_apply, ha, support a ha]
  | trans _ _ h g => exact Relation.ReflTransGen.trans h g

/-- Row operations turn `A` into `B` exactly when `B = PA` with an invertible `P`. -/
lemma road_iff_rel {A B : Matrix (Fin m) (Fin n) K} : Road A B ↔ Rel A B := by
  constructor
  · intro h
    induction h with
    | refl => exact equivalence.refl _
    | tail _ s ih => exact equivalence.trans ih s.moves.rel
  · exact fun h => road_of_moves ((elementary A B).mpr h)

/-- Row operations can be undone. -/
lemma Road.symm {A B : Matrix (Fin m) (Fin n) K} (h : Road A B) : Road B A :=
  road_iff_rel.mpr (equivalence.symm (road_iff_rel.mp h))

/-- Row operations keep the row space. -/
lemma Road.rowSpace_eq {A B : Matrix (Fin m) (Fin n) K} (h : Road A B) :
    rowSpace A = rowSpace B := by
  have sub {A B : Matrix (Fin m) (Fin n) K} (h : Road A B) : rowSpace B ⊆ rowSpace A := by
    obtain ⟨P, rfl⟩ := road_iff_rel.mp h
    exact rowSpace_mul_subset _ _
  exact Set.Subset.antisymm (sub h.symm) (sub h)

/-- The row space decides the class. -/
lemma road_iff_rowSpace {A B : Matrix (Fin m) (Fin n) K} :
    Road A B ↔ rowSpace A = rowSpace B := by
  refine ⟨Road.rowSpace_eq, fun h => ?_⟩
  obtain ⟨R, hR, redR⟩ := existence A
  obtain ⟨S, hS, redS⟩ := existence B
  have hR := road_iff_rel.mpr hR
  have hS := road_iff_rel.mpr hS
  have e : R = S := equal_of_rowSpace redR redS
    (hS.rowSpace_eq.symm.trans (h.symm.trans hR.rowSpace_eq))
  subst e
  exact Relation.ReflTransGen.trans hR hS.symm

/-- The row space as a subspace. -/
lemma coe_span (A : Matrix (Fin m) (Fin n) K) :
    (Submodule.span K (Set.range A.row) : Set (Fin n → K)) = rowSpace A := by
  ext v
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  rw [funext_iff]
  refine forall_congr' fun b => ?_
  simp [Finset.sum_apply, eq_comm]

/-- Row operations keep the solutions of `Av = 0`. -/
lemma Road.solutions {A B : Matrix (Fin m) (Fin n) K} (h : Road A B) :
    {v | A *ᵥ v = 0} = {v | B *ᵥ v = 0} := by
  have sub {A B : Matrix (Fin m) (Fin n) K} (h : Road A B) :
      {v | A *ᵥ v = 0} ⊆ {v | B *ᵥ v = 0} := by
    obtain ⟨P, rfl⟩ := road_iff_rel.mp h
    intro v hv
    change A *ᵥ v = 0 at hv
    change (_ * A) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact Set.Subset.antisymm (sub h) (sub h.symm)

/-- Row operations keep the rank. -/
lemma Road.rank_eq {A B : Matrix (Fin m) (Fin n) K} (h : Road A B) : A.rank = B.rank := by
  have e : Submodule.span K (Set.range A.row) = Submodule.span K (Set.range B.row) :=
    SetLike.coe_injective (by rw [coe_span, coe_span, h.rowSpace_eq])
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row, e]

end General

/-! ### What stays, and what does not -/

/-- Drill `dev.lin.pivot.unique.same-form/unchanged-by-row-operations`.
Options 0, 2, 3: no step changes the set of all combinations of the rows, the set of all `v` with
`Av = 0`, or the rank, for every matrix over every field.
Option 1: over every field a step turns the matrix with the rows `(1)`, `(1)` into the one with the rows
`(1)`, `(0)`, and this changes the set of all combinations of the columns.
Not used by the drill: a step turns the identity matrix with two rows over the rational numbers, with determinant
`1`, into a matrix with determinant `-1`.
The rest is the explanation: a step can be undone; the rank is the dimension of the space of the
combinations of the rows; the column `1, 1` is not a multiple of the column `1, 0`; and an exchange of
two rows changes the sign of the determinant of any square matrix. -/
theorem unchanged_by_row_operations {K : Type*} [Field K] :
    ((∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) K), Step A B → rowSpace A = rowSpace B) ∧
      (∃ A B : Matrix (Fin 2) (Fin 1) K, A = !![1; 1] ∧ B = !![1; 0] ∧ Step A B ∧
        rowSpace Aᵀ ≠ rowSpace Bᵀ) ∧
      (∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) K), Step A B →
        {v | A *ᵥ v = 0} = {v | B *ᵥ v = 0}) ∧
      (∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) K), Step A B → A.rank = B.rank) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℚ, Step A B ∧ A.det = 1 ∧ B.det = -1)) ∧
    (∀ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) K), Step A B → Road B A) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
      (Submodule.span K (Set.range A.row) : Set (Fin n → K)) = rowSpace A ∧
      A.rank = Module.finrank K (Submodule.span K (Set.range A.row))) ∧
    (¬ ∃ c : K, (![1, 1] : Fin 2 → K) = c • ![1, 0]) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n), i ≠ j →
      ((A.updateRow i (A j)).updateRow j (A i)).det = -A.det) := by
  refine ⟨⟨fun m n A B h => Road.rowSpace_eq (.single h), ⟨_, _, rfl, rfl, ?_, ?_⟩,
    fun m n A B h => Road.solutions (.single h), fun m n A B h => Road.rank_eq (.single h),
    ⟨1, !![0, 1; 1, 0], .inl ⟨0, 1, by decide, ?_⟩, det_one, by simp [det_fin_two]⟩⟩,
    fun m n A B h => Road.symm (.single h),
    fun m n A => ⟨coe_span A, (Matrix.finrank_span_range_row A).symm⟩, ?_,
    fun n A i j h => Arche.Pivots.exchange A i j h⟩
  · refine .inr (.inr ⟨1, 0, -1, by decide, ?_⟩)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [updateRow_apply]
  · intro h
    have mem : (![1, 1] : Fin 2 → K) ∈ rowSpace (!![1; 1] : Matrix (Fin 2) (Fin 1) K)ᵀ :=
      ⟨1, fun b => by fin_cases b <;> simp⟩
    rw [h] at mem
    obtain ⟨c, hc⟩ := mem
    simpa using hc 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [updateRow_apply]
  · rintro ⟨c, hc⟩
    simpa using congrFun hc 1

/-! ### From the space to the matrix -/

/-- Drill `dev.lin.pivot.unique.same-form/matrix-from-its-row-space`. Let `R` be a reduced matrix with
rational entries, four columns and any number of rows, whose combinations of rows are exactly the
vectors `(s, 2s, t, s - t)`. Then it has at least two rows, the pivots of the first two stand in the
columns `1` and `3` (here `0` and `2`), these rows are `(1, 2, 0, 1)` and `(0, 0, 1, -1)`, so that their
last entries are `1` and `-1`, and all further rows are zero. There is such a matrix. A vector
`(s, 2s, t, s - t)` begins in the first place if `s ≠ 0`, and in the third if `s = 0` and `t ≠ 0`. -/
theorem matrix_from_its_row_space :
    (∀ (m : ℕ) (R : Matrix (Fin m) (Fin 4) ℚ), Reduced R →
      rowSpace R = {v | ∃ s t : ℚ, v = ![s, 2 * s, t, s - t]} →
      ∃ h : 2 ≤ m,
        (Leads R ⟨0, by omega⟩ 0 ∧ Leads R ⟨1, by omega⟩ 2 ∧
          R ⟨0, by omega⟩ 3 = 1 ∧ R ⟨1, by omega⟩ 3 = -1) ∧
        R ⟨0, by omega⟩ = ![1, 2, 0, 1] ∧ R ⟨1, by omega⟩ = ![0, 0, 1, -1] ∧
        ∀ i : Fin m, 2 ≤ (i : ℕ) → R i = 0) ∧
    (Reduced (!![1, 2, 0, 1; 0, 0, 1, -1] : Matrix (Fin 2) (Fin 4) ℚ) ∧
      rowSpace (!![1, 2, 0, 1; 0, 0, 1, -1] : Matrix (Fin 2) (Fin 4) ℚ) =
        {v | ∃ s t : ℚ, v = ![s, 2 * s, t, s - t]}) ∧
    (∀ s t : ℚ, (s ≠ 0 → FirstAt ![s, 2 * s, t, s - t] 0) ∧
      (s = 0 → t ≠ 0 → FirstAt ![s, 2 * s, t, s - t] 2)) := by
  have starts : ∀ s t : ℚ, (s ≠ 0 → FirstAt ![s, 2 * s, t, s - t] 0) ∧
      (s = 0 → t ≠ 0 → FirstAt ![s, 2 * s, t, s - t] 2) := by
    intro s t
    refine ⟨fun h => ⟨by simpa using h, fun b hb => absurd hb (Fin.not_lt_zero b)⟩,
      fun h h' => ⟨by simpa using h', fun b hb => ?_⟩⟩
    subst h
    fin_cases b
    · simp
    · simp
    · exact absurd hb (by decide)
    · exact absurd hb (by decide)
  have l0 : Leads (!![1, 2, 0, 1; 0, 0, 1, -1] : Matrix (Fin 2) (Fin 4) ℚ) 0 0 := by
    simp [Leads, Fin.forall_fin_succ]
  have l1 : Leads (!![1, 2, 0, 1; 0, 0, 1, -1] : Matrix (Fin 2) (Fin 4) ℚ) 1 2 := by
    simp [Leads, Fin.forall_fin_succ, Fin.exists_fin_succ]
  have space : rowSpace (!![1, 2, 0, 1; 0, 0, 1, -1] : Matrix (Fin 2) (Fin 4) ℚ) =
      {v | ∃ s t : ℚ, v = ![s, 2 * s, t, s - t]} := by
    ext v
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c 0, c 1, funext fun b => ?_⟩
      rw [hc]
      fin_cases b <;> simp [Fin.sum_univ_two] <;> ring
    · rintro ⟨s, t, rfl⟩
      refine ⟨![s, t], fun b => ?_⟩
      fin_cases b <;> simp [Fin.sum_univ_two] <;> ring
  refine ⟨fun m R hR same => ?_, ⟨Fin.forall_fin_two.mpr ⟨.inr ⟨0, l0⟩, .inr ⟨2, l1⟩⟩, space⟩,
    starts⟩
  -- The pivot columns are the places where the vectors begin.
  have piv : pivots R = {0, 2} := by
    rw [← (firstPositions R hR).1]
    ext j
    constructor
    · rintro ⟨v, hv, hj⟩
      rw [same] at hv
      obtain ⟨s, t, rfl⟩ := hv
      have uniq {p : Fin 4} (h : FirstAt ![s, 2 * s, t, s - t] p) : j = p :=
        le_antisymm (le_of_not_gt fun lt => h.1 (hj.2 p lt))
          (le_of_not_gt fun lt => hj.1 (h.2 j lt))
      by_cases hs : s = 0
      · by_cases ht : t = 0
        · subst hs ht
          exact absurd (by fin_cases j <;> simp) hj.1
        · exact .inr (uniq ((starts s t).2 hs ht))
      · exact .inl (uniq ((starts s t).1 hs))
    · rintro (rfl | rfl)
      · exact ⟨_, same ▸ ⟨1, 0, rfl⟩, (starts 1 0).1 one_ne_zero⟩
      · exact ⟨_, same ▸ ⟨0, 1, rfl⟩, (starts 0 1).2 rfl one_ne_zero⟩
  obtain ⟨a, ha⟩ : (0 : Fin 4) ∈ pivots R := by rw [piv]; simp
  obtain ⟨b, hb⟩ : (2 : Fin 4) ∈ pivots R := by rw [piv]; simp
  have same_row {i k : Fin m} {j : Fin 4} (hi : Leads R i j) (hk : Leads R k j) : i = k := by
    by_contra ne
    have := (hi.1 i).symm.trans (hk.1 i)
    simp [ne] at this
  have nonzero (i : Fin m) (hi : R i ≠ 0) : i = a ∨ i = b := by
    obtain ⟨j, hj⟩ := (hR i).resolve_left fun z => hi (funext z)
    have mem : j ∈ pivots R := ⟨i, hj⟩
    rw [piv] at mem
    obtain rfl | rfl := mem
    · exact .inl (same_row hj ha)
    · exact .inr (same_row hj hb)
  have a0 : (a : ℕ) = 0 := by
    by_contra h
    obtain ⟨c, hc, -⟩ := ha.2.2 ⟨0, by omega⟩ (Fin.lt_def.mpr (by simp; omega))
    exact absurd hc (Fin.not_lt_zero c)
  have ne : a ≠ b := by
    rintro rfl
    exact (occurs ha).2.1 (hb.2.1 0 (by decide))
  have b1 : (b : ℕ) = 1 := by
    have h0 : (b : ℕ) ≠ 0 := fun h => ne (Fin.ext (a0.trans h.symm))
    by_contra h
    obtain ⟨c, -, hc⟩ := hb.2.2 ⟨1, by omega⟩ (Fin.lt_def.mpr (by simp; omega))
    rcases nonzero ⟨1, by omega⟩ (fun z => hc (congrFun z c)) with e | e
    · have := congrArg Fin.val e
      simp [a0] at this
    · have := congrArg Fin.val e
      simp at this
      omega
  have hm : 2 ≤ m := by have := b.2; omega
  have ea : (⟨0, by omega⟩ : Fin m) = a := Fin.ext a0.symm
  have eb : (⟨1, by omega⟩ : Fin m) = b := Fin.ext b1.symm
  have ra : R a = ![1, 2, 0, 1] := by
    have mem := (occurs ha).1
    rw [same] at mem
    obtain ⟨s, t, e⟩ := mem
    have hs : s = 1 := by simpa [e] using ha.1 a
    have ht : t = 0 := by simpa [e, ne] using hb.1 a
    rw [e, hs, ht]
    norm_num
  have rb : R b = ![0, 0, 1, -1] := by
    have mem := (occurs hb).1
    rw [same] at mem
    obtain ⟨s, t, e⟩ := mem
    have hs : s = 0 := by simpa [e, ne.symm] using ha.1 b
    have ht : t = 1 := by simpa [e] using hb.1 b
    rw [e, hs, ht]
    norm_num
  refine ⟨hm, ?_⟩
  rw [ea, eb]
  refine ⟨⟨ha, hb, by rw [ra]; rfl, by rw [rb]; rfl⟩, ra, rb, fun i hi => ?_⟩
  by_contra h
  rcases nonzero i h with rfl | rfl <;> omega

/-! ### The whole road as one matrix -/

/-- Drill `dev.lin.pivot.unique.same-form/the-matrix-of-a-road`, over any field. For the matrix `A` with
the rows `(1, 2)`, `(2, 5)` the only matrix `P` with `PA` the identity matrix is the one with the rows
`(5, -2)`, `(-2, 1)`. Row operations turn `A` into the identity matrix: subtract `2` times the first row
from the second, then `2` times the second from the first. After the first step the matrix is `P₁A`, where
`P₁` has the second row `(-2, 1)`; and `(1, 0) - 2(-2, 1) = (5, -2)`. `P` is the inverse of `A`. -/
theorem the_matrix_of_a_road {K : Type*} [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := !![1, 2; 2, 5]
    let A₁ : Matrix (Fin 2) (Fin 2) K := !![1, 2; 0, 1]
    (∀ P : Matrix (Fin 2) (Fin 2) K, P * A = 1 ↔ P 0 0 = 5 ∧ P 0 1 = -2 ∧ P 1 0 = -2 ∧ P 1 1 = 1) ∧
    Road A 1 ∧
    (A.updateRow 1 (A 1 + (-2 : K) • A 0) = A₁ ∧ A₁.updateRow 0 (A₁ 0 + (-2 : K) • A₁ 1) = 1) ∧
    (!![1, 0; -2, 1] * A = A₁ ∧ (![1, 0] - (2 : K) • ![-2, 1] : Fin 2 → K) = ![5, -2]) ∧
    A⁻¹ = !![5, -2; -2, 1] := by
  intro A A₁
  have left : !![5, -2; -2, 1] * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  have right : A * !![5, -2; -2, 1] = 1 := mul_eq_one_comm.mp left
  have s1 : A.updateRow 1 (A 1 + (-2 : K) • A 0) = A₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, A₁, updateRow_apply]
    ring
  have s2 : A₁.updateRow 0 (A₁ 0 + (-2 : K) • A₁ 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₁, updateRow_apply]
  refine ⟨fun P => ⟨fun h => ?_, fun ⟨a, b, c, d⟩ => ?_⟩, ?_, ⟨s1, s2⟩, ⟨?_, ?_⟩,
    Matrix.inv_eq_left_inv left⟩
  · have e : P = !![5, -2; -2, 1] := by
      rw [← Matrix.mul_one P, ← right, ← Matrix.mul_assoc, h, Matrix.one_mul]
    subst e
    simp
  · have e : P = !![5, -2; -2, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d]
    rw [e, left]
  · exact .tail (.single (.inr (.inr ⟨1, 0, -2, by decide, s1.symm⟩)))
      (.inr (.inr ⟨0, 1, -2, by decide, s2.symm⟩))
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, A₁]
    ring
  · ext j
    fin_cases j <;> simp
    norm_num

/-! ### Sort the matrices -/

/-- Two matrices of the same shape belong to one class if row operations turn the one into the
other. -/
def classes (K : Type*) [Field K] (m n : ℕ) : Setoid (Matrix (Fin m) (Fin n) K) where
  r := Road
  iseqv := ⟨fun _ => .refl, Road.symm, Relation.ReflTransGen.trans⟩

/-- There are as many classes as reduced matrices, because each class contains exactly one. -/
lemma card_classes (K : Type*) [Field K] (m n : ℕ) :
    Nat.card (Quotient (classes K m n)) =
      Nat.card {R : Matrix (Fin m) (Fin n) K // Reduced R} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun R => Quotient.mk (classes K m n) R.1) ⟨?_, ?_⟩)
  · intro R S h
    have road : Road R.1 S.1 := Quotient.exact (s := classes K m n) h
    exact Subtype.ext (equal_of_rowSpace R.2 S.2 road.rowSpace_eq.symm)
  · intro c
    induction c using Quotient.inductionOn with
    | h A =>
      obtain ⟨B, rel, red⟩ := existence A
      exact ⟨⟨B, red⟩, Quotient.sound (s := classes K m n) (road_iff_rel.mpr rel).symm⟩

/-- The reduced matrices with two rows and two columns. -/
lemma reduced_two {K : Type*} [Field K] (R : Matrix (Fin 2) (Fin 2) K) :
    Reduced R ↔ R = 0 ∨ (∃ s, R = !![1, s; 0, 0]) ∨ R = !![0, 1; 0, 0] ∨ R = 1 := by
  constructor
  · intro hR
    rcases hR 1 with z | ⟨j, hj⟩
    · rcases hR 0 with y | ⟨j, hj⟩
      · left
        ext a b
        fin_cases a <;> simp [y, z]
      · have p := hj.1 0
        have q := hj.2.1
        fin_cases j
        · refine .inr (.inl ⟨R 0 1, ?_⟩)
          ext a b
          fin_cases a <;> fin_cases b <;> simp_all
        · refine .inr (.inr (.inl ?_))
          have q := q 0 (by decide)
          ext a b
          fin_cases a <;> fin_cases b <;> simp_all
    · obtain ⟨b, hb, nz⟩ := hj.2.2 0 (by decide)
      have j1 : j = 1 := by fin_cases j; exacts [absurd hb (Fin.not_lt_zero b), rfl]
      subst j1
      have b0 : b = 0 := by fin_cases b; exacts [rfl, absurd hb (by decide)]
      subst b0
      rcases hR 0 with y | ⟨k, hk⟩
      · exact absurd (y 0) nz
      · have k0 : k = 0 := by
          fin_cases k
          · rfl
          · exact absurd (hk.2.1 0 (by decide)) nz
        subst k0
        refine .inr (.inr (.inr ?_))
        ext a b
        fin_cases b
        · simpa [Matrix.one_apply] using hk.1 a
        · simpa [Matrix.one_apply] using hj.1 a
  · rintro (rfl | ⟨s, rfl⟩ | rfl | rfl)
    · exact fun i => .inl fun j => rfl
    · exact Fin.forall_fin_two.mpr ⟨.inr ⟨0, by simp [Leads, Fin.forall_fin_succ]⟩,
        .inl (by simp [Fin.forall_fin_succ])⟩
    · exact Fin.forall_fin_two.mpr ⟨.inr ⟨1, by simp [Leads, Fin.forall_fin_succ]⟩,
        .inl (by simp [Fin.forall_fin_succ])⟩
    · exact Fin.forall_fin_two.mpr ⟨.inr ⟨0, by simp [Leads, Fin.forall_fin_succ]⟩,
        .inr ⟨1, by simp [Leads, Fin.forall_fin_two]⟩⟩

/-- Over a field with `q` elements there are `q + 3` reduced matrices with two rows and two
columns. -/
lemma card_reduced_two (K : Type*) [Field K] [Finite K] :
    Nat.card {R : Matrix (Fin 2) (Fin 2) K // Reduced R} = Nat.card K + 3 := by
  let f : K ⊕ Fin 3 → Matrix (Fin 2) (Fin 2) K :=
    Sum.elim (fun s => !![1, s; 0, 0]) ![0, !![0, 1; 0, 0], 1]
  have inj : Function.Injective f := by
    have entry {x y} (h : f x = f y) (i j : Fin 2) : f x i j = f y i j := by rw [h]
    rintro (s | i) (t | j) h
    · simpa [f] using entry h 0 1
    · exfalso
      have a := entry h 0 0
      have b := entry h 1 1
      fin_cases j <;> simp [f] at a b
    · exfalso
      have a := entry h 0 0
      have b := entry h 1 1
      fin_cases i <;> simp [f] at a b
    · have a := entry h 0 0
      have b := entry h 0 1
      fin_cases i <;> fin_cases j <;> simp [f] at a b ⊢
  have range (R : Matrix (Fin 2) (Fin 2) K) : Reduced R ↔ R ∈ Set.range f := by
    rw [reduced_two]
    simp only [Set.mem_range, Sum.exists, Fin.exists_fin_succ, f]
    simp [eq_comm]
    tauto
  rw [Nat.card_congr (Equiv.subtypeEquivRight range),
    Nat.card_congr (Equiv.ofInjective f inj).symm, Nat.card_sum]
  simp

/-- Over a field with two elements every matrix with one row and three columns has one of the four
reduced shapes. -/
lemma one_row {K : Type*} [Field K] (h : Nat.card K = 2) (R : Matrix (Fin 1) (Fin 3) K) :
    (∃ s t, R = !![1, s, t]) ∨ (∃ s, R = !![0, 1, s]) ∨ R = !![0, 0, 1] ∨ R = 0 := by
  have two (x : K) (hx : x ≠ 0) : x = 1 := by
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype K := Fintype.ofFinite K
    have e := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [← Nat.card_eq_fintype_card, h, pow_one] at e
  by_cases a : R 0 0 = 0
  · by_cases b : R 0 1 = 0
    · by_cases c : R 0 2 = 0
      · refine .inr (.inr (.inr ?_))
        ext i j
        fin_cases i; fin_cases j <;> simp [a, b, c]
      · refine .inr (.inr (.inl ?_))
        ext i j
        fin_cases i; fin_cases j <;> simp [a, b, two _ c]
    · refine .inr (.inl ⟨R 0 2, ?_⟩)
      ext i j
      fin_cases i; fin_cases j <;> simp [a, two _ b]
  · refine .inl ⟨R 0 1, R 0 2, ?_⟩
    ext i j
    fin_cases i; fin_cases j <;> simp [two _ a]

/-- Matrices of the four shapes with one row and three columns are reduced, over any field. -/
lemma one_row_reduced {K : Type*} [Field K] (R : Matrix (Fin 1) (Fin 3) K)
    (h : (∃ s t, R = !![1, s, t]) ∨ (∃ s, R = !![0, 1, s]) ∨ R = !![0, 0, 1] ∨ R = 0) :
    Reduced R := by
  have lead {j : Fin 3} (h1 : R 0 j = 1) (h0 : ∀ b < j, R 0 b = 0) : Reduced R := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine .inr ⟨j, fun a => ?_, h0, fun a ha => absurd ha (Fin.not_lt_zero a)⟩
    obtain rfl : a = 0 := Subsingleton.elim _ _
    simpa using h1
  obtain ⟨s, t, rfl⟩ | ⟨s, rfl⟩ | rfl | rfl := h
  · exact lead (j := 0) rfl fun b hb => absurd hb (Fin.not_lt_zero b)
  · exact lead (j := 1) rfl fun b hb => by fin_cases b <;> simp_all
  · exact lead (j := 2) rfl fun b hb => by fin_cases b <;> simp_all
  · exact fun i => .inl fun j => rfl

/-- Drill `dev.lin.pivot.unique.same-form/count-the-classes`. For matrices with two rows and two columns
there are `6` classes over every field with `3` elements and `8` over every field with `5` elements; for
one row and three columns there are `8` over every field with `2` elements.
There are as many classes as reduced matrices. With two rows and two columns the reduced matrices are
the zero matrix, those with the rows `(1, s)`, `(0, 0)`, the one with the rows `(0, 1)`, `(0, 0)`, and
the identity matrix, and over a field with `q` elements these are `q + 3`. With one row and three columns
over a field with two elements every matrix is reduced, and is `(1, s, t)`, `(0, 1, s)`, `(0, 0, 1)` or
`(0, 0, 0)`. -/
theorem count_the_classes {K : Type*} [Field K] :
    ((Nat.card K = 3 → Nat.card (Quotient (classes K 2 2)) = 6) ∧
      (Nat.card K = 5 → Nat.card (Quotient (classes K 2 2)) = 8) ∧
      (Nat.card K = 2 → Nat.card (Quotient (classes K 1 3)) = 8)) ∧
    (∀ m n, Nat.card (Quotient (classes K m n)) =
      Nat.card {R : Matrix (Fin m) (Fin n) K // Reduced R}) ∧
    (∀ R : Matrix (Fin 2) (Fin 2) K,
      Reduced R ↔ R = 0 ∨ (∃ s, R = !![1, s; 0, 0]) ∨ R = !![0, 1; 0, 0] ∨ R = 1) ∧
    (Finite K → Nat.card (Quotient (classes K 2 2)) = Nat.card K + 3) ∧
    (Nat.card K = 2 → ∀ R : Matrix (Fin 1) (Fin 3) K, Reduced R ∧
      ((∃ s t, R = !![1, s, t]) ∨ (∃ s, R = !![0, 1, s]) ∨ R = !![0, 0, 1] ∨ R = 0)) := by
  have two (_ : Finite K) : Nat.card (Quotient (classes K 2 2)) = Nat.card K + 3 := by
    rw [card_classes, card_reduced_two]
  have all (h : Nat.card K = 2) (R : Matrix (Fin 1) (Fin 3) K) : Reduced R :=
    one_row_reduced R (one_row h R)
  refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, card_classes K, reduced_two, two,
    fun h R => ⟨all h R, one_row h R⟩⟩
  · rw [two (Nat.finite_of_card_ne_zero (by omega)), h]
  · rw [two (Nat.finite_of_card_ne_zero (by omega)), h]
  · rw [card_classes, Nat.card_congr (Equiv.subtypeUnivEquiv (all h))]
    change Nat.card (Fin 1 → Fin 3 → K) = 8
    rw [Nat.card_fun, Nat.card_fun, h]
    simp

/-- Drill `dev.lin.pivot.unique.same-form/same-solutions-same-class`. If `A` and `B` are matrices of the
same shape over a field and `Av = 0` and `Bv = 0` have the same solutions, then row operations turn `A`
into `B`. The rest is the explanation. With the rows of `B` written under those of `A` one gets a matrix
`C` with the same solutions of `Cv = 0` as `A`; the rank is the number of columns minus the dimension of
the space of solutions; so `A` and `C` have the same rank, and `A` and `B` have the same row space, which
decides the class. -/
theorem same_solutions_same_class {K : Type*} [Field K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (h : ∀ v, A *ᵥ v = 0 ↔ B *ᵥ v = 0) :
    Road A B ∧
    ((∀ v, fromRows A B *ᵥ v = 0 ↔ A *ᵥ v = 0) ∧ (fromRows A B).rank = A.rank ∧
      (fromRows A B).rank = B.rank) ∧
    A.rank = n - Module.finrank K (LinearMap.ker A.mulVecLin) ∧
    rowSpace A = rowSpace B ∧
    (∀ C D : Matrix (Fin m) (Fin n) K, Road C D ↔ rowSpace C = rowSpace D) := by
  have nullity {l : Type} [Fintype l] (M : Matrix l (Fin n) K) :
      M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
    have := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at this
    rw [← Matrix.finrank_range_mulVecLin]
    exact this
  have stack (v : Fin n → K) : fromRows A B *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
    rw [fromRows_mulVec]
    constructor
    · intro e
      funext i
      exact congrFun e (.inl i)
    · intro e
      funext i
      rcases i with i | i
      · exact congrFun e i
      · exact congrFun ((h v).mp e) i
  have kerA : LinearMap.ker (fromRows A B).mulVecLin = LinearMap.ker A.mulVecLin := by
    ext v
    exact stack v
  have kerB : LinearMap.ker (fromRows A B).mulVecLin = LinearMap.ker B.mulVecLin := by
    ext v
    exact (stack v).trans (h v)
  have rA : (fromRows A B).rank = A.rank := by
    have a := nullity (fromRows A B)
    have b := nullity A
    rw [kerA] at a
    omega
  have rB : (fromRows A B).rank = B.rank := by
    have a := nullity (fromRows A B)
    have b := nullity B
    rw [kerB] at a
    omega
  have spanA : Submodule.span K (Set.range A.row) =
      Submodule.span K (Set.range (fromRows A B).row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨.inl i, rfl⟩
    · rw [Matrix.finrank_span_range_row, Matrix.finrank_span_range_row, rA]
  have spanB : Submodule.span K (Set.range B.row) =
      Submodule.span K (Set.range (fromRows A B).row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨.inr i, rfl⟩
    · rw [Matrix.finrank_span_range_row, Matrix.finrank_span_range_row, rB]
  have same : rowSpace A = rowSpace B := by rw [← coe_span, ← coe_span, spanA, spanB]
  exact ⟨road_iff_rowSpace.mpr same, ⟨stack, rA, rB⟩, by have := nullity A; omega, same,
    fun C D => road_iff_rowSpace⟩

/-! ### If one stops early -/

/-- The zero rows come last, and each other row begins further to the right than every row above it.
(It is enough to compare it with the row just above, since "further to the right" is transitive.) -/
def Staircase {K : Type*} [Field K] {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) : Prop :=
  (∀ i k, i < k → B i = 0 → B k = 0) ∧
  (∀ i k j l, i < k → FirstAt (B i) j → FirstAt (B k) l → j < l)

section Staircase

variable {K : Type*} [Field K] {m n : ℕ}

/-- A vector begins at one place only. -/
lemma firstAt_unique {v : Fin n → K} {j l : Fin n} (h : FirstAt v j) (g : FirstAt v l) : j = l :=
  le_antisymm (le_of_not_gt fun lt => g.1 (h.2 l lt)) (le_of_not_gt fun lt => h.1 (g.2 j lt))

/-- A vector begins somewhere exactly when it is not zero. -/
lemma exists_firstAt {v : Fin n → K} : v ≠ 0 ↔ ∃ j, FirstAt v j := by
  classical
  constructor
  · intro h
    have ne : (Finset.univ.filter fun j => v j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      exact ⟨j, by simpa using hj⟩
    refine ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ ne)).2, fun b hb => ?_⟩
    by_contra nz
    exact hb.not_ge (Finset.min'_le _ b (by simpa using nz))
  · rintro ⟨j, hj⟩ rfl
    exact hj.1 rfl

/-- The places where the rows of a staircase begin are the places where nonzero vectors of its row
space begin. -/
lemma Staircase.positions_eq {B : Matrix (Fin m) (Fin n) K} (hB : Staircase B) (j : Fin n) :
    j ∈ positions B ↔ ∃ i, FirstAt (B i) j := by
  constructor
  · rintro ⟨v, ⟨c, sum⟩, hj⟩
    obtain ⟨i, hi, ci, least⟩ := Arche.Lessons.Linear.PivotPositions.least
      (exists_firstAt.mpr ⟨j, hj⟩) sum
    obtain ⟨p, hp⟩ := exists_firstAt.mp hi
    have alone (b : Fin n) (hb : b ≤ p) : v b = c i * B i b := by
      rw [sum]
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun a _ hai => ?_
      by_cases ca : c a = 0
      · rw [ca, zero_mul]
      by_cases ha : B a = 0
      · simp [ha]
      obtain ⟨q, hq⟩ := exists_firstAt.mp ha
      have lt := hB.2 i a p q (lt_of_le_of_ne (least a ha ca) (Ne.symm hai)) hp hq
      rw [hq.2 b (hb.trans_lt lt), mul_zero]
    have first : FirstAt v p := by
      refine ⟨?_, fun b hb => by rw [alone b hb.le, hp.2 b hb, mul_zero]⟩
      rw [alone p le_rfl]
      exact mul_ne_zero ci hp.1
    exact ⟨i, firstAt_unique hj first ▸ hp⟩
  · rintro ⟨i, hi⟩
    exact ⟨B i, ⟨fun a => if a = i then 1 else 0, fun b => by simp [ite_mul]⟩, hi⟩

/-- In two staircases with the same row space each row begins at the same place in both. -/
lemma Staircase.same_starts {B C : Matrix (Fin m) (Fin n) K} (hB : Staircase B) (hC : Staircase C)
    (same : rowSpace B = rowSpace C) (i : Fin m) (j : Fin n) :
    FirstAt (B i) j ↔ FirstAt (C i) j := by
  -- One direction for one row, if all rows above it are known to agree.
  have one {B C : Matrix (Fin m) (Fin n) K} (hB : Staircase B) (hC : Staircase C)
      (same : rowSpace B = rowSpace C) (i : Fin m)
      (above : ∀ k < i, ∀ j, FirstAt (B k) j ↔ FirstAt (C k) j) (j : Fin n)
      (h : FirstAt (B i) j) : FirstAt (C i) j := by
    have pos : positions B = positions C := by unfold positions; rw [same]
    obtain ⟨k, hk⟩ := (hC.positions_eq j).mp (pos ▸ (hB.positions_eq j).mpr ⟨i, h⟩)
    rcases lt_trichotomy k i with lt | rfl | lt
    · exact absurd (hB.2 k i j j lt ((above k lt j).mpr hk) h) (lt_irrefl j)
    · exact hk
    · obtain ⟨p, hp⟩ := exists_firstAt.mp fun z =>
        exists_firstAt.mpr ⟨j, hk⟩ (hC.1 i k lt z)
      have pj := hC.2 i k p j lt hp hk
      obtain ⟨l, hl⟩ := (hB.positions_eq p).mp (pos ▸ (hC.positions_eq p).mpr ⟨i, hp⟩)
      rcases lt_trichotomy l i with l1 | rfl | l1
      · exact absurd (hC.2 l i p p l1 ((above l l1 p).mp hl) hp) (lt_irrefl p)
      · exact absurd (firstAt_unique hl h) pj.ne
      · exact absurd (hB.2 i l j p l1 h hl) pj.asymm
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
    exact ⟨one hB hC same i ih j, one hC hB same.symm i (fun k hk j => (ih k hk j).symm) j⟩

end Staircase

/-- Drill `dev.lin.pivot.unique.same-form/what-a-staircase-fixes`. Row operations turn the matrix `A` into
`B` and into `C`, and in both the zero rows come last and each other row begins further to the right than
the row above it.
Options 0, 1, 3: `B` and `C` have the same number of nonzero rows, each row begins at the same place in
both, and the combinations of the rows are the same. This holds over every field, in particular over the
rational numbers.
Options 2 and 4: from the matrix with the one row `(1, 2)` one can stop at once or multiply it by `3` and
stop at `(3, 6)`; the rows differ, and so do their first nonzero entries `1` and `3`.
The places where the rows begin are the places where nonzero vectors of the row space begin. -/
theorem what_a_staircase_fixes :
    (∀ (K : Type*) [Field K] (m n : ℕ) (A B C : Matrix (Fin m) (Fin n) K),
      Road A B → Road A C → Staircase B → Staircase C →
        Nat.card {i // B i ≠ 0} = Nat.card {i // C i ≠ 0} ∧
        (∀ i j, FirstAt (B i) j ↔ FirstAt (C i) j) ∧
        rowSpace B = rowSpace C) ∧
    (∃ A B C : Matrix (Fin 1) (Fin 2) ℚ, A = !![1, 2] ∧ B = !![1, 2] ∧ C = !![3, 6] ∧
      Road A B ∧ Road A C ∧ Staircase B ∧ Staircase C ∧ B 0 ≠ C 0 ∧
      FirstAt (B 0) 0 ∧ FirstAt (C 0) 0 ∧ B 0 0 ≠ C 0 0) ∧
    (∀ (K : Type*) [Field K] (m n : ℕ) (B : Matrix (Fin m) (Fin n) K), Staircase B →
      ∀ j, (∃ i, FirstAt (B i) j) ↔ ∃ v ∈ rowSpace B, FirstAt v j) := by
  refine ⟨fun K _ m n A B C hB hC sB sC => ?_, ⟨_, _, _, rfl, rfl, rfl, .refl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun K _ m n B hB j => (hB.positions_eq j).symm⟩
  · have same := hB.rowSpace_eq.symm.trans hC.rowSpace_eq
    have starts := sB.same_starts sC same
    refine ⟨Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_), starts, same⟩
    rw [exists_firstAt, exists_firstAt]
    exact exists_congr (starts i)
  · refine .single (.inr (.inl ⟨0, 3, by norm_num, ?_⟩))
    ext i j
    fin_cases i; fin_cases j <;> norm_num
  · exact ⟨fun i k h => absurd h (by omega), fun i k _ _ h => absurd h (by omega)⟩
  · exact ⟨fun i k h => absurd h (by omega), fun i k _ _ h => absurd h (by omega)⟩
  · intro h
    simpa using congrFun h 0
  · exact ⟨by simp, fun b hb => absurd hb (Fin.not_lt_zero b)⟩
  · exact ⟨by simp, fun b hb => absurd hb (Fin.not_lt_zero b)⟩
  · simp

end Arche.Drills.Items.SameForm
