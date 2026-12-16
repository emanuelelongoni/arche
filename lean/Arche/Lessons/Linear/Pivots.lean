import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Roman I chapters 10–12. Indices in the lesson start at one. -/

noncomputable section
namespace Arche.Pivots
open Matrix
variable {K : Type*} [Field K] {m n : ℕ}

section Moves
variable (A : Matrix (Fin n) (Fin n) K) (i j : Fin n)

theorem scale (c : K) :
    (A.updateRow i (c • A i)).det = c * A.det := by
  rw [det_updateRow_smul, updateRow_eq_self]

theorem exchange (h : i ≠ j) :
    ((A.updateRow i (A j)).updateRow j (A i)).det = -A.det := by
  let D (u v : Fin n → K) := ((A.updateRow i u).updateRow j v).det
  have double (u : Fin n → K) : D u u = 0 := by
    exact det_zero_of_row_eq h (by rw [updateRow_self, updateRow_ne h, updateRow_self])
  have split (w : Fin n → K) : D (A i + A j) w = D (A i) w + D (A j) w := by
    unfold D
    simp only [updateRow_comm _ h, det_updateRow_add]
  have expand : 0 = (D (A i) (A i) + D (A j) (A i)) + (D (A i) (A j) + D (A j) (A j)) := by
    rw [← double (A i + A j), ← split, ← split]
    exact det_updateRow_add _ _ _ _
  have unchanged : D (A i) (A j) = A.det := by simp [D]
  rw [double, double, zero_add, add_zero, unchanged] at expand
  exact eq_neg_of_add_eq_zero_left expand.symm

theorem charTwo [CharP K 2] (h : i ≠ j) :
    (-1 : K) = 1 ∧ ((A.updateRow i (A j)).updateRow j (A i)).det = A.det := by
  have sign : (-1 : K) = 1 := CharTwo.neg_one_eq_one
  exact ⟨sign, by rw [exchange A i j h, ← neg_one_mul, sign, one_mul]⟩

theorem adjust (h : i ≠ j) (c : K) :
    (A.updateRow i (A i + c • A j)).det = A.det := by
  rw [det_updateRow_add, det_updateRow_smul, updateRow_eq_self,
    det_updateRow_eq_zero h.symm, mul_zero, add_zero]

theorem rules (h : i ≠ j) (c : K) :
    (A.updateRow i (c • A i)).det = c * A.det ∧
    ((A.updateRow i (A j)).updateRow j (A i)).det = -A.det ∧
    (A.updateRow i (A i + c • A j)).det = A.det :=
  ⟨scale A i c, exchange A i j h, adjust A i j h c⟩
end Moves

abbrev Three := Matrix (Fin 3) (Fin 3) ℚ

def family (t : ℚ) : Three := !![0,2,1; 1,3,2; 2,8,5+t]
def first (t : ℚ) : Three := !![1,3,2; 0,2,1; 2,8,5+t]
def middle (t : ℚ) : Three := !![1,3,2; 0,2,1; 0,2,1+t]
def triangle (t : ℚ) : Three := !![1,3,2; 0,2,1; 0,0,t]

theorem clearDown (t : ℚ) :
    (family t).det = -2 * t ∧ (triangle t).det = 2 * t ∧
    ((family t).updateRow 0 (family t 1)).updateRow 1 (family t 0) = first t ∧
    (first t).updateRow 2 (first t 2 + (-2 : ℚ) • first t 0) = middle t ∧
    (middle t).updateRow 2 (middle t 2 + (-1 : ℚ) • middle t 1) = triangle t := by
  have swap : ((family t).updateRow 0 (family t 1)).updateRow 1 (family t 0) = first t := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have cost := exchange (family t) 0 1 (by decide)
  rw [swap] at cost
  have two : (first t).updateRow 2 (first t 2 + (-2 : ℚ) • first t 0) = middle t := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [first, middle, updateRow_apply]
    ring
  have keep := adjust (first t) 2 0 (by decide) (-2)
  rw [two] at keep
  have one : (middle t).updateRow 2 (middle t 2 + (-1 : ℚ) • middle t 1) = triangle t := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [middle, triangle, updateRow_apply]
  have keep' := adjust (middle t) 2 1 (by decide) (-1)
  rw [one] at keep'
  have upper : (triangle t).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  have diagonal : (triangle t).det = 2 * t := by
    rw [det_of_isUpperTriangular upper, Fin.prod_univ_three]
    simp [triangle]
  refine ⟨?_, diagonal, swap, two, one⟩
  rw [neg_mul, ← diagonal, keep', keep, cost, neg_neg]

theorem lastPivot (t : ℚ) :
    (family t).det = -2 * t ∧ (IsUnit (family t) ↔ t ≠ 0) ∧
    (t ≠ 0 → (1 / t) • (triangle t 2) = ![0, 0, 1]) ∧
    (family 0).det = 0 ∧ ¬ IsUnit (family 0) ∧
    (∀ c : ℚ, c • triangle 0 2 = 0 ∧ (c • triangle 0 2) 2 ≠ 1) := by
  have test (u : ℚ) : IsUnit (family u) ↔ u ≠ 0 := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, (clearDown u).1]
    simp
  refine ⟨(clearDown t).1, test t, ?_, by rw [(clearDown 0).1, mul_zero],
    fun h => (test 0).mp h rfl, ?_⟩
  · intro nonzero
    funext j
    fin_cases j <;> simp [triangle, nonzero]
  · intro c
    have stuck : c • triangle 0 2 = 0 := by
      funext j
      fin_cases j <;> simp [triangle]
    exact ⟨stuck, by rw [stuck]; exact zero_ne_one⟩

theorem opening :
    family 2 = !![0,2,1; 1,3,2; 2,8,7] ∧
    (∀ c : ℚ, family 2 1 0 - c * family 2 0 0 = 1) ∧
    middle 2 2 = ![0,2,3] ∧ triangle 2 2 = ![0,0,2] ∧
    (triangle 2).det = 4 ∧ (family 2).det = -4 := by
  have obstruction (c : ℚ) : family 2 1 0 - c * family 2 0 0 = 1 := by simp [family]
  obtain ⟨sign, diagonal, _⟩ := clearDown 2
  exact ⟨by norm_num [family], obstruction, by norm_num [middle]; rfl, rfl,
    by norm_num [diagonal], by norm_num [sign]⟩

/-- Row i has its leading 1 at j, the pivot is alone in column j,
and every higher row has already started. -/
def Leads (R : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) : Prop :=
  (∀ a, R a j = if a = i then 1 else 0) ∧ (∀ b < j, R i b = 0) ∧
  (∀ a < i, ∃ b < j, R a b ≠ 0)

def Reduced (R : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ i, (∀ j, R i j = 0) ∨ ∃ j, Leads R i j

theorem freeColumn (R S : Matrix (Fin m) (Fin n) K) (hr : Reduced R)
    (toS : ∃ P : Matrix (Fin m) (Fin m) K, P * R = S)
    (j : Fin n) (earlier : ∀ b < j, ∀ i, R i b = S i b)
    (free : ¬ ∃ i, Leads R i j) : ∀ a, R a j = S a j := by
  obtain ⟨P, product⟩ := toS
  have freeze (k : Fin m) (nz : R k j ≠ 0) (a : Fin m) :
      P a k = if a = k then 1 else 0 := by
    obtain zero | ⟨b, lead⟩ := hr k
    · exact (nz (zero j)).elim
    have old : b < j := lt_of_le_of_ne (le_of_not_gt fun h => nz (lead.2.1 j h))
      (fun h => free ⟨k, h ▸ lead⟩)
    calc
      P a k = (P * R) a b := by simp [Matrix.mul_apply, lead.1]
      _ = S a b := by rw [product]
      _ = R a b := (earlier b old a).symm
      _ = _ := lead.1 a
  intro a
  symm
  calc
    S a j = ∑ k, P a k * R k j := by rw [← product, Matrix.mul_apply]
    _ = ∑ k, (if a = k then (1 : K) else 0) * R k j := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : R k j = 0
      · simp [h]
      · rw [freeze k h a]
    _ = R a j := by simp

/-- Both systems of row combinations are explicit, even for rectangular matrices. -/
theorem uniqueForm (R S : Matrix (Fin m) (Fin n) K) (hr : Reduced R) (hs : Reduced S)
    (toS : ∃ P : Matrix (Fin m) (Fin m) K, P * R = S)
    (toR : ∃ Q : Matrix (Fin m) (Fin m) K, Q * S = R) : R = S := by
  classical
  by_contra different
  let bad := Finset.univ.filter fun j => ∃ a, R a j ≠ S a j
  have someBad : bad.Nonempty := by
    by_contra empty
    apply different
    ext a j
    by_contra h
    exact empty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, h⟩⟩
  let j := bad.min' someBad
  obtain ⟨_, a, differs⟩ := Finset.mem_filter.mp (bad.min'_mem someBad)
  have earlier (b) (h : b < j) (i) : R i b = S i b := by
    by_contra ne
    exact h.not_ge (bad.min'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ne⟩))
  apply differs
  change R a j = S a j
  by_cases r : ∃ i, Leads R i j
  · by_cases s : ∃ i, Leads S i j
    · obtain ⟨i, ri⟩ := r
      obtain ⟨k, sk⟩ := s
      have same : i = k := by
        rcases lt_trichotomy i k with h | h | h
        · obtain ⟨b, old, nz⟩ := sk.2.2 i h
          exact (nz ((earlier b old i).symm.trans (ri.2.1 b old))).elim
        · exact h
        · obtain ⟨b, old, nz⟩ := ri.2.2 k h
          exact (nz ((earlier b old k).trans (sk.2.1 b old))).elim
      rw [ri.1, sk.1, same]
    · exact (freeColumn S R hs toR j (fun b h i => (earlier b h i).symm) s a).symm
  · exact freeColumn R S hr toS j earlier r a

def LU (A L U : Matrix (Fin n) (Fin n) K) : Prop :=
  L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧ L * U = A

section Swap
variable (K : Type*) [Field K]
abbrev Two := Matrix (Fin 2) (Fin 2) K

def cross : Two K := !![0,1; 1,0]
def lifted : Two K := !![1,1; 1,0]
def top : Two K := !![1,1; 0,-1]
def undo : Two K := !![1,0; 1,1]
def leftFactor : Two K := !![0,-1; 1,1]

theorem noLU : ¬ ∃ L U, LU (cross K) L U := by
  rintro ⟨L, U, _, ones, upper, product⟩
  have zero : U 1 0 = 0 := upper (by decide)
  have a : U 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, ones, zero, cross] using
      congrArg (fun M => M 0 0) product
  have xa : L 1 0 * U 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, zero, cross] using
      congrArg (fun M => M 1 0) product
  rw [a, mul_zero] at xa
  exact zero_ne_one xa

theorem upwards :
    (¬ ∃ L U, LU (cross K) L U) ∧
    (cross K).updateRow 0 (cross K 0 + cross K 1) = lifted K ∧
    (lifted K).updateRow 1 (lifted K 1 - lifted K 0) = top K ∧
    LU (lifted K) (undo K) (top K) ∧
    (undo K).updateRow 0 (undo K 0 - undo K 1) = leftFactor K ∧
    leftFactor K * top K = cross K ∧ ¬ (leftFactor K).IsLowerTriangular := by
  refine ⟨noLU K, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cross, lifted, updateRow_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lifted, top, updateRow_apply]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, undo, top, lifted]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [undo, leftFactor, updateRow_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, leftFactor, top, cross]
  · intro h
    have wrong : leftFactor K 0 1 = 0 := h (by decide)
    simp [leftFactor] at wrong

end Swap

def sparse (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  !![1,0,0; 0,0,0; 0,0,0]

def lower (x : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1,0,0; 0,1,0; 0,x,1]

theorem invisible (x : K) : LU (sparse K) (lower x) (sparse K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, lower, sparse]

theorem twoPairs (K : Type*) [Field K] :
    LU (sparse K) (lower (0 : K)) (sparse K) ∧ LU (sparse K) (lower (1 : K)) (sparse K) ∧
    lower (0 : K) ≠ lower (1 : K) := by
  refine ⟨invisible 0, invisible 1, fun eq => ?_⟩
  exact zero_ne_one (α := K) (congrArg (fun M => M 2 1) eq)

theorem contrast (K : Type*) [Field K] :
    LU (sparse K) (lower (0 : K)) (sparse K) ∧ LU (sparse K) (lower (1 : K)) (sparse K) ∧
    lower (0 : K) ≠ lower (1 : K) ∧ Reduced (sparse K) ∧
    (∀ S : Matrix (Fin 3) (Fin 3) K, Reduced S →
      (∃ P : Matrix (Fin 3) (Fin 3) K, P * sparse K = S) →
      (∃ Q : Matrix (Fin 3) (Fin 3) K, Q * S = sparse K) → sparse K = S) := by
  obtain ⟨firstPair, secondPair, different⟩ := twoPairs K
  have shape : Reduced (sparse K) := by
    intro i
    fin_cases i
    · right
      refine ⟨0, ?_, ?_, ?_⟩
      · intro a
        fin_cases a <;> rfl
      · exact fun b h => absurd h (Fin.not_lt_zero b)
      · exact fun a h => absurd h (Fin.not_lt_zero a)
    · left
      intro j
      fin_cases j <;> rfl
    · left
      intro j
      fin_cases j <;> rfl
  exact ⟨firstPair, secondPair, different, shape, fun S => uniqueForm _ S shape⟩

end Arche.Pivots
