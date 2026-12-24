import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Definitions for the family `ana.sparse`: sparse vectors, recovery, coherence. -/

namespace Arche.Lessons.Sparse.Shared

open Finset Matrix

noncomputable section

variable {m n : ℕ}

/-- The support of a vector: the places of the entries that are not zero. -/
def supp (x : Fin n → ℝ) : Finset (Fin n) := univ.filter fun i => x i ≠ 0

/-- At most `s` entries are not zero. -/
def IsSparse (s : ℕ) (x : Fin n → ℝ) : Prop := (supp x).card ≤ s

/-- The sum of the absolute values. -/
def l1 (x : Fin n → ℝ) : ℝ := ∑ i, |x i|

/-- The square of the Euclidean length. -/
def sq (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The vector that agrees with `x` on `S` and is zero elsewhere. -/
def part (S : Finset (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ := fun i => if i ∈ S then x i else 0

/-- `x` is recovered by the smallest sum of absolute values. -/
def Recovered (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ z, z ≠ x → A *ᵥ z = A *ᵥ x → l1 x < l1 z

/-- The columns have length one. -/
def UnitColumns (A : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ j, ∑ i, A i j ^ 2 = 1

/-- The inner product of two columns. -/
def col (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : ℝ := ∑ k, A k i * A k j

/-- The number `μ` is the coherence: the largest `|⟨a_i, a_j⟩|` with `i ≠ j`. -/
def IsCoherence (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) : Prop :=
  IsGreatest {t | ∃ i j, i ≠ j ∧ t = |col A i j|} μ

/-- `A` changes the squares of the lengths of `k`-sparse vectors at most by the factor `1 ± δ`. -/
def KeepsLength (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x, IsSparse k x → (1 - δ) * sq x ≤ sq (A *ᵥ x) ∧ sq (A *ᵥ x) ≤ (1 + δ) * sq x

/-- The number `δ` is the restricted isometry constant of order `k`: the least such number. -/
def IsIsometryConstant (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  IsLeast {δ | KeepsLength A k δ} δ

lemma mem_supp {x : Fin n → ℝ} {i : Fin n} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

lemma col_comm (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) : col A i j = col A j i := by
  simp only [col, mul_comm]

lemma l1_split (S : Finset (Fin n)) (x : Fin n → ℝ) :
    l1 x = l1 (part S x) + l1 (part Sᶜ x) := by
  unfold l1 part
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h]

/-- A vector whose support lies in two disjoint sets is the sum of its two parts. -/
lemma part_add_part {S T : Finset (Fin n)} (h : Disjoint S T) {x : Fin n → ℝ}
    (hx : supp x ⊆ S ∪ T) : part S x + part T x = x := by
  funext i
  simp only [part, Pi.add_apply]
  by_cases hS : i ∈ S
  · simp [hS, Finset.disjoint_left.mp h hS]
  · by_cases hT : i ∈ T
    · simp [hS, hT]
    · have : x i = 0 := by
        by_contra h0
        exact (mem_union.mp (hx (mem_supp.mpr h0))).elim hS hT
      simp [hS, hT, this]

/-- If two parts with disjoint supports are opposite, the first one is zero. -/
lemma part_eq_zero {S T : Finset (Fin n)} (h : Disjoint S T) {x : Fin n → ℝ}
    (hx : part S x = -part T x) : part S x = 0 := by
  funext i
  by_cases hS : i ∈ S
  · rw [hx]
    simp [part, Finset.disjoint_left.mp h hS]
  · simp [part, hS]

/-- The part on a set of at most `s` places is `s`-sparse. -/
lemma isSparse_part {S : Finset (Fin n)} {s : ℕ} (h : S.card ≤ s) (x : Fin n → ℝ) :
    IsSparse s (part S x) := by
  refine (card_le_card fun i hi => ?_).trans h
  by_contra hS
  exact mem_supp.mp hi (by simp [part, hS])

lemma l1_neg (x : Fin n → ℝ) : l1 (-x) = l1 x := by simp [l1]

lemma l1_add_le (x y : Fin n → ℝ) : l1 (x + y) ≤ l1 x + l1 y := by
  unfold l1
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le _ _

end

end Arche.Lessons.Sparse.Shared
