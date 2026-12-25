import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.FourZeros.Claim5

open Polynomial Finset

/-!
Certificate for the claim `m5` of `dev.lin.annihilate.own.four-zeros`, stated in the problem
"Counting walks". A graph is a `SimpleGraph`: two different points are joined by one line or by
none, and no point is joined to itself. `G.adjMatrix ℤ` has the entry `1` at `(x, y)` if `x` and `y`
are joined, and `0` otherwise.
-/

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of walks of length `m` from `x` to `y`. -/
def walks (m : ℕ) (x y : V) : ℕ := Fintype.card {p : G.Walk x y | p.length = m}

/-- If every two different points are joined, then `A² = (n - 2) A + (n - 1) I`. -/
theorem sq_eq (hG : ∀ x y, x ≠ y → G.Adj x y) :
    G.adjMatrix ℤ ^ 2 = ((Fintype.card V : ℤ) - 2) • G.adjMatrix ℤ +
      ((Fintype.card V : ℤ) - 1) • (1 : Matrix V V ℤ) := by
  have hA : G.adjMatrix ℤ = Matrix.of (fun _ _ => 1) - 1 := by
    ext x y
    by_cases h : x = y
    · subst h
      simp
    · simp [h, hG x y h]
  have hJ : (Matrix.of (fun _ _ => 1) : Matrix V V ℤ) * Matrix.of (fun _ _ => 1) =
      (Fintype.card V : ℤ) • Matrix.of (fun _ _ => 1) := by
    ext x y
    simp [Matrix.mul_apply]
  rw [hA, pow_two, sub_mul, mul_sub, hJ, mul_one, one_mul]
  module

/-- Let `A` be the matrix of a finite graph with `n` points. The entry `(x, y)` of `A^m` is the
number of walks of length `m` from `x` to `y`. There are integers `c_0, ..., c_(n-1)`, the same for
all `x` and `y`, with `w_(m+n) = -(c_(n-1) w_(m+n-1) + ... + c_0 w_m)`. If `n ≥ 2` and every two
different points are joined, then `A² = (n - 2) A + (n - 1) I`, and the number of walks of length
`m` from a point to itself is `((n - 1)^m + (n - 1)(-1)^m) / n`. -/
theorem certificate :
    (∀ (m : ℕ) (x y : V), (G.adjMatrix ℤ ^ m) x y = walks G m x y) ∧
    (∃ c : ℕ → ℤ, ∀ (x y : V) (m : ℕ),
      (walks G (m + Fintype.card V) x y : ℤ) =
        -∑ i ∈ range (Fintype.card V), c i * walks G (m + i) x y) ∧
    (2 ≤ Fintype.card V → (∀ x y, x ≠ y → G.Adj x y) →
      G.adjMatrix ℤ ^ 2 = ((Fintype.card V : ℤ) - 2) • G.adjMatrix ℤ +
        ((Fintype.card V : ℤ) - 1) • (1 : Matrix V V ℤ) ∧
      ∀ (m : ℕ) (x : V), (walks G m x x : ℚ) =
        (((Fintype.card V : ℚ) - 1) ^ m + ((Fintype.card V : ℚ) - 1) * (-1) ^ m) /
          Fintype.card V) := by
  have hw : ∀ (m : ℕ) (x y : V), (G.adjMatrix ℤ ^ m) x y = walks G m x y :=
    fun m x y => G.adjMatrix_pow_apply_eq_card_walk m x y
  refine ⟨hw, ⟨(G.adjMatrix ℤ).charpoly.coeff, fun x y m => ?_⟩, fun hn hG => ⟨sq_eq G hG, ?_⟩⟩
  · have h := Matrix.aeval_self_charpoly (G.adjMatrix ℤ)
    rw [aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, sum_range_succ,
      ← Matrix.charpoly_natDegree_eq_dim (G.adjMatrix ℤ),
      (G.adjMatrix ℤ).charpoly_monic.coeff_natDegree, one_smul,
      Matrix.charpoly_natDegree_eq_dim] at h
    have h' := congrArg (fun M : Matrix V V ℤ => (G.adjMatrix ℤ ^ m * M) x y) h
    simp only [mul_add, mul_sum, mul_smul_comm, ← pow_add, mul_zero, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, hw, smul_eq_mul, Matrix.zero_apply] at h'
    linarith
  · have hn0 : (Fintype.card V : ℚ) ≠ 0 := by
      have : Fintype.card V ≠ 0 := by omega
      exact_mod_cast this
    have hrec : ∀ (m : ℕ) (x : V), (walks G (m + 2) x x : ℚ) =
        ((Fintype.card V : ℚ) - 2) * walks G (m + 1) x x +
          ((Fintype.card V : ℚ) - 1) * walks G m x x := by
      intro m x
      have h := congrArg (fun M : Matrix V V ℤ => (G.adjMatrix ℤ ^ m * M) x x) (sq_eq G hG)
      simp only [mul_add, mul_smul_comm, ← pow_add, ← pow_succ, mul_one, Matrix.add_apply,
        Matrix.smul_apply, hw, smul_eq_mul] at h
      exact_mod_cast h
    have h0 : ∀ x : V, (walks G 0 x x : ℚ) = 1 := by
      intro x
      have h := hw 0 x x
      rw [pow_zero, Matrix.one_apply_eq] at h
      exact_mod_cast h.symm
    have h1 : ∀ x : V, (walks G 1 x x : ℚ) = 0 := by
      intro x
      have h := hw 1 x x
      rw [pow_one, SimpleGraph.adjMatrix_apply, ite_eq_right (G.loopless.irrefl x)] at h
      exact_mod_cast h.symm
    intro m x
    induction m using Nat.twoStepInduction with
    | zero => rw [h0]; field_simp; ring
    | one => rw [h1]; field_simp; ring
    | more m ih0 ih1 => rw [hrec, ih0, ih1]; field_simp; ring

end Arche.Developments.FourZeros.Claim5
