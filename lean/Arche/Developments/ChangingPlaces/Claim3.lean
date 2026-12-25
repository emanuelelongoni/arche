import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ChangingPlaces.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.dimension.size.changing-places`, stated in the section
"The same with equations".

A homogeneous system has the numbers `A i j`, where `i` runs through the equations and `j` through
the unknowns.
-/

variable {K E U : Type*} [Field K] [Fintype U]

/-- The solutions of the system: `∑ j, A i j * x j = 0` for every equation `i`. -/
def Solutions (A : E → U → K) : Set (U → K) :=
  {x | ∀ i, ∑ j, A i j * x j = 0}

/-- The system without the equation `r` and without the unknown `s`. Equation `r`, solved for the
unknown `s`, gives `x s = -(∑ j ≠ s, A r j * x j) / A r s`; this is put into the other equations. So
the number at `x j` in equation `i` becomes `A i j - A i s * A r j / A r s`. -/
def replaced (A : E → U → K) (r : E) (s : U) : {i // i ≠ r} → {j // j ≠ s} → K :=
  fun i j => A i j - A i s * A r j / A r s

/-- Leaving out the unknown `s`. -/
def leaveOut (s : U) (x : U → K) : {j // j ≠ s} → K := fun j => x j

theorem sum_split [DecidableEq U] (s : U) (f : U → K) :
    ∑ j, f j = f s + ∑ j : {j // j ≠ s}, f j := by
  rw [Fintype.sum_eq_add_sum_compl s, Finset.sum_subtype _ (p := (· ≠ s)) (by simp)]

/-- The number that equation `r` gives for the unknown `s`. -/
theorem solve [DecidableEq U] {A : E → U → K} {r : E} {s : U} (h : A r s ≠ 0) (x : U → K) :
    ∑ j, A r j * x j = 0 ↔ x s = -(∑ j : {j // j ≠ s}, A r j * x j) / A r s := by
  rw [sum_split s, eq_div_iff h]
  constructor <;> intro h' <;> linear_combination h'

theorem sum_replaced [DecidableEq U] (A : E → U → K) (r : E) (s : U) (i : {i // i ≠ r})
    (y : {j // j ≠ s} → K) :
    ∑ j, replaced A r s i j * y j =
      ∑ j : {j // j ≠ s}, A i j * y j + A i s * (-(∑ j : {j // j ≠ s}, A r j * y j) / A r s) := by
  simp only [replaced, sub_mul, Finset.sum_sub_distrib]
  rw [neg_div, mul_neg, ← sub_eq_add_neg, Finset.sum_div, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- One step: leaving out the unknown `s` matches the solutions of the two systems. -/
theorem step [DecidableEq U] (A : E → U → K) {r : E} {s : U} (h : A r s ≠ 0) :
    Set.BijOn (leaveOut s) (Solutions A) (Solutions (replaced A r s)) := by
  refine ⟨fun x hx i => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · have hs := (solve h x).1 (hx r)
    have hi := hx i
    rw [sum_split s, hs] at hi
    rw [sum_replaced]
    simp only [leaveOut]
    linear_combination hi
  · have hj : ∀ j : {j // j ≠ s}, x j = y j := fun j => congrFun hxy j
    funext j
    by_cases hjs : j = s
    · rw [hjs, (solve h x).1 (hx r), (solve h y).1 (hy r)]
      simp only [hj]
    · exact hj ⟨j, hjs⟩
  · let x : U → K := fun j =>
      if hj : j = s then -(∑ j : {j // j ≠ s}, A r j * y j) / A r s else y ⟨j, hj⟩
    have hxs : x s = -(∑ j : {j // j ≠ s}, A r j * y j) / A r s := by simp [x]
    have hxj : ∀ j : {j // j ≠ s}, x j = y j := fun j => by simp [x, j.2]
    refine ⟨x, fun i => ?_, funext hxj⟩
    by_cases hi : i = r
    · rw [hi, solve h, hxs]
      simp only [hxj]
    · have := hy ⟨i, hi⟩
      rw [sum_replaced] at this
      rw [sum_split s, hxs]
      simp only [hxj]
      linear_combination this

/-- The claim `m3`, over any field. -/
theorem certificate (K : Type*) [Field K] :
    -- `n` equations and `m > n` unknowns: there is a solution that is not zero
    (∀ (n m : ℕ) (A : Fin n → Fin m → K), n < m → ∃ x ∈ Solutions A, x ≠ 0) ∧
    -- one step, for `n` equations and `m` unknowns of any numbers: if the number of the equation
    -- `r` at the unknown `s` is not 0, then leaving out this unknown matches the solutions one to
    -- one with those of the system of the other equations in which it has been replaced;
    -- a solution is zero exactly if its partner is
    (∀ (n m : ℕ) (A : Fin n → Fin m → K) (r : Fin n) (s : Fin m), A r s ≠ 0 →
      Set.BijOn (leaveOut s) (Solutions A) (Solutions (replaced A r s)) ∧
      ∀ x ∈ Solutions A, leaveOut s x = 0 ↔ x = 0) := by
  refine ⟨fun n m A hnm => ?_, fun n m A r s h => ⟨step A h, fun x hx => ⟨fun h0 => ?_, ?_⟩⟩⟩
  · have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of A)) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hnm)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    exact ⟨x, fun i => congrFun (LinearMap.mem_ker.1 hx) i, hx0⟩
  · exact (step A h).injOn hx (fun i => by simp) (h0.trans rfl)
  · rintro rfl
    rfl

end Arche.Developments.ChangingPlaces.Claim3
