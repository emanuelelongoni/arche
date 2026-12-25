import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# The square roots of one

In a domain only `1` and `-1` have the square one. Where two is invertible, `x ↦ ½(1 + x)` turns
the square roots of one into the idempotents.
-/

namespace Arche.Lessons.Next.N1Cancel.SquareRoots

/-- Step 1, the factorisation, in every ring. -/
theorem factor {R : Type*} [Ring R] (x : R) : (x - 1) * (x + 1) = x ^ 2 - 1 := by
  have h : (x - 1) * (x + 1) = x * x + x - x - 1 := by
    rw [sub_mul, mul_add, mul_one, one_mul, sub_add_eq_sub_sub]
  rw [h, pow_two]
  abel

/-- Step 1: in a domain there are only two square roots of one. -/
theorem domain_iff {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have h0 : (x - 1) * (x + 1) = 0 := by rw [factor, h, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  · rintro (rfl | rfl)
    · exact one_pow 2
    · rw [pow_two, neg_mul_neg, one_mul]

section Half

variable {R : Type*} [Ring R] {h : R}

/-- Two commutes with every element, and so does its inverse. -/
theorem half_comm (hl : h * 2 = 1) (hr : 2 * h = 1) (x : R) : h * x = x * h := by
  have h2 : (2 : R) * x = x * 2 := by rw [two_mul, mul_two]
  calc h * x = h * (x * 2) * h := by rw [mul_assoc, mul_assoc, hr, mul_one]
    _ = h * (2 * x) * h := by rw [h2]
    _ = x * h := by rw [← mul_assoc, hl, one_mul]

/-- Step 2: `e² - e = ¼(x² - 1)` for `e = ½(1 + x)`. -/
theorem half_sum (hl : h * 2 = 1) (hr : 2 * h = 1) (x : R) :
    (h * (1 + x)) ^ 2 - h * (1 + x) = h * h * (x ^ 2 - 1) := by
  have hsq : (h * (1 + x)) ^ 2 = h * h * (1 + 2 * x + x ^ 2) := by
    calc (h * (1 + x)) ^ 2 = h * ((1 + x) * h) * (1 + x) := by simp only [pow_two, mul_assoc]
      _ = h * h * ((1 + x) * (1 + x)) := by rw [← half_comm hl hr]; simp only [mul_assoc]
      _ = h * h * (1 + 2 * x + x ^ 2) := by congr 1; noncomm_ring
  have he : h * (1 + x) = h * h * (2 + 2 * x) := by
    rw [mul_assoc, show (2 : R) + 2 * x = 2 * (1 + x) by rw [mul_add, mul_one],
      ← mul_assoc h 2, hl, one_mul]
  rw [hsq, he, ← mul_sub]
  congr 1
  rw [← one_add_one_eq_two]
  abel

theorem idempotent_iff (hl : h * 2 = 1) (hr : 2 * h = 1) (x : R) :
    (h * (1 + x)) ^ 2 = h * (1 + x) ↔ x ^ 2 = 1 := by
  rw [← sub_eq_zero, half_sum hl hr, ← sub_eq_zero (a := x ^ 2)]
  constructor
  · intro h0
    calc x ^ 2 - 1 = 2 * (2 * h) * h * (x ^ 2 - 1) := by rw [hr, mul_one, hr, one_mul]
      _ = 2 * 2 * (h * h * (x ^ 2 - 1)) := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]
  · intro h0
    rw [h0, mul_zero]

/-- Step 3: on all of `R` one map undoes the other. -/
theorem undo_left (hr : 2 * h = 1) (x : R) : 2 * (h * (1 + x)) - 1 = x := by
  rw [← mul_assoc, hr, one_mul, add_sub_cancel_left]

theorem undo_right (hl : h * 2 = 1) (e : R) : h * (1 + (2 * e - 1)) = e := by
  rw [add_sub_cancel, ← mul_assoc, hl, one_mul]

end Half

/-- `ring.cancel.square-roots.proof`. (a) In an integral domain `x² = 1` exactly for `x = 1` and
`x = -1`. (b) In any ring in which `2` has the two-sided inverse `h`, the map `x ↦ h(1 + x)` is a
bijection from the solutions of `x² = 1` to the idempotents, with the inverse map `e ↦ 2e - 1`. -/
theorem squareRoots :
    (∀ (R : Type*) [CommRing R] [IsDomain R] (x : R), x ^ 2 = 1 ↔ x = 1 ∨ x = -1) ∧
    (∀ (R : Type*) [Ring R] (h : R), h * 2 = 1 → 2 * h = 1 →
      Set.BijOn (fun x : R => h * (1 + x)) {x | x ^ 2 = 1} {e | e ^ 2 = e} ∧
      Set.InvOn (fun e : R => 2 * e - 1) (fun x : R => h * (1 + x))
        {x | x ^ 2 = 1} {e | e ^ 2 = e}) := by
  refine ⟨fun R _ _ x => domain_iff x, fun R _ h hl hr => ?_⟩
  have hinv : Set.InvOn (fun e : R => 2 * e - 1) (fun x : R => h * (1 + x))
      {x | x ^ 2 = 1} {e | e ^ 2 = e} :=
    ⟨fun x _ => undo_left hr x, fun e _ => undo_right hl e⟩
  refine ⟨hinv.bijOn (fun x hx => (idempotent_iff hl hr x).mpr hx) (fun e he => ?_), hinv⟩
  refine (idempotent_iff hl hr (2 * e - 1)).mp ?_
  rw [undo_right hl]
  exact he

/-! ## Four rings -/

open Matrix in
/-- The matrix of the example squares to one. -/
theorem matrix_sq (t : ℝ) : !![t, 1 - t ^ 2; 1, -t] ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pow_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A real function has the square one exactly if its values are `1` and `-1`. -/
theorem function_sq {X : Type*} (f : X → ℝ) : f ^ 2 = 1 ↔ ∀ x, f x = 1 ∨ f x = -1 := by
  rw [funext_iff]
  exact forall_congr' fun x => domain_iff (f x)

/-- `ring.cancel.eg-square-roots`. Modulo fifteen: the four square roots of one, the inverse `8` of
`2`, the images under `x ↦ 8(1 + x)`, which are all the idempotents. Modulo eight: four square roots,
two idempotents, and `2` has no inverse. Real matrices: a square root of one for each `t`, and
infinitely many in all. Real functions on a set `X`: `f² = 1` exactly if all values are `1` or `-1`;
`f ↦ {x | f x = 1}` is a bijection onto the subsets of `X`; and `½(1 + f)` is `1` on this set and `0`
elsewhere. -/
theorem fourRings :
    ((∀ x : ZMod 15, x ^ 2 = 1 ↔ x = 1 ∨ x = 4 ∨ x = 11 ∨ x = 14) ∧ (2 * 8 : ZMod 15) = 1 ∧
      ((8 * (1 + 1) : ZMod 15) = 1 ∧ (8 * (1 + 4) : ZMod 15) = 10 ∧
        (8 * (1 + 11) : ZMod 15) = 6 ∧ (8 * (1 + 14) : ZMod 15) = 0) ∧
      (∀ e : ZMod 15, e ^ 2 = e ↔ e = 1 ∨ e = 10 ∨ e = 6 ∨ e = 0)) ∧
    ((∀ x : ZMod 8, x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧
      (∀ e : ZMod 8, e ^ 2 = e ↔ e = 0 ∨ e = 1) ∧ ¬ ∃ h : ZMod 8, 2 * h = 1) ∧
    ((∀ t : ℝ, !![t, 1 - t ^ 2; 1, -t] ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      {A : Matrix (Fin 2) (Fin 2) ℝ | A ^ 2 = 1}.Infinite) ∧
    (∀ X : Type*, (∀ f : X → ℝ, f ^ 2 = 1 ↔ ∀ x, f x = 1 ∨ f x = -1) ∧
      Set.BijOn (fun f : X → ℝ => {x | f x = 1}) {f | f ^ 2 = 1} Set.univ ∧
      ∀ f : X → ℝ, f ^ 2 = 1 → ∀ x, (f x = 1 → 1 / 2 * (1 + f x) = 1) ∧
        (f x ≠ 1 → 1 / 2 * (1 + f x) = 0)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨matrix_sq, ?_⟩, fun X => ⟨function_sq, ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, ?_⟩⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℝ => !![t, 1 - t ^ 2; 1, -t]) (fun s t hst => ?_) matrix_sq
    simpa using congrFun (congrFun hst 0) 0
  · intro f hf g hg hfg
    funext x
    have hx : f x = 1 ↔ g x = 1 := Set.ext_iff.mp hfg x
    rcases (function_sq f).mp hf x with h | h
    · rw [h, hx.mp h]
    · rcases (function_sq g).mp hg x with h' | h'
      · rw [h', hx.mpr h']
      · rw [h, h']
  · intro U _
    classical
    refine ⟨fun x => if x ∈ U then 1 else -1, (function_sq _).mpr fun x => ?_, ?_⟩
    · by_cases hx : x ∈ U <;> simp [hx]
    · ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp only [Set.mem_ofPred_eq, hx, ite_false, iff_false]
        norm_num
  · intro f hf x
    refine ⟨fun h => by rw [h]; norm_num, fun h => ?_⟩
    rw [((function_sq f).mp hf x).resolve_left h]
    norm_num

end Arche.Lessons.Next.N1Cancel.SquareRoots
