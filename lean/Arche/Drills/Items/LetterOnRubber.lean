import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace Arche.Drills.Items.LetterOnRubber

/-!
Certificates for two drills of `library/drills/dev.lin.plane.tables.letter-on-rubber.yaml`.

An even pull is a linear map of the real plane. A table carries the point `x` to `M *ᵥ x`.
-/

open Matrix

/-- `image-of-a-point`: every linear map of the plane that carries `(1, 0)` to `(3, 1)` and `(0, 1)`
to `(-2, 2)` carries `(2, -1)` to `(8, 0)`, by the calculation of the explanation. Such a map
exists. -/
theorem image_of_a_point :
    (∀ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (3, 1) → T (0, 1) = (-2, 2) →
      T (2, -1) = (2 : ℝ) • ((3, 1) : ℝ × ℝ) - (1 : ℝ) • ((-2, 2) : ℝ × ℝ) ∧ T (2, -1) = (8, 0)) ∧
    ((2 : ℝ) • ((3, 1) : ℝ × ℝ) - (1 : ℝ) • ((-2, 2) : ℝ × ℝ) = (6 + 2, 2 - 2) ∧
      ((6 + 2, 2 - 2) : ℝ × ℝ) = (8, 0)) ∧
    ∃ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, T (1, 0) = (3, 1) ∧ T (0, 1) = (-2, 2) := by
  have c1 : (2 : ℝ) • ((3, 1) : ℝ × ℝ) - (1 : ℝ) • ((-2, 2) : ℝ × ℝ) = (6 + 2, 2 - 2) := by
    ext <;> norm_num
  have c2 : ((6 + 2, 2 - 2) : ℝ × ℝ) = (8, 0) := by ext <;> norm_num
  refine ⟨fun T h1 h2 => ?_, ⟨c1, c2⟩,
    (LinearMap.toSpanSingleton ℝ (ℝ × ℝ) (3, 1)).coprod
      (LinearMap.toSpanSingleton ℝ (ℝ × ℝ) (-2, 2)), by simp, by simp⟩
  have h : T (2, -1) = (2 : ℝ) • ((3, 1) : ℝ × ℝ) - (1 : ℝ) • ((-2, 2) : ℝ × ℝ) := by
    rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_sub]
    congr 1
    ext <;> norm_num
  exact ⟨h, h.trans (c1.trans c2)⟩

/-- A table can be undone: some table gives back every point, whichever of the two comes first. -/
def CanBeUndone (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ N : Matrix (Fin 2) (Fin 2) ℝ, ∀ x, N *ᵥ (M *ᵥ x) = x ∧ M *ᵥ (N *ᵥ x) = x

/-- A table can be undone exactly if `ad - bc` is not `0`, and exactly if its map of the plane is
bijective. -/
theorem undone_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (CanBeUndone M ↔ M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) ∧
    (CanBeUndone M ↔ Function.Bijective (fun x => M *ᵥ x)) := by
  have a : CanBeUndone M → Function.Bijective (fun x => M *ᵥ x) := fun ⟨N, h⟩ =>
    Function.bijective_iff_has_inverse.2 ⟨fun x => N *ᵥ x, fun x => (h x).1, fun x => (h x).2⟩
  have b : Function.Bijective (fun x => M *ᵥ x) → M.det ≠ 0 := fun h h0 => by
    obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact hv (h.1 (h1.trans (mulVec_zero M).symm))
  have c : M.det ≠ 0 → CanBeUndone M := fun h =>
    ⟨M⁻¹, fun x => by
      rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit,
        one_mulVec]
      exact ⟨rfl, rfl⟩⟩
  rw [← det_fin_two]
  exact ⟨⟨b ∘ a, c⟩, ⟨a, c ∘ b⟩⟩

/-- `pressed-flat`: the first and the third table cannot be undone, the second and the fourth can.
For every table this is decided by `ad - bc`, which is `0`, `1`, `0` and `-18` here, and it says the
same as that the map of the plane is not bijective. In the first table the second column is twice
the first. The second carries `(x, y)` to `(y, -x)`, and the turn to the left, `(x, y)` to `(-y,
x)`, undoes it. The third carries `(x, y)` to `(x, 0)`. In the fourth the columns `(3, 3)` and `(3,
-3)` do not lie on one line through the origin. -/
theorem pressed_flat (A B C D : Matrix (Fin 2) (Fin 2) ℝ) (hA : A = !![2, 4; 1, 2])
    (hB : B = !![0, 1; -1, 0]) (hC : C = !![1, 0; 0, 0]) (hD : D = !![3, 3; 3, -3]) :
    (¬ CanBeUndone A ∧ CanBeUndone B ∧ ¬ CanBeUndone C ∧ CanBeUndone D) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      (CanBeUndone M ↔ M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) ∧
      (CanBeUndone M ↔ Function.Bijective (fun x => M *ᵥ x))) ∧
    (A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 ∧ B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 ∧
      C 0 0 * C 1 1 - C 0 1 * C 1 0 = 0 ∧ D 0 0 * D 1 1 - D 0 1 * D 1 0 = -18) ∧
    (∀ i, A i 1 = 2 * A i 0) ∧
    (∀ x y : ℝ, B *ᵥ ![x, y] = ![y, -x] ∧ !![0, -1; 1, 0] *ᵥ ![x, y] = ![-y, x] ∧
      !![0, -1; 1, 0] *ᵥ (B *ᵥ ![x, y]) = ![x, y]) ∧
    (∀ x y : ℝ, C *ᵥ ![x, y] = ![x, 0]) ∧
    ¬ ∃ v : Fin 2 → ℝ, ∃ s t : ℝ, ![3, 3] = s • v ∧ ![3, -3] = t • v := by
  subst hA hB hC hD
  refine ⟨⟨?_, ?_, ?_, ?_⟩, undone_iff, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_, fun x y => ⟨?_, ?_, ?_⟩,
    fun x y => ?_, ?_⟩
  · rw [(undone_iff _).1]; norm_num
  · rw [(undone_iff _).1]; norm_num
  · rw [(undone_iff _).1]; norm_num
  · rw [(undone_iff _).1]; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · fin_cases i <;> norm_num
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · rintro ⟨v, s, t, h1, h2⟩
    have a0 : 3 = s * v 0 := by simpa using congrFun h1 0
    have a1 : 3 = s * v 1 := by simpa using congrFun h1 1
    have b0 : 3 = t * v 0 := by simpa using congrFun h2 0
    have b1 : -3 = t * v 1 := by simpa using congrFun h2 1
    have : (3 : ℝ) * (-3) = 3 * 3 := by
      calc (3 : ℝ) * (-3) = (s * v 0) * (t * v 1) := by rw [← a0, ← b1]
        _ = (t * v 0) * (s * v 1) := by ring
        _ = 3 * 3 := by rw [← b0, ← a1]
    norm_num at this

end Arche.Drills.Items.LetterOnRubber
