import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TenTimes.Claim5

open Filter Topology Module.End

/-!
Certificate for the claim `m5` of `dev.lin.invariant.lines.ten-times`, stated in the problem "Two
tanks". A state `![x, y]` says that there are `x` litres in the first tank and `y` in the second.
-/

/-- The change in one hour: `(x, y)` becomes `(4x/5 + 2y/5, x/5 + 3y/5)`. -/
noncomputable def hour : Module.End ℝ (Fin 2 → ℝ) where
  toFun v := ![4 / 5 * v 0 + 2 / 5 * v 1, 1 / 5 * v 0 + 3 / 5 * v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The formula for `hour`. -/
theorem hour_apply (v : Fin 2 → ℝ) :
    hour v = ![4 / 5 * v 0 + 2 / 5 * v 1, 1 / 5 * v 0 + 3 / 5 * v 1] := rfl

/-- After `n` hours the part along `(2, 1)` is unchanged, and the part along `(1, -1)` is multiplied
by `(2/5) ^ n`. -/
theorem hour_pow (a b : ℝ) (n : ℕ) :
    (hour ^ n) ![2 * a + b, a - b] =
      ![2 * a + b * (2 / 5) ^ n, a - b * (2 / 5) ^ n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, hour_apply]
    ext i
    fin_cases i <;> simp <;> ring

/-- `(2, 1)` is an eigenvector of `hour` for `1` and `(1, -1)` one for `2/5`, and there are no other
eigenvalues. From `(90, 0)` one gets `(60 + 30 (2/5)^n, 30 - 30 (2/5)^n)` after `n` hours. From
every real `(x, y)` with `x + y = 90` the states tend to `(60, 30)`. -/
theorem certificate :
    (∀ x y : ℝ, hour ![x, y] = ![4 * x / 5 + 2 * y / 5, x / 5 + 3 * y / 5]) ∧
    HasEigenvector hour 1 ![2, 1] ∧
    HasEigenvector hour (2 / 5) ![1, -1] ∧
    (∀ c : ℝ, HasEigenvalue hour c ↔ c = 1 ∨ c = 2 / 5) ∧
    (∀ n : ℕ, (hour ^ n) ![90, 0] = ![60 + 30 * (2 / 5) ^ n, 30 - 30 * (2 / 5) ^ n]) ∧
    ∀ x y : ℝ, x + y = 90 →
      Tendsto (fun n : ℕ => (hour ^ n) ![x, y]) atTop (𝓝 ![60, 30]) := by
  have e1 : HasEigenvector hour 1 ![2, 1] := by
    refine hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ?_, fun h => by simpa using congrFun h 0⟩
    rw [hour_apply]
    ext i
    fin_cases i <;> simp <;> norm_num
  have e2 : HasEigenvector hour (2 / 5) ![1, -1] := by
    refine hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ?_, fun h => by simpa using congrFun h 0⟩
    rw [hour_apply]
    ext i
    fin_cases i <;> simp <;> norm_num
  refine ⟨fun x y => ?_, e1, e2, fun c => ⟨fun h => ?_, ?_⟩, fun n => ?_, fun x y h => ?_⟩
  · rw [hour_apply]
    ext i
    fin_cases i <;> simp <;> ring
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hv' := hv.apply_eq_smul
    rw [hour_apply] at hv'
    have h1 : 4 / 5 * v 0 + 2 / 5 * v 1 = c * v 0 := by simpa using congrFun hv' 0
    have h2 : 1 / 5 * v 0 + 3 / 5 * v 1 = c * v 1 := by simpa using congrFun hv' 1
    have h0 : v 0 ≠ 0 := by
      intro h0
      refine hv.2 ?_
      ext i
      fin_cases i
      · simpa using h0
      · simp only [h0] at h1
        simpa using h1
    have h3 : (c - 1) * (c - 2 / 5) = 0 := by
      refine (mul_eq_zero.1 (?_ : v 0 * ((c - 1) * (c - 2 / 5)) = 0)).resolve_left h0
      linear_combination (3 / 5 - c) * h1 - 2 / 5 * h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact hasEigenvalue_of_hasEigenvector e1
    · exact hasEigenvalue_of_hasEigenvector e2
  · have h := hour_pow 30 30 n
    norm_num at h ⊢
    exact h
  · have hs : (![x, y] : Fin 2 → ℝ) = ![2 * 30 + (x - 60), 30 - (x - 60)] := by
      ext i
      fin_cases i
      · simp
        ring
      · simp
        linarith
    have hp : Tendsto (fun n : ℕ => (x - 60) * (2 / 5 : ℝ) ^ n) atTop (𝓝 ((x - 60) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at hp
    rw [hs]
    simp only [hour_pow]
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · have := hp.const_add (2 * 30)
      norm_num at this ⊢
      exact this
    · have := hp.const_sub 30
      norm_num at this ⊢
      exact this

end Arche.Developments.TenTimes.Claim5
