import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SeriesMultiply.Claim4

open Finset Polynomial

/-!
Certificate for the claim `m4` of `dev.comb.genfun.operations.series-multiply`, stated in the problem
"All sums equally likely?". Only the values of `p` and `q` at 1, ..., 6 are used.
-/

/-- The claim `m4`. The numbers need not be probabilities. -/
theorem certificate :
    ¬ ∃ p q : ℕ → ℝ, ∀ s ∈ Icc 2 12,
      ∑ c ∈ Icc 1 6 ×ˢ Icc 1 6 with c.1 + c.2 = s, p c.1 * q c.2 = 1 / 11 := by
  rintro ⟨p, q, h⟩
  have I : Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  simp only [sum_filter, sum_product, I] at h
  have e2 := h 2 (by decide)
  have e3 := h 3 (by decide)
  have e4 := h 4 (by decide)
  have e5 := h 5 (by decide)
  have e6 := h 6 (by decide)
  have e7 := h 7 (by decide)
  have e8 := h 8 (by decide)
  have e9 := h 9 (by decide)
  have e10 := h 10 (by decide)
  have e11 := h 11 (by decide)
  have e12 := h 12 (by decide)
  norm_num at e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  -- `P` has degree 5, so it has a real zero `z`
  have p6 : p 6 ≠ 0 := by
    intro h0
    simp [h0] at e12
  let P : ℝ[X] := C (p 6) * X ^ 5 + C (p 5) * X ^ 4 + C (p 4) * X ^ 3 + C (p 3) * X ^ 2 +
    C (p 2) * X + C (p 1)
  have deg : P.natDegree = 5 := by
    simp only [P]
    compute_degree!
  obtain ⟨z, hz⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := P) (by rw [deg]; decide)
  have hP : p 6 * z ^ 5 + p 5 * z ^ 4 + p 4 * z ^ 3 + p 3 * z ^ 2 + p 2 * z + p 1 = 0 := by
    simpa [P] using hz
  -- so `1 + z + ... + z^10 = 0`
  have sum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8 + z ^ 9 + z ^ 10 = 0 := by
    linear_combination
      11 * (q 6 * z ^ 5 + q 5 * z ^ 4 + q 4 * z ^ 3 + q 3 * z ^ 2 + q 2 * z + q 1) * hP
      - 11 * (e2 + z * e3 + z ^ 2 * e4 + z ^ 3 * e5 + z ^ 4 * e6 + z ^ 5 * e7 + z ^ 6 * e8
        + z ^ 7 * e9 + z ^ 8 * e10 + z ^ 9 * e11 + z ^ 10 * e12)
  -- so `z^11 = 1` and `z = 1`, but then the sum is 11
  have pow : z ^ 11 = 1 := by linear_combination (z - 1) * sum
  have one : z = 1 := (Odd.strictMono_pow (by decide : Odd 11)).injective (by simpa using pow)
  rw [one] at sum
  norm_num at sum

end Arche.Developments.SeriesMultiply.Claim4
