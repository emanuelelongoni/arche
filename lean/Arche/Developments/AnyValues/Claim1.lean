import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AnyValues.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.bases.maps.any-values`, the opening.
-/

/-- A map that respects sums respects multiples by rational numbers. -/
theorem map_rat_mul {f : ℝ → ℝ} (hf : ∀ x y, f (x + y) = f x + f y) (r : ℚ) (x : ℝ) :
    f (r * x) = r * f x := by
  have h := map_rat_smul (AddMonoidHom.mk' f hf) r x
  simpa [Rat.smul_def] using h

/-- The claim `m1`. -/
theorem certificate :
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → f 1 = 1 → f (√2) = 0 →
      -- the value at `m + n √2` is `m`
      (∀ m n : ℤ, f (m + n * √2) = m) ∧
      -- as near to 0 as one likes there are values as large as one likes
      (∀ d : ℝ, 0 < d → ∀ N : ℝ, ∃ x, |x| < d ∧ N < f x)) ∧
    -- the two numbers of the text
    (-0.08 < 7 - 5 * √2 ∧ 7 - 5 * √2 < -0.07) ∧
    (0.005 < 99 - 70 * √2 ∧ 99 - 70 * √2 < 0.0051) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have lo : 1.4142134 < √2 := by nlinarith
  have hi : √2 < 1.4142142 := by nlinarith
  refine ⟨fun f hf h1 hs => ⟨fun m n => ?_, fun d hd N => ?_⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hm := map_rat_mul hf m 1
    have hn := map_rat_mul hf n (√2)
    rw [h1, mul_one] at hm
    rw [hs, mul_zero] at hn
    push_cast at hm hn
    rw [hf, hn, add_zero]
    simpa using hm
  · -- take a rational `q > N` and a rational multiple `r √2` near to it
    obtain ⟨q, hq⟩ := exists_rat_gt N
    have pos : 0 < √2 := by linarith
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (show ((q : ℝ) - d) / √2 < q / √2 from div_lt_div_of_pos_right (by linarith) pos)
    rw [div_lt_iff₀ pos] at hr1
    rw [lt_div_iff₀ pos] at hr2
    refine ⟨q * 1 + (-r : ℚ) * √2, ?_, ?_⟩
    · push_cast
      rw [abs_lt]
      constructor <;> linarith
    · rw [hf, map_rat_mul hf, map_rat_mul hf, h1, hs]
      simpa using hq

end Arche.Developments.AnyValues.Claim1
