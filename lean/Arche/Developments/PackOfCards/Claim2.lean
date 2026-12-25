import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace Arche.Developments.PackOfCards.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.series.stirling.pack-of-cards`, stated in the section
"A sum with half ends".

`f'` is the slope of `f`; at the two ends of the interval it is the one-sided slope.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- the sum, for every whole number `n ≥ 1` and every `f` with a continuous slope on `[1, n]`
    (∀ (n : ℕ), 1 ≤ n → ∀ f f' : ℝ → ℝ,
      (∀ x ∈ Icc (1 : ℝ) n, HasDerivWithinAt f (f' x) (Icc 1 n) x) →
      ContinuousOn f' (Icc 1 n) →
      ∑ k ∈ Finset.Icc 1 n, f k =
        (∫ x in (1 : ℝ)..n, f x) + (f 1 + f n) / 2 + ∫ x in (1 : ℝ)..n, s x * f' x) ∧
    -- `s` is the saw
    (∀ (k : ℤ) (x : ℝ), k ≤ x → x < k + 1 → s x = x - k - 1 / 2) ∧
    -- one piece, with every `c`
    (∀ f f' : ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
      ContinuousOn f' (Icc 0 1) →
      ∀ c : ℝ, ∫ x in (0 : ℝ)..1, f x =
        (1 - c) * f 1 + c * f 0 - ∫ x in (0 : ℝ)..1, (x - c) * f' x) := by
  refine ⟨formula, fun k x h1 h2 => s_eq k ⟨h1, h2⟩, fun f f' hd hc c => ?_⟩
  have le : (0 : ℝ) ≤ 1 := zero_le_one
  have parts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (u := fun x => x - c) (u' := fun _ => 1) (v := f) (v' := f')
    (by fun_prop) (by rw [uIcc_of_le le]; exact fun x hx => (hd x hx).continuousWithinAt)
    (fun x _ => (hasDerivAt_id' x).sub_const c)
    (by
      rw [min_eq_left le, max_eq_right le]
      exact fun x hx => (hd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (by simp) (hc.intervalIntegrable_of_Icc le)
  simp only [one_mul] at parts
  rw [parts]
  ring

end Arche.Developments.PackOfCards.Claim2
