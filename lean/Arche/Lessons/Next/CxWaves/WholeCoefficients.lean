import Arche.Lessons.Next.CxWaves.FalseEnough
import Arche.Lessons.Next.CxWaves.SmoothConverse

set_option autoImplicit false

/-!
Certificate for `x.ana.waves.whole-coefficients.solution`: the mean square of a finite sum of waves
is the sum of the squares of its coefficients, and a sum of squares of whole numbers that is at most
`1` has at most one term that is not `0`.
-/

namespace Arche.Lessons.Next.CxWaves.WholeCoefficients

open Arche.Lessons.Next.CxWaves.Shift (wave)
open Arche.Lessons.Next.CxWaves.SmoothConverse (norm_wave)
open Arche.Lessons.Next.CxWaves.Localisation (meanSquare wave_continuous)
open Arche.Lessons.Next.CxWaves.FalseEnough (meanSquare_sum)

/-- The sum `p = ∑_{n = -N}^N c_n e_n` with whole coefficients. -/
noncomputable def waveSum (N : ℕ) (c : ℤ → ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (c n : ℂ) * wave n x

/-- If `|p| ≤ 1` everywhere, the squares of the coefficients have a sum of at most `1`. -/
theorem sum_sq_le {N : ℕ} {c : ℤ → ℤ} (h : ∀ x, ‖waveSum N c x‖ ≤ 1) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n ^ 2 ≤ 1 := by
  have hcont : Continuous (waveSum N c) :=
    continuous_iff_continuousAt.2 fun x => tendsto_finsetSum _ fun n _ =>
      (continuous_const.mul (wave_continuous n)).tendsto x
  have h1 : meanSquare (waveSum N c) ≤ 1 := by
    have h2 : ∫ x in (0 : ℝ)..1, ‖waveSum N c x‖ ^ 2 ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one ((hcont.norm.pow 2).intervalIntegrable _ _)
        intervalIntegrable_const fun x _ => pow_le_one₀ (norm_nonneg _) (h x)
    simpa [meanSquare] using h2
  have h3 := meanSquare_sum (Finset.Icc (-(N : ℤ)) N) fun n => (c n : ℂ)
  simp only [Complex.norm_intCast, sq_abs] at h3
  change meanSquare (waveSum N c) = _ at h3
  rw [h3] at h1
  exact_mod_cast h1

/-- `x.ana.waves.whole-coefficients.solution`: the sums `p = ∑_{n = -N}^N c_n e_n` with whole
coefficients and `|p| ≤ 1` everywhere are exactly `0` and the functions `e_n` and `-e_n` with
`|n| ≤ N`. -/
theorem wholeCoefficients (N : ℕ) :
    {p : ℝ → ℂ | (∃ c : ℤ → ℤ, p = fun x => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (c n : ℂ) * wave n x) ∧
      ∀ x, ‖p x‖ ≤ 1} =
    {p : ℝ → ℂ | p = 0 ∨ ∃ n : ℤ, |n| ≤ N ∧ (p = wave n ∨ p = -wave n)} := by
  ext p
  constructor
  · rintro ⟨⟨c, rfl⟩, h⟩
    have hs := sum_sq_le (c := c) h
    by_cases h0 : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, c n = 0
    · left
      funext x
      exact Finset.sum_eq_zero fun n hn => by rw [h0 n hn, Int.cast_zero, zero_mul]
    · push Not at h0
      obtain ⟨m, hm, hcm⟩ := h0
      right
      have hpos : 1 ≤ c m ^ 2 := (sq_nonneg (c m)).lt_of_ne (pow_ne_zero 2 hcm).symm
      rw [← Finset.add_sum_erase _ _ hm] at hs
      have hnn (n : ℤ) (_ : n ∈ (Finset.Icc (-(N : ℤ)) N).erase m) : 0 ≤ c n ^ 2 := sq_nonneg _
      have hz : ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).erase m, c n ^ 2 = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg hnn)
      have hother := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
      have hone : c m ^ 2 = 1 := by linarith
      have hp : (fun x => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (c n : ℂ) * wave n x) =
          fun x => (c m : ℂ) * wave m x := by
        funext x
        refine Finset.sum_eq_single_of_mem m hm fun n hn hnm => ?_
        rw [pow_eq_zero_iff two_ne_zero |>.1 (hother n (Finset.mem_erase.2 ⟨hnm, hn⟩)),
          Int.cast_zero, zero_mul]
      refine ⟨m, abs_le.2 (Finset.mem_Icc.1 hm), ?_⟩
      rw [hp]
      rcases sq_eq_one_iff.1 hone with h1 | h1
      · left
        funext x
        rw [h1, Int.cast_one, one_mul]
      · right
        funext x
        rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul, Pi.neg_apply]
  · have single (n : ℤ) (hn : |n| ≤ N) (k : ℤ) (x : ℝ) :
        (k : ℂ) * wave n x = ∑ m ∈ Finset.Icc (-(N : ℤ)) N, ((Pi.single n k : ℤ → ℤ) m : ℂ) *
          wave m x := by
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_Icc.2 (abs_le.1 hn)) fun m _ hm => by
        rw [Pi.single_eq_of_ne hm, Int.cast_zero, zero_mul], Pi.single_eq_same]
    rintro (rfl | ⟨n, hn, rfl | rfl⟩)
    · exact ⟨⟨0, funext fun x => by simp⟩, fun x => by simp⟩
    · exact ⟨⟨Pi.single n 1, funext fun x => by rw [← single n hn]; simp⟩,
        fun x => (norm_wave n x).le⟩
    · exact ⟨⟨Pi.single n (-1), funext fun x => by rw [← single n hn]; simp⟩,
        fun x => by rw [Pi.neg_apply, norm_neg, norm_wave]⟩

end Arche.Lessons.Next.CxWaves.WholeCoefficients
