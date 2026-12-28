import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Alias

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Extreme
open Alias Complex
open scoped Real
noncomputable section

def gamma (N : ℕ) (f : ℝ → ℂ) (j : ℤ) : ℂ :=
  (∑ l ∈ Finset.range N, f (point N l) * wave (-j) (point N l)) / N

def interp (n : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) n, gamma (2*n+1) f j * wave j x

lemma coeff (i j : ℤ) :
    AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) (wave i) j =
      if j = i then 1 else 0 := by
  letI : Fact (0 < 2*π) := ⟨by positivity⟩
  have h (x : ℝ) : wave i x = AddCircle.fourier i (x : AddCircle (2*π)) := by
    rw [wave, AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  have t := congrFun (AddCircle.fourierCoeff_fourier (T := 2*π) i) j
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Pi.single_apply] at t
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  simp_rw [h]
  exact t

private lemma power (N : ℕ) (j : ℤ) (l : ℕ) :
    wave j (point N l) = wave j (point N 1) ^ l := by
  unfold wave point
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma constant (n : ℕ) (x : ℝ) : interp n (wave (↑(2*n+1 : ℕ))) x = 1 := by
  let N := 2*n+1
  have hN : 0 < N := by unfold N; omega
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have grid (l : ℕ) (hl : l ∈ Finset.range N) : wave N (point N l) = 1 := by
    have e := (sample N hN N 0).mpr (by simp) l (Finset.mem_range.mp hl)
    simpa [wave] using e
  have g (j : ℤ) : gamma N (wave N) j =
      (∑ l ∈ Finset.range N, wave (-j) (point N 1) ^ l) / N := by
    unfold gamma
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [grid l hl, one_mul, power N (-j) l]
  unfold interp
  rw [Finset.sum_eq_single 0]
  · change gamma N (wave N) 0 * wave 0 x = 1
    rw [g]
    simp [wave, hn]
  · intro j hj h
    change gamma N (wave N) j * wave j x = 0
    rw [g]
    have hu : wave (-j) (point N 1) ≠ 1 := by
      intro he
      have hd : (N : ℤ) ∣ -j - 0 := by
        apply (sample N hN (-j) 0).mp
        intro l _
        rw [power N (-j) l, he]
        simp [wave]
      rw [Finset.mem_Icc] at hj
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    have hv : wave (-j) (point N 1) ^ N = 1 := by
      rw [← power, wave, point]
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨-j, ?_⟩
      push_cast
      field_simp [hn]
    rw [geom_sum_eq hu, hv]
    simp
  · simp

theorem certificate (n : ℕ) :
    let N := 2*n+1
    let f := wave N
    let F := interp n f
    let c := AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) f
    (∀ x, F x = 1) ∧ ‖f (π / N) - F (π / N)‖ = 2 ∧
      (2 : ℝ) = 2 * ∑' j : ℤ, if (n : ℤ) < |j| then ‖c j‖ else 0 := by
  intro N f F c
  have hN : 0 < N := by unfold N; omega
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨constant n, ?_, ?_⟩
  · have hf : f (π / N) = -1 := by
      unfold f wave
      rw [← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      field_simp [hn]
    rw [hf, show F (π / N) = 1 from constant n _]
    rw [show (-1:ℂ) - 1 = -2 by norm_num, norm_neg, norm_ofNat]
  · rw [tsum_eq_single (N : ℤ)]
    · have h : (n : ℤ) < |(N : ℤ)| := by rw [abs_of_nonneg (by omega)]; omega
      simp [h, c, f, coeff]
    · intro j hj
      simp [c, f, coeff, hj]

end
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Extreme
