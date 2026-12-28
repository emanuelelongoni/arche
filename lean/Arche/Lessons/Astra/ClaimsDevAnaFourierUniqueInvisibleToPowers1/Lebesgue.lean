import Arche.Lessons.FourierMeans.Integrable

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Lebesgue
open Arche.Lessons.FourierSeries.Divergence
open Real Filter Set
noncomputable section

lemma mean (N : ℕ) : (∫ t : ℝ in (-1/2)..(1/2), D N t) = 1 := by
  have h := representation 1 N
  simp [S,L,AddCircle.fourierCoeff_const,Pi.single_apply] at h
  have h₀ (x : ℕ) : -1 + -(x:ℤ) ≠ 0 := by omega
  have h₁ (x : ℕ) : (x:ℤ)+1 ≠ 0 := by omega
  apply Complex.ofReal_injective
  simpa [h₀,h₁] using h.symm

lemma dip {N : ℕ} (hn : 1 ≤ N) :
    ∃ t ∈ Icc (-(1:ℝ)/2) (1/2), D N t < 0 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  let t := 3 / (2*(2*(N:ℝ)+1))
  have ht : 0 < t := by unfold t; positivity
  have le : t ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*(2*(N:ℝ)+1))).mpr (by linarith)
  have h := sine N t
  rw [show (2*(N:ℝ)+1)*(π*t) = π/2+π by unfold t; field_simp; ring,
    sin_add_pi,sin_pi_div_two] at h
  have sp : 0 < sin (π*t) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right pi_pos (by linarith))
  refine ⟨t,⟨by linarith,le⟩,?_⟩
  exact neg_of_mul_neg_left (by rw [h]; norm_num) sp.le

lemma strict {N : ℕ} (hn : 1 ≤ N) : 1 < mass N := by
  rw [← mean N,mass]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (by fun_prop) (by fun_prop) (fun _ _ => le_abs_self _) ?_
  obtain ⟨t,ht,h⟩ := dip hn
  exact ⟨t,ht,h.trans_le (abs_nonneg _)⟩

lemma growth : Tendsto mass atTop atTop :=
  tendsto_atTop_mono lower
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by positivity))

def normIntegral (a : ℝ) (N : ℕ) :=
  ∫ t in a..a+1, ‖∑ n ∈ Finset.Icc (-(N:ℤ)) N, AddCircle.fourier n (t : A)‖

lemma round (a : ℝ) (N : ℕ) : normIntegral a N = mass N := by
  have e (t : ℝ) :
      ‖∑ n ∈ Finset.Icc (-(N:ℤ)) N, AddCircle.fourier n (t : A)‖ = |D N t| := by
    have h := Arche.Lessons.FourierMeans.Integrable.D_real N (t : A)
    simp only [Arche.Lessons.FourierMeans.Integrable.D, sum_apply] at h
    rw [h,Complex.norm_real,Real.norm_eq_abs]
  unfold normIntegral mass
  simp_rw [e]
  have h (u : ℝ) := AddCircle.intervalIntegral_preimage (1 : ℝ) u (fun x : A => |D N x|)
  simpa [show (-1:ℝ)/2+1=1/2 by norm_num] using (h a).trans (h (-1/2)).symm

theorem certificate (a : ℝ) :
    (∀ N : ℕ, 1 ≤ N → 1 < normIntegral a N) ∧
    Tendsto (normIntegral a) atTop atTop := by
  rw [funext (round a)]
  exact ⟨fun _ h => strict h,growth⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Lebesgue
