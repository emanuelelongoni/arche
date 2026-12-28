import Arche.Lessons.FourierSeries.Divergence
import Arche.Lessons.FourierSeries.Fejer

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Family
open Arche.Lessons.FourierSeries Bessel Fejer
open Real Finset

private lemma splitBand (c : ℤ → ℂ) (N : ℕ) :
    ∑ i ∈ band N, c i = c 0 + ∑ k ∈ range N, (c (-(k+1 : ℤ)) + c (k+1)) := by
  induction N with
  | zero => simp [band]
  | succ n ih =>
    have hb : band (n+1) = insert (-(n+1 : ℤ)) (insert (n+1 : ℤ) (band n)) := by
      ext i
      simp only [band, mem_Icc, mem_insert]
      omega
    rw [hb, sum_insert, sum_insert, ih, sum_range_succ]
    · ring
    · simp only [band, mem_Icc]; omega
    · simp only [band, mem_Icc, mem_insert]; omega

private lemma attained (N : ℕ) (hN : 1 ≤ N) :
    ∃ f : F, ‖f‖ ≤ 1 ∧ (∀ x, (f x).im = 0) ∧
      (poly (band N) (a f) 0).im = 0 ∧ log N / 4 ≤ (poly (band N) (a f) 0).re := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlog : log N < ∑ k ∈ range N, 1 / ((k:ℝ)+1) := by
    have h := log_add_one_le_harmonic N
    have hlt : log N < log ↑(N+1) := Real.log_lt_log hp (by norm_cast; omega)
    simpa [harmonic, one_div] using hlt.trans_le h
  have hq : 1/4 ≤ 4/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_d2, pi_pos]
  have he : 0 < Divergence.mass N - log N/4 := by
    apply sub_pos.mpr
    calc
      _ = 1/4 * log N := by ring
      _ ≤ 4/π^2 * log N := mul_le_mul_of_nonneg_right hq (log_nonneg (by exact_mod_cast hN))
      _ < _ := (mul_lt_mul_of_pos_left hlog (by positivity : 0 < 4/π^2)).trans_le
        (Divergence.lower N)
  obtain ⟨g,hg,h⟩ := Divergence.test N he
  let f : F := ⟨fun x => ↑(g x), by fun_prop⟩
  have hs : poly (band N) (a f) 0 = (Divergence.L N g : ℂ) := by
    rw [← Divergence.representation]
    simp only [poly, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      e, AddCircle.fourier_eval_zero, mul_one]
    exact splitBand (a f) N
  refine ⟨f, ?_, fun _ => rfl, ?_, ?_⟩
  · apply (f.norm_le zero_le_one).mpr
    intro x
    simpa [f] using (g.norm_le zero_le_one).mp hg x
  · rw [hs, Complex.ofReal_im]
  · rw [hs, Complex.ofReal_re]
    linarith

theorem real_family : ∃ f : ℕ → F, ∀ N : ℕ, 1 ≤ N →
    ‖f N‖ ≤ 1 ∧ (∀ x, (f N x).im = 0) ∧ (poly (band N) (a (f N)) 0).im = 0 ∧
    log N / 4 ≤ (poly (band N) (a (f N)) 0).re := by
  choose! f hf using attained
  exact ⟨f,hf⟩

theorem family : ∃ f : ℕ → F, ∀ N : ℕ, 1 ≤ N →
    ‖f N‖ ≤ 1 ∧ log N / 4 ≤ (poly (band N) (a (f N)) 0).re := by
  obtain ⟨f,h⟩ := real_family
  exact ⟨f, fun N hN => ⟨(h N hN).1, (h N hN).2.2.2⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum2.Family
