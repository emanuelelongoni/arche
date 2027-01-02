import Arche.Lessons.FourierSeries.Zeta

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Fourth
open Arche.Lessons.FourierSeries Arche.Lessons.FourierSeries.Smooth
open Arche.Lessons.FourierSeries.Wirtinger MeasureTheory Set
open scoped Real

noncomputable section

def half : T := ((1/2 : ℝ) : T)

/-- The two quadratic pieces cancel after translation by half a turn. -/
def roof : F :=
  ⟨fun x => Zeta.f x - Zeta.f (x + half) + 1/4, by fun_prop⟩

lemma value {x : ℝ} (hx : |x| ≤ 1/2) : roof x = (|x| : ℝ) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  change Zeta.f x - Zeta.f ((x : T) + ((1/2 : ℝ) : T)) + 1/4 = _
  rw [← AddCircle.coe_add, Zeta.value (x := x+1/2) ⟨by linarith, by linarith⟩]
  rcases le_total 0 x with h|h
  · rw [Zeta.value (x := x) ⟨h, by linarith⟩, abs_of_nonneg h]
    simp [Zeta.P]
    ring
  · rw [← AddCircle.coe_add_period (p := (1 : ℝ)) x,
      Zeta.value (x := x+1) ⟨by linarith, by linarith⟩, abs_of_nonpos h]
    simp [Zeta.P]
    ring

lemma shifted (n : ℤ) :
    AddCircle.fourierCoeff (fun y => Zeta.f (y + half)) n = a Zeta.f n * e n half := by
  simp only [a, AddCircle.fourierCoeff, smul_eq_mul]
  rw [← integral_mul_const, ← integral_add_right_eq_self
    (μ := μ) (fun y => AddCircle.fourier (-n) y * Zeta.f y * e n half) half]
  apply integral_congr_ae
  filter_upwards with y
  have add : e (-n) (y+half) = e (-n) y * e (-n) half := by
    simp [e, smul_add, AddCircle.toCircle_add]
  have cancel : e (-n) half * e n half = 1 := by
    rw [e, e, ← AddCircle.fourier_add, neg_add_cancel, AddCircle.fourier_zero]
  change e (-n) y * Zeta.f (y+half) = e (-n) (y+half) * Zeta.f (y+half) * e n half
  rw [add, mul_right_comm _ (Zeta.f _), mul_assoc _ (e (-n) half), cancel, mul_one]

lemma formula (n : ℤ) :
    a roof n = a Zeta.f n - a Zeta.f n * (-1 : ℂ)^n + (if n = 0 then 1/4 else 0) := by
  have he : e n half = (-1 : ℂ)^n := by
    rw [half, e, AddCircle.fourier_coe_apply, ← Complex.exp_pi_mul_I,
      ← Complex.exp_intCast_mul]
    push_cast
    congr 1
    ring
  have hc := congrFun (AddCircle.fourierCoeff_const (T := 1) (1/4 : ℂ)) n
  rw [Pi.single_apply] at hc
  rw [← he, ← shifted, ← hc]
  simp only [a, AddCircle.fourierCoeff, smul_eq_mul, roof, ContinuousMap.coe_mk,
    mul_add, mul_sub]
  rw [integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _)),
    integral_sub (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _))]

lemma mean : a roof 0 = 1/4 := by simp [formula]

lemma even (n : ℤ) (hn : Even n) (hne : n ≠ 0) : a roof n = 0 := by
  simp [formula, hn.neg_one_zpow, hne]

lemma odd (n : ℤ) (hn : Odd n) : a roof n = -1 / ((π : ℂ)^2 * n^2) := by
  have hne : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
  rw [formula, hn.neg_one_zpow, Zeta.coefficients n hne]
  simp [hne]
  ring

lemma square : energy roof = 1/12 := by
  rw [energy, μ, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage 1 (-1/2)]
  trans ∫ x : ℝ in (-1/2)..(-1/2 + 1), x^2
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have h : |x| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp only
    rw [value h]
    simp
  rw [integral_pow]
  norm_num

def term (n : ℕ) := 1/((2:ℝ)*n+1)^4

lemma odd_series : HasSum term (π^4/96) := by
  have summable : Summable term := by
    unfold term
    simpa [Function.comp_def, Zeta.term] using
      (Zeta.series 4 (by decide)).comp_injective
        (show Function.Injective (fun n : ℕ => 2*n) by intro i j e; dsimp at e; omega)
  let b (n : ℤ) := ‖a roof n‖^2
  have sym (n : ℕ) : b (-(n+1)) = b (n+1) := by
    have ne : (n : ℤ)+1 ≠ 0 := by omega
    rcases Int.even_or_odd ((n:ℤ)+1) with h|h
    · unfold b; rw [even _ h.neg (neg_ne_zero.mpr ne), even _ h ne]
    · unfold b; rw [odd _ h.neg, odd _ h, Int.cast_neg, neg_sq]
  have he (n : ℕ) : b (↑(2*n : ℕ)+1) = 1/π^4 * term n := by
    unfold b; rw [odd _ (by exact ⟨n, by push_cast; ring⟩)]
    simp only [norm_div, norm_neg, norm_one, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_intCast]
    push_cast
    rw [abs_of_pos Real.pi_pos, abs_of_pos (show (0:ℝ) < 2*n+1 by positivity)]
    unfold term
    field_simp
  have ho (n : ℕ) : b (↑(2*n+1 : ℕ)+1) = 0 := by
    unfold b; rw [even _ ⟨(n:ℤ)+1, by push_cast; ring⟩ (by omega)]
    simp
  have hp : HasSum (fun n : ℕ => b (n+1)) (1/π^4 * ∑' n, term n) := by
    rw [← add_zero (1/π^4 * ∑' n, term n)]
    apply HasSum.even_add_odd
    · simp_rw [he]
      exact summable.hasSum.mul_left _
    · simp_rw [ho]
      exact hasSum_zero
  have hneg : HasSum (fun n : ℕ => b (-(n+1))) (1/π^4 * ∑' n, term n) := by
    simp_rw [sym]
    exact hp
  have eq := (HasSum.of_add_one_of_neg_add_one (f := b) hp hneg).unique (parseval roof)
  rw [square] at eq
  norm_num [b, mean] at eq
  field_simp at eq
  convert summable.hasSum using 1
  linarith

theorem fourth :
    (∀ x : ℝ, |x| ≤ 1/2 → roof x = (|x| : ℝ)) ∧
    a roof 0 = 1/4 ∧
    (∀ n : ℤ, Odd n → a roof n = -1 / ((π : ℂ)^2 * n^2)) ∧
    (∀ n : ℤ, Even n → n ≠ 0 → a roof n = 0) ∧
    energy roof = 1/12 ∧ HasSum term (π^4/96) :=
  ⟨fun _ => value, mean, odd, even, square, odd_series⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers1.Fourth
