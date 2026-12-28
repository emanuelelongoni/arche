import Arche.Lessons.Astra.ClaimsFourierSeries1.Best

noncomputable section
namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Oval

open Finset Real ZMod Filter Topology ComplexConjugate
open Arche.Lessons.Astra.ClaimsFourierSeries1.Best

abbrev P := ZMod 5

def ringAt (z : P → ℂ) : ℕ → P → ℂ
  | 0 => z
  | m+1 => fun j => (ringAt z m j + ringAt z m (j+1)) / 2

def r := cos (π/5)
def turn := Complex.exp (↑(π/5 : ℝ) * Complex.I)
def corner (m : ℕ) (j : P) := turn^m * stdAddChar j
def factor (k : P) := (1 + stdAddChar k)/2

lemma rp : 0 < r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma factor_eq (k : P) : factor k = ↑(cos (k.val*(π/5))) *
    Complex.exp (↑(k.val*(π/5) : ℝ) * Complex.I) := by
  rw [factor, character]
  norm_num only [Nat.cast_ofNat]
  generalize k.val*(π/5 : ℝ) = a
  rw [Complex.ofReal_cos, Complex.cos, add_div, div_mul_eq_mul_div,
    add_mul, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  rw [show -(a:ℂ)*Complex.I + a*Complex.I = 0 by ring,
    Complex.exp_zero, show (a:ℂ)*Complex.I + a*Complex.I = 2*a*Complex.I by ring]
  ring

lemma neg (k : P) : factor (-k) = conj (factor k) := by
  simp [factor, AddChar.map_neg_eq_conj, map_ofNat]

lemma one : factor 1 / r = turn := by
  rw [factor_eq, show (1:P).val = 1 by decide]
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rp.ne'
  simp only [Nat.cast_one, one_mul]
  exact mul_div_cancel_left₀ _ hr

lemma slow : ‖factor 2 / r‖ < 1 := by
  rw [norm_div, factor_eq, show (2:P).val = 2 by decide, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos rp, div_lt_one rp]
  norm_num only [Nat.cast_ofNat]
  rw [abs_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)]
  exact cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [pi_pos]) (by linarith [pi_pos])

lemma series (z : P → ℂ) (m : ℕ) (j : P) :
    ringAt z m j = ∑ k, coeff z k * stdAddChar (k*j) * factor k ^ m := by
  induction m generalizing j with
  | zero => simpa [ringAt] using inversion z j
  | succ m ih =>
    simp only [ringAt]
    rw [ih, ih, ← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro k _
    rw [mul_add, mul_one, AddChar.map_add_eq_mul, pow_succ, factor]
    ring

def oval (z : P → ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun x := coeff z 1 * x + coeff z 4 * conj x
  map_add' := by intros; simp only [map_add]; ring
  map_smul' := by intros; simp [Complex.real_smul]; ring

lemma bij (z : P → ℂ) (h : ‖coeff z 1‖ ≠ ‖coeff z 4‖) : Function.Bijective (oval z) := by
  suffices hi : Function.Injective (oval z) from ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change coeff z 1 * x + coeff z 4 * conj x = 0 at hx
  have hh := congrArg norm (eq_neg_of_add_eq_zero_left hx)
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at hh
  exact norm_eq_zero.mp (by by_contra hn; exact h (mul_right_cancel₀ hn hh))

lemma reverse (k : P) : factor (-k) / r = conj (factor k / r) := by
  rw [neg, map_div₀, Complex.conj_ofReal]

lemma residual (z : P → ℂ) (hz : ∑ j, z j = 0) (m : ℕ) (j : P) :
    ringAt z m j / (r:ℂ)^m - oval z (corner m j) =
      coeff z 2 * stdAddChar (2*j) * (factor 2 / r)^m +
      coeff z (-2) * stdAddChar (-2*j) * (factor (-2) / r)^m := by
  have hz' : coeff z 0 = 0 := by rw [coeff, dft_apply_zero, hz, mul_zero]
  have hs (f : P → ℂ) : ∑ k, f k = f 0 + (f 1 + (f 2 + (f (-2) + f (-1)))) := by
    rw [show (univ : Finset P) = {0,1,2,-2,-1} by decide, sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  rw [series, sum_div]
  simp_rw [mul_div_assoc, ← div_pow]
  rw [hs, hz', zero_mul, zero_mul, zero_add, one, reverse 1, one, neg_mul 1 j, one_mul,
    AddChar.map_neg_eq_conj]
  change _ - (coeff z 1 * (turn^m * stdAddChar j) +
    coeff z 4 * conj (turn^m * stdAddChar j)) = _
  rw [show (4:P) = -1 by decide, map_mul (conj : ℂ →+* ℂ), map_pow]
  ring

lemma limit (z : P → ℂ) (hz : ∑ j, z j = 0) :
    Tendsto (fun m : ℕ => fun j => ringAt z m j / (r:ℂ)^m - oval z (corner m j))
      atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h : ‖factor (-2) / r‖ < 1 := by rw [reverse, Complex.norm_conj]; exact slow
  simp only [Pi.zero_apply, residual z hz]
  have hc := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one slow).const_mul
    (coeff z 2 * stdAddChar (2*j))).add ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).const_mul
      (coeff z (-2) * stdAddChar (-2*j)))
  simp only [mul_zero, add_zero] at hc
  exact hc

lemma corners (m : ℕ) :
    (∀ j, ‖corner m j‖ = 1) ∧ Function.Injective (corner m) ∧
    (∀ j, corner m (j+1) = corner m j * Complex.exp (↑(2*π/5 : ℝ) * Complex.I)) := by
  refine ⟨fun j => ?_, fun j k he => ?_, fun j => ?_⟩
  · rw [corner, norm_mul, norm_pow, turn, Complex.norm_exp_ofReal_mul_I,
      character, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  · exact ZMod.injective_stdAddChar
      (mul_left_cancel₀ (pow_ne_zero m (Complex.exp_ne_zero _)) he)
  · have ho : stdAddChar (1:P) = Complex.exp (↑(2*π/5 : ℝ) * Complex.I) := by
      rw [character, show (1:P).val = 1 by decide]
      norm_num
      congr 2
      ring
    rw [corner, corner, AddChar.map_add_eq_mul, ho, mul_assoc]

/-- The scaled iterates approach the indicated rotating points in the
image of the unit circle under a fixed real-linear map. -/
theorem certificate (z : P → ℂ) (hz : ∑ j, z j = 0) :
    Tendsto (fun m : ℕ => fun j => ringAt z m j / (r:ℂ)^m - oval z (corner m j))
      atTop (𝓝 0) ∧
    (∀ m, (∀ j, ‖corner m j‖ = 1) ∧ Function.Injective (corner m) ∧
      (∀ j, corner m (j+1) = corner m j * Complex.exp (↑(2*π/5 : ℝ) * Complex.I))) ∧
    (∀ m j, oval z (corner m j) ∈ (oval z) '' {x : ℂ | ‖x‖ = 1}) ∧
    (‖coeff z 1‖ ≠ ‖coeff z 4‖ → Function.Bijective (oval z)) :=
  ⟨limit z hz, corners, fun m j => ⟨corner m j, (corners m).1 j, rfl⟩, bij z⟩

end Arche.Lessons.Astra.ClaimsFourierSeries1.Oval
