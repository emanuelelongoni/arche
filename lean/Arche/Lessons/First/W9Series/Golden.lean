import Arche.Lessons.First.W9Series.Recurrence
import Mathlib.Analysis.Real.Sqrt

/-!
# A whole number made of irrational ones

The Fibonacci numbers are the powers of the golden ratio, divided by `√5` and rounded.
-/

namespace Arche.Lessons.First.W9Series.Golden

open Finset Polynomial Recurrence

/-- The root `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + √5) / 2

/-- The root `ψ = (1 - √5) / 2`. -/
noncomputable def psi : ℝ := (1 - √5) / 2

/-- The coefficients of `F_n = F_{n-1} + F_{n-2}`. -/
def coeff : Fin 2 → ℝ := ![1, 1]

theorem sq_sqrt_five : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem two_lt_sqrt_five : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)

/-! ### The roots -/

theorem charPoly_eq : charPoly coeff = X ^ 2 - X - 1 := by
  simp [charPoly, coeff, Fin.sum_univ_two, sub_sub]

theorem isRoot_iff (x : ℝ) : (charPoly coeff).IsRoot x ↔ x = phi ∨ x = psi := by
  have h : x ^ 2 - x - 1 = (x - phi) * (x - psi) := by
    unfold phi psi
    linear_combination (1 / 4 : ℝ) * sq_sqrt_five
  rw [charPoly_eq, IsRoot, eval_sub, eval_sub, eval_pow, eval_X, eval_one, h, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

theorem phi_sub_psi : phi - psi = √5 := by unfold phi psi; ring

theorem sqrt_five_bounds : (2.23606797 : ℝ) < √5 ∧ √5 < 2.23606798 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-! ### The constants -/

theorem closed_formula (F : ℕ → ℝ) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hF : ∀ n, 2 ≤ n → F n = F (n - 1) + F (n - 2)) (n : ℕ) :
    F n = (phi ^ n - psi ^ n) / √5 := by
  have hs : (0 : ℝ) < √5 := by linarith [two_lt_sqrt_five]
  have hne : phi ≠ psi := fun e => by
    have := phi_sub_psi
    rw [e, sub_self] at this
    linarith
  have hhom : Homogeneous coeff F := by
    intro n hn
    simpa [coeff, Fin.sum_univ_two] using hF n hn
  have hinj : Function.Injective ![phi, psi] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hroot : ∀ i, (charPoly coeff).IsRoot (![phi, psi] i) := by
    intro i
    rw [isRoot_iff]
    fin_cases i <;> simp
  obtain ⟨w, hw, -⟩ := part_c hinj hroot hhom
  obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, ∀ n, F n = u * phi ^ n + v * psi ^ n :=
    ⟨w 0, w 1, fun n => by simpa [Fin.sum_univ_two] using hw n⟩
  -- the initial values
  have e0 : u + v = 0 := by simpa [h0] using (huv 0).symm
  have e1 : u * phi + v * psi = 1 := by simpa [h1] using (huv 1).symm
  have hu : u = 1 / √5 := by
    rw [eq_div_iff hs.ne', ← phi_sub_psi]
    linear_combination e1 - psi * e0
  have hv : v = -(1 / √5) := by linear_combination e0 - hu
  rw [huv n, hu, hv]
  ring

/-! ### Rounding -/

theorem abs_psi_lt_one : |psi| < 1 := by
  have := sqrt_five_bounds
  rw [abs_lt]
  unfold psi
  constructor <;> linarith [this.1, this.2]

theorem second_term_small (n : ℕ) : |psi ^ n / √5| < 1 / 2 := by
  have h2 := two_lt_sqrt_five
  have hs : (0 : ℝ) < √5 := by linarith
  rw [abs_div, abs_pow, abs_of_pos hs, div_lt_iff₀ hs]
  have := pow_le_one₀ (n := n) (abs_nonneg psi) abs_psi_lt_one.le
  linarith

/-- A whole number at distance less than `1/2` is nearer than every other whole number. -/
theorem nearest {x : ℝ} {k m : ℤ} (hk : |(k : ℝ) - x| < 1 / 2) (hm : m ≠ k) :
    |(k : ℝ) - x| < |(m : ℝ) - x| := by
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - k| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
  have h2 : |(m : ℝ) - k| ≤ |(m : ℝ) - x| + |(k : ℝ) - x| := by
    rw [abs_sub_comm (k : ℝ) x]
    exact abs_sub_le _ _ _
  linarith

theorem phi_pow_ten : phi ^ 10 = (123 + 55 * √5) / 2 := by
  have h2 : phi ^ 2 = phi + 1 := by
    unfold phi
    linear_combination (1 / 4 : ℝ) * sq_sqrt_five
  have h4 : phi ^ 4 = 3 * phi + 2 := by
    linear_combination (phi ^ 2 + phi + 2) * h2
  have h8 : phi ^ 8 = 21 * phi + 13 := by
    linear_combination (phi ^ 4 + 3 * phi + 2) * h4 + 9 * h2
  have h10 : phi ^ 10 = 55 * phi + 34 := by
    linear_combination phi ^ 2 * h8 + (21 * phi + 34) * h2
  rw [h10]
  unfold phi
  ring

/-- comb.genfun.eg-golden. The roots with their decimals, the closed formula, the rounding, and
the values for `n = 10`. The first decimals `x.yz…` are stated as bounds. -/
theorem golden (F : ℕ → ℤ) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hF : ∀ n, 2 ≤ n → F n = F (n - 1) + F (n - 2)) :
    charPoly coeff = X ^ 2 - X - 1 ∧
    (∀ x : ℝ, (charPoly coeff).IsRoot x ↔ x = (1 + √5) / 2 ∨ x = (1 - √5) / 2) ∧
    (1.618 < (1 + √5) / 2 ∧ (1 + √5) / 2 < 1.619) ∧
    (-0.619 < (1 - √5) / 2 ∧ (1 - √5) / 2 < -0.618) ∧
    (∀ n, (F n : ℝ) = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5) ∧
    (∀ n, |((1 - √5) / 2) ^ n / √5| < 1 / 2) ∧
    (∀ n, |(F n : ℝ) - ((1 + √5) / 2) ^ n / √5| < 1 / 2) ∧
    (∀ n (m : ℤ), m ≠ F n →
      |(F n : ℝ) - ((1 + √5) / 2) ^ n / √5| < |(m : ℝ) - ((1 + √5) / 2) ^ n / √5|) ∧
    (55.0036 < ((1 + √5) / 2) ^ 10 / √5 ∧ ((1 + √5) / 2) ^ 10 / √5 < 55.0037) ∧
    F 10 = 55 := by
  obtain ⟨hl, hu⟩ := sqrt_five_bounds
  have hs : (0 : ℝ) < √5 := by linarith
  have hform : ∀ n, (F n : ℝ) = (phi ^ n - psi ^ n) / √5 :=
    closed_formula (fun n => (F n : ℝ)) (by simp [h0]) (by simp [h1])
      fun n hn => by simp only [hF n hn]; push_cast; ring
  have hround : ∀ n, |(F n : ℝ) - phi ^ n / √5| < 1 / 2 := by
    intro n
    have : (F n : ℝ) - phi ^ n / √5 = -(psi ^ n / √5) := by rw [hform n]; ring
    rw [this, abs_neg]
    exact second_term_small n
  refine ⟨charPoly_eq, isRoot_iff, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hform,
    second_term_small, hround, fun n m hm => nearest (hround n) hm, ?_, ?_⟩
  · change 55.0036 < phi ^ 10 / √5 ∧ phi ^ 10 / √5 < 55.0037
    rw [phi_pow_ten, lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> linarith
  · have e2 := hF 2 (by norm_num)
    have e3 := hF 3 (by norm_num)
    have e4 := hF 4 (by norm_num)
    have e5 := hF 5 (by norm_num)
    have e6 := hF 6 (by norm_num)
    have e7 := hF 7 (by norm_num)
    have e8 := hF 8 (by norm_num)
    have e9 := hF 9 (by norm_num)
    have e10 := hF 10 (by norm_num)
    norm_num at e2 e3 e4 e5 e6 e7 e8 e9 e10
    omega

end Arche.Lessons.First.W9Series.Golden
