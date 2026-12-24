import Arche.Lessons.Interpolation.Grothendieck
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Interpolation.FalseConstantOne

/-- The matrix `½ (1 1; 1 -1)`. -/
def a : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, -1]

/-- The bound for all signs. -/
def Signs {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (s : Fin m → ℝ) (t : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
    (∀ j, t j = 1 ∨ t j = -1) → |∑ i, ∑ j, a i j * s i * t j| ≤ 1

lemma form (s t : Fin 2 → ℝ) : ∑ i, ∑ j, a i j * s i * t j =
    1 / 2 * (s 0 * (t 0 + t 1) + s 1 * (t 0 - t 1)) := by
  simp [a, Fin.sum_univ_two]; ring

/-- One of `t₁ + t₂` and `t₁ - t₂` is `0` and the other is `±2`, so the absolute value is `1`. -/
lemma signs_eq (s t : Fin 2 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (ht : ∀ j, t j = 1 ∨ t j = -1) :
    |∑ i, ∑ j, a i j * s i * t j| = 1 := by
  rw [form]
  rcases ht 0 with h0 | h0 <;> rcases ht 1 with h1 | h1 <;> rcases hs 0 with h2 | h2 <;>
    rcases hs 1 with h3 | h3 <;> rw [h0, h1, h2, h3] <;> norm_num

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def x : Fin 2 → Plane := ![!₂[1, 0], !₂[0, 1]]
def y : Fin 2 → Plane := ![!₂[1 / √2, 1 / √2], !₂[1 / √2, -(1 / √2)]]

lemma root_sq : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num

lemma unit_x (i : Fin 2) : ‖x i‖ = 1 := by
  have h : ‖x i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    fin_cases i <;> simp [x, Fin.sum_univ_two]
  nlinarith [norm_nonneg (x i)]

lemma unit_y (i : Fin 2) : ‖y i‖ = 1 := by
  have h : ‖y i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have := root_sq
    fin_cases i <;> simp only [y, Fin.sum_univ_two] <;> simp at this ⊢ <;> linarith
  nlinarith [norm_nonneg (y i)]

/-- The four vectors give `√2`. -/
lemma value : ∑ i, ∑ j, a i j * ⟪x i, y j⟫ = √2 := by
  have h : ∑ i, ∑ j, a i j * ⟪x i, y j⟫ = 1 / 2 * (4 * (1 / √2)) := by
    simp [a, x, y, Fin.sum_univ_two, PiLp.inner_apply]; ring
  rw [h]
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp; linarith

/-- The constant of Krivine is less than `1.79`. -/
lemma constant_lt : π / (2 * log (1 + √2)) < 1.79 := by
  -- `ln (1 + √2) = ln 2 + ln ((1 + √2)/2)`, and `exp (0.1845) < 1.207 < (1 + √2)/2`
  have h2 : (1.4141 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have h3 : exp 0.1845 ≤ 1.207 := by
    have h4 : exp (0.1845 / 8) ≤ 1 / (1 - 0.1845 / 8) :=
      exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    calc exp 0.1845 = exp (0.1845 / 8) ^ 8 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ (1 / (1 - 0.1845 / 8)) ^ 8 := by gcongr
      _ ≤ 1.207 := by norm_num
  have h5 : 0.1845 ≤ log ((1 + √2) / 2) := by
    rw [le_log_iff_exp_le (by positivity)]; linarith
  have h6 : log (1 + √2) = log 2 + log ((1 + √2) / 2) := by
    rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h7 := log_two_gt_d9
  have h8 := pi_lt_d4
  have h9 : 0.8776 < log (1 + √2) := by rw [h6]; linarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **ana.interpolation.false-constant-one.witness** -/
theorem falseConstantOne.{u} :
    -- the matrix gives exactly `1` for all signs, and the four unit vectors give `√2 > 1`
    (∀ s t : Fin 2 → ℝ, (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
      |∑ i, ∑ j, a i j * s i * t j| = 1) ∧
    (∀ i, ‖x i‖ = 1) ∧ (∀ j, ‖y j‖ = 1) ∧ ∑ i, ∑ j, a i j * ⟪x i, y j⟫ = √2 ∧ 1 < √2 ∧
    -- so the claim is false
    ¬ (∀ (m n : ℕ) (a : Matrix (Fin m) (Fin n) ℝ), Signs a →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : Fin m → H) (y : Fin n → H),
        (∀ i, ‖x i‖ = 1) → (∀ j, ‖y j‖ = 1) → |∑ i, ∑ j, a i j * ⟪x i, y j⟫| ≤ 1) ∧
    -- what is true: the bound of Grothendieck's inequality, and its size
    (∀ (m n : ℕ) (a : Matrix (Fin m) (Fin n) ℝ), Signs a →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : Fin m → H) (y : Fin n → H),
        (∀ i, ‖x i‖ = 1) → (∀ j, ‖y j‖ = 1) →
          |∑ i, ∑ j, a i j * ⟪x i, y j⟫| ≤ π / (2 * log (1 + √2))) ∧
    π / (2 * log (1 + √2)) < 1.79 ∧
    -- what is true: the claim holds in dimension `1`
    (∀ (m n : ℕ) (a : Matrix (Fin m) (Fin n) ℝ), Signs a →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H], Module.finrank ℝ H = 1 →
        ∀ (x : Fin m → H) (y : Fin n → H),
        (∀ i, ‖x i‖ = 1) → (∀ j, ‖y j‖ = 1) → |∑ i, ∑ j, a i j * ⟪x i, y j⟫| ≤ 1) := by
  have h1 : 1 < √2 := lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨signs_eq, unit_x, unit_y, value, h1, fun h => ?_, fun m n a ha H _ _ x y hx hy =>
    Grothendieck.grothendieck a ha x y (fun i => (hx i).le) fun j => (hy j).le, constant_lt, ?_⟩
  · have := h 2 2 a (fun s t hs ht => (signs_eq s t hs ht).le) Plane x y unit_x unit_y
    rw [value, abs_of_pos (by positivity)] at this
    linarith
  · intro m n a ha H _ _ hH x y hx hy
    -- unit vectors are the signs `±e` for a unit vector `e`
    have : Nontrivial H := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    have hsign : ∀ z : H, ‖z‖ = 1 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z = s • e := by
      intro z hz
      have he0 : e ≠ 0 := by rintro rfl; simp at he
      obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' e he0).mp hH z
      refine ⟨s, ?_, hs.symm⟩
      rw [← hs, norm_smul, he, mul_one, norm_eq_abs] at hz
      exact eq_or_eq_neg_of_abs_eq hz
    choose s hs hxs using fun i => hsign (x i) (hx i)
    choose t ht hyt using fun j => hsign (y j) (hy j)
    have heq : ∑ i, ∑ j, a i j * ⟪x i, y j⟫ = ∑ i, ∑ j, a i j * s i * t j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hxs i, hyt j, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he]
      simp; ring
    rw [heq]
    exact ha s t hs ht

end Arche.Lessons.Interpolation.FalseConstantOne
