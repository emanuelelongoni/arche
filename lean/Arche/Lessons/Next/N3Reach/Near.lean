import Arche.Lessons.Next.N3Reach.SmallAngles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Numbers and angles that can be drawn and that converge to `∛2` and to 20°. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.Near

open Arche.Straightedge SmallAngles Filter Topology

/-- Double, then take two square roots. -/
def a : ℕ → ℝ
  | 0 => 1
  | n + 1 => √√(2 * a n)

/-- The exponents. -/
def e (n : ℕ) : ℝ := 1/3 * (1 - 1/4^n)

/-- Add 60, then halve twice. The unit is one degree. -/
def x : ℕ → ℝ
  | 0 => 0
  | n + 1 => (60 + x n) / 4

/-! The cube root. -/

lemma sqrt_drawn {t : ℝ} (h0 : 0 ≤ t) (h : Xmark t) : Xmark √t :=
  squareMark _ (by rw [Real.sq_sqrt h0]; exact h)

lemma a_nonneg : ∀ n, 0 ≤ a n
  | 0 => zero_le_one
  | _ + 1 => Real.sqrt_nonneg _

lemma a_drawn : ∀ n, Xmark (a n)
  | 0 => .unit
  | n + 1 => by
    have two : Xmark 2 := by
      change (2 : ℝ) ∈ drawn
      norm_num
    exact sqrt_drawn (Real.sqrt_nonneg _)
      (sqrt_drawn (mul_nonneg zero_le_two (a_nonneg n)) (times two (a_drawn n)))

lemma e_succ (n : ℕ) : e (n + 1) = (1 + e n) / 4 := by
  unfold e
  rw [pow_succ]
  field_simp
  ring

lemma a_eq (n : ℕ) : a n = 2 ^ e n := by
  induction n with
  | zero => simp [a, e]
  | succ n ih =>
    have two : (0 : ℝ) ≤ 2 := by norm_num
    have one : (1:ℝ)/4^n ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have ne : 1 + e n ≠ 0 := by unfold e; linarith
    rw [a, ih, e_succ, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      ← Real.rpow_one_add' two ne, ← Real.rpow_mul two]
    congr 1
    ring

/-- The common factor `1 - 1/4ⁿ` increases to 1 and stays below. -/
lemma factor_mono : StrictMono fun n : ℕ => (1 - 1/4^n : ℝ) := by
  intro m n h
  have : (1:ℝ)/4^n < 1/4^m :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)
  dsimp only
  linarith

lemma factor_lt (n : ℕ) : (1 - 1/4^n : ℝ) < 1 := by
  have : (0:ℝ) < 1/4^n := by positivity
  linarith

lemma factor_tendsto : Tendsto (fun n : ℕ => (1 - 1/4^n : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)
  simpa [one_div, inv_pow] using h.const_sub 1

lemma e_tendsto : Tendsto e atTop (𝓝 (1/3)) := by
  have h := factor_tendsto.const_mul (1/3)
  rwa [mul_one] at h

lemma a_mono : StrictMono a := by
  intro m n h
  rw [a_eq, a_eq]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have := factor_mono h
  dsimp only at this
  unfold e
  linarith

lemma a_lt (n : ℕ) : a n < 2 ^ (1/3 : ℝ) := by
  rw [a_eq]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have := factor_lt n
  unfold e
  linarith

lemma a_tendsto : Tendsto a atTop (𝓝 (2 ^ (1/3 : ℝ))) := by
  rw [show a = fun n => (2:ℝ) ^ e n from funext a_eq]
  exact tendsto_const_nhds.rpow e_tendsto (.inl (by norm_num))

lemma cube : ((2:ℝ)^(1/3 : ℝ))^3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Bounds pass from one term to the next. -/
lemma bounds {n : ℕ} {l u l' u' : ℝ} (h : l < a n ∧ a n < u) (pu : 0 < u')
    (hl : l'^4 ≤ 2*l) (hu : 2*u ≤ u'^4) : l' < a (n+1) ∧ a (n+1) < u' := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [h.1]
  · rw [a, Real.sqrt_lt' pu, Real.sqrt_lt' (by positivity)]
    nlinarith [h.2]

/-- The first values, with five digits after the point. The proof carries seven digits. -/
lemma values : a 0 = 1 ∧ (1.18920 < a 1 ∧ a 1 < 1.18921) ∧ (1.24185 < a 2 ∧ a 2 < 1.24186) ∧
    (1.25538 < a 3 ∧ a 3 < 1.25539) ∧ (1.25878 < a 4 ∧ a 4 < 1.25879) ∧
    (1.25963 < a 5 ∧ a 5 < 1.25964) := by
  have h0 : 0.9999999 < a 0 ∧ a 0 < 1.0000001 := by unfold a; norm_num
  have h1 : 1.1892070 < a 1 ∧ a 1 < 1.1892072 :=
    bounds h0 (by norm_num) (by norm_num) (by norm_num)
  have h2 : 1.2418577 < a 2 ∧ a 2 < 1.2418579 :=
    bounds h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 : 1.2553806 < a 3 ∧ a 3 < 1.2553808 :=
    bounds h2 (by norm_num) (by norm_num) (by norm_num)
  have h4 : 1.2587843 < a 4 ∧ a 4 < 1.2587845 :=
    bounds h3 (by norm_num) (by norm_num) (by norm_num)
  have h5 : 1.2596367 < a 5 ∧ a 5 < 1.2596369 :=
    bounds h4 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The digits of the limit. -/
lemma limit_value : 1.25992 < (2:ℝ)^(1/3 : ℝ) ∧ (2:ℝ)^(1/3 : ℝ) < 1.25993 := by
  have pos : (0:ℝ) ≤ 2^(1/3 : ℝ) := by positivity
  constructor
  · exact lt_of_pow_lt_pow_left₀ 3 pos (by rw [cube]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [cube]; norm_num)

/-! The angle. -/

lemma x_drawn : ∀ n, Drawable (deg (x n))
  | 0 => by simpa [x, deg] using zero
  | n + 1 => by
    have h := half (half (add sixty (x_drawn n)))
    rwa [show (deg 60 + deg (x n)) / 2 / 2 = deg (x (n + 1)) by rw [x]; unfold deg; ring] at h

lemma x_eq (n : ℕ) : x n = 20 * (1 - 1/4^n) := by
  induction n with
  | zero => simp [x]
  | succ n ih =>
    rw [x, ih, pow_succ]
    field_simp
    ring

lemma x_lt (n : ℕ) : x n < 20 := by
  rw [x_eq]
  linarith [factor_lt n]

lemma x_tendsto : Tendsto x atTop (𝓝 20) := by
  rw [show x = fun n : ℕ => (20 * (1 - 1/4^n) : ℝ) from funext x_eq]
  simpa using factor_tendsto.const_mul 20

lemma third_drawn : Xmark (1/3) := by
  change (1/3 : ℝ) ∈ drawn
  exact drawn.div_mem drawn.one_mem (by norm_num)

/-- fld.reach.eg-near. The numbers `a n` can be drawn, increase to `∛2` and never reach it; the
angles of `x n` degrees can be drawn, tend to 20° and never reach it. Neither limit can be drawn,
but the limit `1/3` of the exponents can. -/
theorem eg_near :
    ((∀ n, Xmark (a n)) ∧
      (a 0 = 1 ∧ (1.18920 < a 1 ∧ a 1 < 1.18921) ∧ (1.24185 < a 2 ∧ a 2 < 1.24186) ∧
        (1.25538 < a 3 ∧ a 3 < 1.25539) ∧ (1.25878 < a 4 ∧ a 4 < 1.25879) ∧
        (1.25963 < a 5 ∧ a 5 < 1.25964)) ∧
      (∀ n, a n = 2 ^ e n) ∧ (∀ n, e (n + 1) = (1 + e n) / 4) ∧
      StrictMono a ∧ Tendsto a atTop (𝓝 (2 ^ (1/3 : ℝ))) ∧ (∀ n, a n < 2 ^ (1/3 : ℝ)) ∧
      (1.25992 < (2:ℝ)^(1/3 : ℝ) ∧ (2:ℝ)^(1/3 : ℝ) < 1.25993)) ∧
    ((∀ n, Drawable (deg (x n))) ∧
      (x 0 = 0 ∧ x 1 = 15 ∧ x 2 = 18.75 ∧ x 3 = 19.6875) ∧
      (∀ n, x n = 20 * (1 - 1/4^n)) ∧ Tendsto x atTop (𝓝 20) ∧ (∀ n, x n < 20)) ∧
    ¬ Xmark (2 ^ (1/3 : ℝ)) ∧ ¬ Drawable (deg 20) ∧
    Tendsto e atTop (𝓝 (1/3)) ∧ Xmark (1/3) :=
  ⟨⟨a_drawn, values, a_eq, e_succ, a_mono, a_tendsto, a_lt, limit_value⟩,
    ⟨x_drawn, by norm_num [x], x_eq, x_tendsto, x_lt⟩,
    impossible _ cube, not_twenty, e_tendsto, third_drawn⟩

end Arche.Lessons.Next.N3Reach.Near
