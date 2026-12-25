import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Arche.Lessons.Next.C4Numeric.ManyRoundings

/-!
`lin.numeric.rotation`: one plane rotation calculated with the accuracy `u`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Rotation

open Arche.Lessons.Next.C4Numeric.Shared

/-- `ch` and `sh` are calculated from `a` and `b` by `r̂ = √(a·a + b·b)`, `ĉ = a / r̂`,
`ŝ = b / r̂`; each of the six operations has the accuracy `u`. -/
def RotCoef (u a b ch sh : ℝ) : Prop :=
  ∃ a2 b2 t rh : ℝ, Acc u (a * a) a2 ∧ Acc u (b * b) b2 ∧ Acc u (a2 + b2) t ∧
    Acc u (√t) rh ∧ Acc u (a / rh) ch ∧ Acc u (b / rh) sh

/-- `(w₁, w₂)` is calculated as `(ĉ x + ŝ y, ĉ y - ŝ x)`; each of the six operations has the
accuracy `u`. -/
def RotApply (u ch sh x y w₁ w₂ : ℝ) : Prop :=
  ∃ p₁ p₂ p₃ p₄ : ℝ, Acc u (ch * x) p₁ ∧ Acc u (sh * y) p₂ ∧ Acc u (p₁ + p₂) w₁ ∧
    Acc u (ch * y) p₃ ∧ Acc u (sh * x) p₄ ∧ Acc u (p₃ - p₄) w₂

/-- Step 1, the length: `r (1-u)² ≤ r̂ ≤ r (1+u)²`. -/
lemma length_bounds {u a b a2 b2 t rh : ℝ} (hu : 0 ≤ u) (hu1 : u < 1)
    (ha : Acc u (a * a) a2) (hb : Acc u (b * b) b2) (ht : Acc u (a2 + b2) t)
    (hr : Acc u (√t) rh) :
    √(a ^ 2 + b ^ 2) * (1 - u) ^ 2 ≤ rh ∧ rh ≤ √(a ^ 2 + b ^ 2) * (1 + u) ^ 2 := by
  obtain ⟨d1, h1, rfl⟩ := ha
  obtain ⟨d2, h2, rfl⟩ := hb
  obtain ⟨d3, h3, rfl⟩ := ht
  obtain ⟨d4, h4, rfl⟩ := hr
  rw [abs_le] at h1 h2 h3 h4
  set r := √(a ^ 2 + b ^ 2) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  -- the sum of the two rounded squares
  have lo : r ^ 2 * (1 - u) ≤ a * a * (1 + d1) + b * b * (1 + d2) := by
    rw [hr2]; nlinarith [mul_self_nonneg a, mul_self_nonneg b,
      mul_nonneg (mul_self_nonneg a) (by linarith : 0 ≤ d1 + u),
      mul_nonneg (mul_self_nonneg b) (by linarith : 0 ≤ d2 + u)]
  have hi : a * a * (1 + d1) + b * b * (1 + d2) ≤ r ^ 2 * (1 + u) := by
    rw [hr2]; nlinarith [mul_self_nonneg a, mul_self_nonneg b,
      mul_nonneg (mul_self_nonneg a) (by linarith : 0 ≤ u - d1),
      mul_nonneg (mul_self_nonneg b) (by linarith : 0 ≤ u - d2)]
  set z := a * a * (1 + d1) + b * b * (1 + d2) with hz
  have hz0 : 0 ≤ z := le_trans (mul_nonneg (sq_nonneg r) (by linarith)) lo
  have lo2 : (r * (1 - u)) ^ 2 ≤ z * (1 + d3) := by
    calc (r * (1 - u)) ^ 2 = r ^ 2 * (1 - u) * (1 - u) := by ring
      _ ≤ z * (1 + d3) := mul_le_mul lo (by linarith) (by linarith) hz0
  have hi2 : z * (1 + d3) ≤ (r * (1 + u)) ^ 2 := by
    calc z * (1 + d3) ≤ r ^ 2 * (1 + u) * (1 + u) :=
          mul_le_mul hi (by linarith) (by linarith) (by positivity)
      _ = (r * (1 + u)) ^ 2 := by ring
  -- the square root
  have lo3 : r * (1 - u) ≤ √(z * (1 + d3)) := Real.le_sqrt_of_sq_le lo2
  have hi3 : √(z * (1 + d3)) ≤ r * (1 + u) := Real.sqrt_le_iff.2 ⟨by positivity, hi2⟩
  -- it is rounded once more
  constructor
  · calc r * (1 - u) ^ 2 = r * (1 - u) * (1 - u) := by ring
      _ ≤ _ := mul_le_mul lo3 (by linarith) (by linarith) (Real.sqrt_nonneg _)
  · calc _ ≤ r * (1 + u) * (1 + u) :=
          mul_le_mul hi3 (by linarith) (by linarith) (by positivity)
      _ = r * (1 + u) ^ 2 := by ring

/-- Step 1, the division: `ĉ = c (1+θ)` with
`(1-u)/(1+u)² ≤ 1+θ ≤ (1+u)/(1-u)²`; the same for `ŝ`. -/
lemma coef_bounds {u a r rh ch : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (hr : 0 < r)
    (hlo : r * (1 - u) ^ 2 ≤ rh) (hhi : rh ≤ r * (1 + u) ^ 2) (hc : Acc u (a / rh) ch) :
    ∃ θ : ℝ, ch = a / r * (1 + θ) ∧ (1 - u) / (1 + u) ^ 2 ≤ 1 + θ ∧
      1 + θ ≤ (1 + u) / (1 - u) ^ 2 := by
  obtain ⟨d, hd, rfl⟩ := hc
  rw [abs_le] at hd
  have h1 : 0 < 1 - u := by linarith
  have hrh : 0 < rh := lt_of_lt_of_le (by positivity) hlo
  refine ⟨r / rh * (1 + d) - 1, by field_simp; ring, ?_, ?_⟩
  · rw [add_sub_cancel, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hrh]
    calc (1 - u) * rh ≤ (1 + d) * (r * (1 + u) ^ 2) :=
          mul_le_mul (by linarith) hhi hrh.le (by linarith)
      _ = _ := by ring
  · rw [add_sub_cancel, div_mul_eq_mul_div, div_le_div_iff₀ hrh (by positivity)]
    calc r * (1 + d) * (1 - u) ^ 2 = (1 + d) * (r * (1 - u) ^ 2) := by ring
      _ ≤ (1 + u) * rh := mul_le_mul (by linarith) hlo (by positivity) (by linarith)

/-- `lin.numeric.many-roundings` for five factors `1-u` and for five factors `(1-u)⁻¹`. -/
lemma five_factors {u : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1) :
    1 - γ u 5 ≤ (1 - u) ^ 5 ∧ ((1 - u) ^ 5)⁻¹ ≤ 1 + γ u 5 := by
  have hu1 : u < 1 := by linarith
  have hd : |-u| ≤ u := by rw [abs_neg, abs_of_nonneg hu]
  have h := (ManyRoundings.manyRoundings 5 u hu hu1 (by exact_mod_cast h5)).1
  obtain ⟨θ, e, b⟩ := h (fun _ => -u) (fun _ => 1) (fun _ => hd) (fun _ => Or.inl rfl)
  obtain ⟨θ', e', b'⟩ := h (fun _ => -u) (fun _ => -1) (fun _ => hd) (fun _ => Or.inr rfl)
  simp only [zpow_one, zpow_neg_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← sub_eq_add_neg, inv_pow] at e e'
  rw [abs_le] at b b'
  constructor <;> linarith

/-- Step 2, one factor: `1+θ` with two more roundings differs from `1` by at most `γ₅`. -/
lemma factor_bound {u τ d e : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1)
    (hlo : (1 - u) / (1 + u) ^ 2 ≤ τ) (hhi : τ ≤ (1 + u) / (1 - u) ^ 2)
    (hd : |d| ≤ u) (he : |e| ≤ u) : |τ * (1 + d) * (1 + e) - 1| ≤ γ u 5 := by
  rw [abs_le] at hd he
  have h1 : 0 < 1 - u := by linarith
  have hinv : (1 + u) * (1 - u) ≤ 1 := by nlinarith
  have hτ : 0 ≤ τ := le_trans (by positivity) hlo
  obtain ⟨g1, g2⟩ := five_factors hu h5
  -- between `(1-u)³/(1+u)²` and `(1+u)³/(1-u)²`
  have lo : (1 - u) ^ 3 / (1 + u) ^ 2 ≤ τ * (1 + d) * (1 + e) := by
    calc (1 - u) ^ 3 / (1 + u) ^ 2 = (1 - u) / (1 + u) ^ 2 * (1 - u) * (1 - u) := by ring
      _ ≤ τ * (1 + d) * (1 + e) :=
        mul_le_mul (mul_le_mul hlo (by linarith) h1.le hτ) (by linarith) h1.le
          (mul_nonneg hτ (by linarith))
  have hi : τ * (1 + d) * (1 + e) ≤ (1 + u) ^ 3 / (1 - u) ^ 2 := by
    calc τ * (1 + d) * (1 + e) ≤ (1 + u) / (1 - u) ^ 2 * (1 + u) * (1 + u) :=
        mul_le_mul (mul_le_mul hhi (by linarith) (by linarith) (by positivity)) (by linarith)
          (by linarith) (by positivity)
      _ = (1 + u) ^ 3 / (1 - u) ^ 2 := by ring
  -- hence between `(1-u)⁵` and `(1-u)⁻⁵`
  have lo2 : (1 - u) ^ 5 ≤ (1 - u) ^ 3 / (1 + u) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (1 - u) ^ 5 * (1 + u) ^ 2 = (1 - u) ^ 3 * ((1 + u) * (1 - u)) ^ 2 := by ring
      _ ≤ (1 - u) ^ 3 * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) hinv
      _ = _ := mul_one _
  have hi2 : (1 + u) ^ 3 / (1 - u) ^ 2 ≤ ((1 - u) ^ 5)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (1 + u) ^ 3 * (1 - u) ^ 5 = ((1 + u) * (1 - u)) ^ 3 * (1 - u) ^ 2 := by ring
      _ ≤ 1 * (1 - u) ^ 2 := by
        gcongr
        exact pow_le_one₀ (by positivity) hinv
      _ = _ := one_mul _
  rw [abs_le]
  constructor <;> linarith

/-- Step 2: the entries of `ŵ` are `c x (1+θ₁) + s y (1+θ₂)` and `c y (1+θ₃) - s x (1+θ₄)`
with `|θᵢ| ≤ γ₅`. -/
lemma entries {u a b ch sh x y w₁ w₂ : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1)
    (hab : ¬(a = 0 ∧ b = 0)) (hG : RotCoef u a b ch sh) (hw : RotApply u ch sh x y w₁ w₂) :
    ∃ θ₁ θ₂ θ₃ θ₄ : ℝ, |θ₁| ≤ γ u 5 ∧ |θ₂| ≤ γ u 5 ∧ |θ₃| ≤ γ u 5 ∧ |θ₄| ≤ γ u 5 ∧
      w₁ = a / √(a ^ 2 + b ^ 2) * x * (1 + θ₁) + b / √(a ^ 2 + b ^ 2) * y * (1 + θ₂) ∧
      w₂ = a / √(a ^ 2 + b ^ 2) * y * (1 + θ₃) - b / √(a ^ 2 + b ^ 2) * x * (1 + θ₄) := by
  have hu1 : u < 1 := by linarith
  have hr : 0 < √(a ^ 2 + b ^ 2) := by
    apply Real.sqrt_pos.2
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
      positivity
    · positivity
  obtain ⟨a2, b2, t, rh, h1, h2, h3, h4, hc, hs⟩ := hG
  obtain ⟨l1, l2⟩ := length_bounds hu hu1 h1 h2 h3 h4
  obtain ⟨tc, rfl, c1, c2⟩ := coef_bounds hu hu1 hr l1 l2 hc
  obtain ⟨ts, rfl, s1, s2⟩ := coef_bounds hu hu1 hr l1 l2 hs
  obtain ⟨p₁, p₂, p₃, p₄, ⟨d1, e1, rfl⟩, ⟨d2, e2, rfl⟩, ⟨d3, e3, rfl⟩, ⟨d4, e4, rfl⟩,
    ⟨d5, e5, rfl⟩, ⟨d6, e6, rfl⟩⟩ := hw
  exact ⟨_, _, _, _, factor_bound hu h5 c1 c2 e1 e3, factor_bound hu h5 s1 s2 e2 e3,
    factor_bound hu h5 c1 c2 e4 e6, factor_bound hu h5 s1 s2 e5 e6, by ring, by ring⟩

/-- `c² + s² = 1`. -/
lemma cs_sq {a b : ℝ} (hab : ¬(a = 0 ∧ b = 0)) :
    (a / √(a ^ 2 + b ^ 2)) ^ 2 + (b / √(a ^ 2 + b ^ 2)) ^ 2 = 1 := by
  have h : a ^ 2 + b ^ 2 ≠ 0 := fun h => hab (by constructor <;> nlinarith)
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), ← add_div, div_self h]

/-- `G (a, b) = (r, 0)`. -/
lemma takes_to_axis {a b : ℝ} (hab : ¬(a = 0 ∧ b = 0)) :
    a / √(a ^ 2 + b ^ 2) * a + b / √(a ^ 2 + b ^ 2) * b = √(a ^ 2 + b ^ 2) ∧
      a / √(a ^ 2 + b ^ 2) * b - b / √(a ^ 2 + b ^ 2) * a = 0 := by
  have h : a ^ 2 + b ^ 2 ≠ 0 := fun h => hab (by constructor <;> nlinarith)
  have hr : √(a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨?_, by ring⟩
  field_simp
  exact (Real.sq_sqrt (by positivity)).symm

/-- Step 3 with squares: `‖ŵ - G v‖² ≤ 2 γ₅² ‖v‖²`. -/
lemma rotation_sq {u a b ch sh x y w₁ w₂ : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1)
    (hab : ¬(a = 0 ∧ b = 0)) (hG : RotCoef u a b ch sh) (hw : RotApply u ch sh x y w₁ w₂) :
    (w₁ - (a / √(a ^ 2 + b ^ 2) * x + b / √(a ^ 2 + b ^ 2) * y)) ^ 2 +
      (w₂ - (a / √(a ^ 2 + b ^ 2) * y - b / √(a ^ 2 + b ^ 2) * x)) ^ 2 ≤
      2 * γ u 5 ^ 2 * (x ^ 2 + y ^ 2) := by
  obtain ⟨θ₁, θ₂, θ₃, θ₄, h1, h2, h3, h4, rfl, rfl⟩ := entries hu h5 hab hG hw
  have hcs := cs_sq hab
  set c := a / √(a ^ 2 + b ^ 2)
  set s := b / √(a ^ 2 + b ^ 2)
  have key : ∀ p q θ θ' : ℝ, |θ| ≤ γ u 5 → |θ'| ≤ γ u 5 →
      (p * θ + q * θ') ^ 2 ≤ (γ u 5 * (|p| + |q|)) ^ 2 := by
    intro p q θ θ' h h'
    apply sq_le_sq'
    all_goals
      have := abs_le.1 (show |p * θ + q * θ'| ≤ γ u 5 * (|p| + |q|) by
        calc |p * θ + q * θ'| ≤ |p| * |θ| + |q| * |θ'| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |p| * γ u 5 + |q| * γ u 5 := by gcongr
          _ = _ := by ring)
      linarith [this.1, this.2]
  have k1 := key (c * x) (s * y) θ₁ θ₂ h1 h2
  have k2 := key (c * y) (-(s * x)) θ₃ θ₄ h3 h4
  rw [abs_neg] at k2
  simp only [abs_mul] at k1 k2
  -- the sum of the squares of the two brackets
  have br : (|c| * |x| + |s| * |y|) ^ 2 + (|c| * |y| + |s| * |x|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    have e1 : (|c| * |x| + |s| * |y|) ^ 2 + (|c| * |y| + |s| * |x|) ^ 2 =
        (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) + (2 * (|c| * |s|)) * (2 * (|x| * |y|)) := by
      rw [← sq_abs c, ← sq_abs s, ← sq_abs x, ← sq_abs y]; ring
    have e2 : 2 * (|c| * |s|) ≤ 1 := by
      rw [← hcs, ← sq_abs c, ← sq_abs s]; nlinarith [sq_nonneg (|c| - |s|)]
    have e3 : 2 * (|x| * |y|) ≤ x ^ 2 + y ^ 2 := by
      rw [← sq_abs x, ← sq_abs y]; nlinarith [sq_nonneg (|x| - |y|)]
    rw [e1, hcs]
    have := mul_le_mul e2 e3 (by positivity) zero_le_one
    linarith
  calc _ = (c * x * θ₁ + s * y * θ₂) ^ 2 + (c * y * θ₃ + -(s * x) * θ₄) ^ 2 := by ring
    _ ≤ _ := add_le_add k1 k2
    _ = γ u 5 ^ 2 * ((|c| * |x| + |s| * |y|) ^ 2 + (|c| * |y| + |s| * |x|) ^ 2) := by ring
    _ ≤ γ u 5 ^ 2 * (2 * (x ^ 2 + y ^ 2)) := by gcongr
    _ = _ := by ring

/-- From squares to lengths. -/
lemma sqrt_form {u E v : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1) (h : E ≤ 2 * γ u 5 ^ 2 * v) :
    √E ≤ √2 * γ u 5 * √v := by
  have hγ : 0 ≤ γ u 5 := by
    unfold γ; push_cast; exact div_nonneg (by linarith) (by linarith)
  calc √E ≤ √(2 * γ u 5 ^ 2 * v) := Real.sqrt_le_sqrt h
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hγ]

/-- **`lin.numeric.rotation.proof`**. Let `(a, b) ≠ 0`, `r = √(a² + b²)`, `c = a / r`,
`s = b / r`, and let `ĉ`, `ŝ` and `ŵ` be calculated with the accuracy `u`, `5u < 1`. The exact map
`G` is a rotation (`c² + s² = 1`) and takes `(a, b)` to `(r, 0)`; for every `v = (x, y)` we have
`‖ŵ - G v‖ ≤ √2 γ₅ ‖v‖`; and for `v = (a, b)` this stays true if the second entry of `ŵ` is
replaced by `0`. -/
theorem rotation {u a b ch sh : ℝ} (hu : 0 ≤ u) (h5 : 5 * u < 1) (hab : (a, b) ≠ (0, 0))
    (hG : RotCoef u a b ch sh) :
    let r := √(a ^ 2 + b ^ 2)
    let c := a / r
    let s := b / r
    let η := √2 * γ u 5
    (c ^ 2 + s ^ 2 = 1 ∧ c * a + s * b = r ∧ c * b - s * a = 0) ∧
    η = √2 * (5 * u / (1 - 5 * u)) ∧
    (∀ x y w₁ w₂ : ℝ, RotApply u ch sh x y w₁ w₂ →
      √((w₁ - (c * x + s * y)) ^ 2 + (w₂ - (c * y - s * x)) ^ 2) ≤ η * √(x ^ 2 + y ^ 2)) ∧
    (∀ w₁ w₂ : ℝ, RotApply u ch sh a b w₁ w₂ →
      √((w₁ - (c * a + s * b)) ^ 2 + (0 - (c * b - s * a)) ^ 2) ≤ η * √(a ^ 2 + b ^ 2)) := by
  have hab' : ¬(a = 0 ∧ b = 0) := fun h => hab (by rw [h.1, h.2])
  refine ⟨⟨cs_sq hab', takes_to_axis hab'⟩, by simp [γ], fun x y w₁ w₂ hw => ?_,
    fun w₁ w₂ hw => ?_⟩
  · exact sqrt_form hu h5 (rotation_sq hu h5 hab' hG hw)
  · -- the second entry of `G (a, b)` is `0`, so the error becomes no larger
    refine sqrt_form hu h5 (le_trans ?_ (rotation_sq hu h5 hab' hG hw))
    rw [(takes_to_axis hab').2, sub_zero]
    nlinarith [sq_nonneg (w₂ - 0)]

end Arche.Lessons.Next.C4Numeric.Rotation
