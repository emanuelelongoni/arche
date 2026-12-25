import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwoSquares.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.det.sign.two-squares`, stated in the problem
"Another rule for stretching".
-/

/-- The rule of sliding, and the rule of stretching in which the factor `c` comes out as `χ c`,
for a map `D` that gives a number to two vectors of `K²`. -/
structure Rules {K : Type*} [Field K] (χ : K → K) (D : K × K → K × K → K) : Prop where
  /-- Sliding the second vector along the first. -/
  slide_right : ∀ (c : K) (v w : K × K), D v (w + c • v) = D v w
  /-- Sliding the first vector along the second. -/
  slide_left : ∀ (c : K) (v w : K × K), D (v + c • w) w = D v w
  /-- Stretching the first vector. -/
  stretch_left : ∀ (c : K) (v w : K × K), D (c • v) w = χ c * D v w
  /-- Stretching the second vector. -/
  stretch_right : ∀ (c : K) (v w : K × K), D v (c • w) = χ c * D v w

/-- The number `ad - bc` for `v = (a, b)` and `w = (c, d)`. -/
def det₂ {K : Type*} [Field K] (v w : K × K) : K := v.1 * w.2 - v.2 * w.1

/-- The two rules force the formula `χ(ad - bc) D(e₁, e₂)`. -/
theorem Rules.formula {K : Type*} [Field K] {χ : K → K} (hmul : ∀ a b, χ (a * b) = χ a * χ b)
    {D : K × K → K × K → K} (h : Rules χ D) (v w : K × K) :
    D v w = χ (det₂ v w) * D (1, 0) (0, 1) := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  by_cases ha : a = 0
  · subst ha
    have hswap : D (0, 1) (1, 0) = χ (-1) * D (1, 0) (0, 1) := by
      have h1 := h.slide_right 1 (0, 1) (1, 0)
      have h2 := h.slide_left (-1) (0, 1) (1, 1)
      have h3 := h.slide_right 1 (-1, 0) (1, 1)
      have h4 := h.stretch_left (-1) (1, 0) (0, 1)
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, add_zero,
        zero_add, one_mul, add_neg_cancel] at h1 h2 h3 h4
      rw [← h1, ← h2, ← h3, h4]
    have h1 := h.stretch_left b (0, 1) (c, d)
    have h2 := h.slide_right d (0, 1) (c, 0)
    have h3 := h.stretch_right c (0, 1) (1, 0)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, add_zero,
      zero_add] at h1 h2 h3
    rw [h1, h2, h3, hswap, show det₂ (0, b) (c, d) = b * (c * -1) by simp [det₂], hmul, hmul]
    ring
  · have h1 := h.slide_right (-(c / a)) (a, b) (c, d)
    have h2 := h.stretch_right (d - b * c / a) (a, b) (0, 1)
    have h3 := h.slide_left b (a, 0) (0, 1)
    have h4 := h.stretch_left a (1, 0) (0, 1)
    have e1 : ((c, d) : K × K) + (-(c / a)) • (a, b) = (0, d - b * c / a) := by
      ext
      · simp [ha]
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        ring
    rw [e1] at h1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, add_zero,
      zero_add] at h2 h3 h4
    rw [← h1, h2, h3, h4, ← mul_assoc, ← hmul]
    congr 2
    simp only [det₂]
    field_simp

/-- The claim `m5`. -/
theorem certificate :
    (∀ (K : Type*) [Field K] (χ : K → K), (∀ a b, χ (a * b) = χ a * χ b) → χ 0 = 0 →
      -- the maps with the two rules are exactly the maps `χ(ad - bc) r`
      (∀ D : K × K → K × K → K,
        Rules χ D ↔ ∃ r : K, ∀ v w, D v w = χ (det₂ v w) * r) ∧
      -- and `r` is the value at `e₁, e₂`, if `χ` is not 0
      (χ ≠ 0 → ∀ (D : K × K → K × K → K) (r : K),
        (∀ v w, D v w = χ (det₂ v w) * r) → r = D (1, 0) (0, 1)) ∧
      -- on square matrices of every size, `χ (det A)` respects products
      (∀ (n : Type*) [Fintype n] [DecidableEq n] (A B : Matrix n n K),
        χ (A * B).det = χ A.det * χ B.det)) ∧
    -- the absolute value on the real numbers is such a `χ`
    ((∀ a b : ℝ, |a * b| = |a| * |b|) ∧ |(0 : ℝ)| = 0) ∧
    -- and for it no map with `r` other than 0 is linear in the second argument
    (∀ r : ℝ, r ≠ 0 → ¬ ∀ v : ℝ × ℝ, IsLinearMap ℝ (fun w => |det₂ v w| * r)) := by
  refine ⟨fun K _ χ hmul h0 => ⟨fun D => ⟨fun h => ⟨_, h.formula hmul⟩, ?_⟩, ?_, ?_⟩,
    ⟨abs_mul, abs_zero⟩, ?_⟩
  · rintro ⟨r, hr⟩
    refine ⟨fun c v w => ?_, fun c v w => ?_, fun c v w => ?_, fun c v w => ?_⟩
    · rw [hr, hr]
      congr 2
      simp only [det₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · rw [hr, hr]
      congr 2
      simp only [det₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · rw [hr, hr, ← mul_assoc, ← hmul]
      congr 2
      simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · rw [hr, hr, ← mul_assoc, ← hmul]
      congr 2
      simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  · intro hχ D r hr
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hχ
    have h1 : χ 1 = 1 := by
      have := hmul a 1
      rw [mul_one] at this
      exact (mul_eq_left₀ ha).1 this.symm
    rw [hr]
    simp [det₂, h1]
  · intro n _ _ A B
    rw [Matrix.det_mul, hmul]
  · intro r hr h
    have h1 := (h (1, 0)).map_add (0, 1) (0, -1)
    simp only [det₂, Prod.mk_add_mk] at h1
    norm_num at h1
    exact hr (add_self_eq_zero.1 h1.symm)

end Arche.Developments.TwoSquares.Claim5
