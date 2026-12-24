import Arche.Lessons.Mechanics.Global
import Arche.Lessons.Mechanics.Vectors
import Mathlib.Tactic

/-!
Hamilton's theorem: in an orbit of Kepler the velocity moves on a circle. Here `x × x'` is the
constant vector `L`, `u = x/|x|`, and `n = (L/ℓ) × u` is `u` turned by a right angle in the plane
perpendicular to `L`.
-/

open Set
open scoped RealInnerProductSpace

namespace Arche.Lessons.Mechanics.VelocityCircle

open Vectors Global

/-- `x` is a motion on `I` outside of `0` with the velocity `v`: `x'' = -μ x/|x|³`. -/
structure Motion (μ : ℝ) (I : Set ℝ) (x v : ℝ → E3) : Prop where
  nz : ∀ t ∈ I, x t ≠ 0
  dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t
  dv : ∀ t ∈ I, HasDerivWithinAt v (-(μ / ‖x t‖ ^ 3) • x t) I t

/-- The energy. -/
noncomputable def energy (μ : ℝ) (x v : E3) : ℝ := 1 / 2 * ‖v‖ ^ 2 - μ / ‖x‖

variable {μ : ℝ} {I : Set ℝ} {x v : ℝ → E3} {t₀ : ℝ}

/-- `(x × x')' = x × x'' = 0`. -/
lemma Motion.angular (h : Motion μ I x v) (hI : I.OrdConnected) :
    ∀ s ∈ I, ∀ t ∈ I, cross (x s) (v s) = cross (x t) (v t) := by
  refine constant hI fun t ht => (hasDerivWithinAt_cross (h.dx t ht) (h.dv t ht)).congr_deriv ?_
  rw [cross_self, cross_smul, cross_self, smul_zero, add_zero]

/-- The unit vector `n`, which the text writes as `n(θ)`. -/
noncomputable def normal (L y : E3) : E3 := ‖L‖⁻¹ • cross L (‖y‖⁻¹ • y)

lemma norm_normal {L y : E3} (hL : L ≠ 0) (hy : y ≠ 0) (perp : ⟪L, y⟫ = 0) :
    ‖normal L y‖ = 1 := by
  have := norm_ne_zero_iff.mpr hL
  have := norm_ne_zero_iff.mpr hy
  rw [normal, norm_smul, norm_cross (by rw [inner_smul_right, perp, mul_zero]), norm_smul,
    norm_inv, norm_inv, norm_norm, norm_norm]
  field_simp

/-- `n' = -θ'u` with `θ' = ℓ/r²`. -/
lemma deriv_normal {L : E3} {t : ℝ} {w : E3} (hL : L ≠ 0) (nz : x t ≠ 0)
    (dx : HasDerivWithinAt x w I t) (e : cross (x t) w = L) :
    HasDerivWithinAt (fun s => normal L (x s)) (-(‖L‖ / ‖x t‖ ^ 3) • x t) I t := by
  have hl := norm_ne_zero_iff.mpr hL
  have perp : ⟪L, x t⟫ = 0 := by rw [← e, real_inner_comm, inner_cross_left]
  have d := (hasDerivWithinAt_cross (hasDerivWithinAt_const t I L)
    (hasDerivWithinAt_unit nz dx)).const_smul ‖L‖⁻¹
  refine HasDerivWithinAt.congr_deriv d ?_
  have z : cross 0 (‖x t‖⁻¹ • x t) = 0 := by
    apply ext3 <;> simp [cross_zero', cross_one', cross_two']
  rw [z, zero_add, e, cross_smul, cross_cross, perp, real_inner_self_eq_norm_sq, zero_smul,
    zero_sub, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul]
  congr 2
  field_simp

/-- Step 1: `x' - (μ/ℓ) n` is constant. -/
lemma Motion.step1 (h : Motion μ I x v) (hI : I.OrdConnected) {L : E3} (hL : L ≠ 0)
    (e : ∀ t ∈ I, cross (x t) (v t) = L) : ∀ s ∈ I, ∀ t ∈ I,
      v s - (μ / ‖L‖) • normal L (x s) = v t - (μ / ‖L‖) • normal L (x t) := by
  have hl := norm_ne_zero_iff.mpr hL
  refine constant hI fun t ht => HasDerivWithinAt.congr_deriv ((h.dv t ht).sub
    ((deriv_normal hL (h.nz t ht) (h.dx t ht) (e t ht)).const_smul (μ / ‖L‖))) ?_
  rw [smul_smul, ← sub_smul]
  have : -(μ / ‖x t‖ ^ 3) - μ / ‖L‖ * -(‖L‖ / ‖x t‖ ^ 3) = 0 := by
    field_simp
    ring
  rw [this, zero_smul]

/-- The component of `x'` in the direction `n` is `ℓ/r`. -/
lemma inner_normal {L y w : E3} (hL : L ≠ 0) (e : cross y w = L) :
    ⟪w, normal L y⟫ = ‖L‖ / ‖y‖ := by
  have hl := norm_ne_zero_iff.mpr hL
  rw [normal, cross_smul, inner_smul_right, inner_smul_right, triple, e,
    real_inner_self_eq_norm_sq]
  field_simp

/-- Turning two vectors of the plane by a right angle keeps their inner product. -/
lemma turned {ν d y : E3} (hν : ‖ν‖ = 1) (hd : ⟪ν, d⟫ = 0) : ⟪cross ν d, cross ν y⟫ = ⟪d, y⟫ := by
  have hd' : ⟪d, ν⟫ = 0 := by rw [real_inner_comm, hd]
  rw [real_inner_comm, triple, cross_cross, hd', zero_smul, sub_zero, inner_smul_right,
    real_inner_self_eq_norm_sq, hν, one_pow, mul_one]

/-- geo.mechanics.velocity-circle.proof. Let `L = x × x'` at a time `t₀` and `ℓ = |L| > 0`. Then
`x × x'` is constant and the motion lies in the plane perpendicular to `L`. There are a point `c`
in this plane and a unit vector `d` in it, the direction `θ = 0`, with (a), (b) and (c). -/
theorem velocityCircle (hμ : 0 < μ) (hI : I.OrdConnected) (h : Motion μ I x v) (h0 : t₀ ∈ I)
    (hℓ : 0 < ‖cross (x t₀) (v t₀)‖) :
    let L := cross (x t₀) (v t₀)
    let ℓ := ‖L‖
    (∀ t ∈ I, cross (x t) (v t) = L ∧ ⟪L, x t⟫ = 0 ∧ ⟪L, v t⟫ = 0) ∧
    ∃ c : E3, ⟪L, c⟫ = 0 ∧
      -- (a)
      (∀ t ∈ I, ‖v t - c‖ = μ / ℓ) ∧
      let e := ‖c‖ * ℓ / μ
      -- (b)
      (∃ d : E3, ‖d‖ = 1 ∧ ⟪L, d⟫ = 0 ∧
        (∃ θ : ℝ → ℝ, ∀ t ∈ I,
          x t = ‖x t‖ • (Real.cos (θ t) • d + Real.sin (θ t) • cross (ℓ⁻¹ • L) d) ∧
          ‖x t‖ * (1 + e * Real.cos (θ t)) = ℓ ^ 2 / μ) ∧
        (e < 1 → ∃ (a : ℝ) (f : E3), ⟪L, f⟫ = 0 ∧ ‖f‖ < 2 * a ∧
          ∀ t ∈ I, ‖x t‖ + ‖x t - f‖ = 2 * a) ∧
        (e = 1 → ∀ t ∈ I, ‖x t‖ = |ℓ ^ 2 / μ - ⟪d, x t⟫|) ∧
        (1 < e → ∃ (a : ℝ) (f : E3), ⟪L, f⟫ = 0 ∧ 0 < 2 * a ∧ 2 * a < ‖f‖ ∧
          ∀ t ∈ I, ‖x t - f‖ - ‖x t‖ = 2 * a)) ∧
      -- (c)
      ∀ t ∈ I, e ^ 2 = 1 + 2 * energy μ (x t) (v t) * ℓ ^ 2 / μ ^ 2 ∧
        (‖0 - c‖ < μ / ℓ ↔ energy μ (x t) (v t) < 0) := by
  intro L ℓ
  have hL : L ≠ 0 := norm_pos_iff.mp hℓ
  have hl : ℓ ≠ 0 := hℓ.ne'
  have mom : ∀ t ∈ I, cross (x t) (v t) = L := fun t ht => h.angular hI t ht t₀ h0
  have px : ∀ t ∈ I, ⟪L, x t⟫ = 0 := fun t ht => by
    rw [← mom t ht, real_inner_comm, inner_cross_left]
  have pv : ∀ t ∈ I, ⟪L, v t⟫ = 0 := fun t ht => by
    rw [← mom t ht, real_inner_comm, inner_cross_right]
  have pn : ∀ y, ⟪L, normal L y⟫ = 0 := fun y => by
    rw [normal, inner_smul_right, inner_cross_left, mul_zero]
  let c := v t₀ - (μ / ℓ) • normal L (x t₀)
  have pc : ⟪L, c⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, pv t₀ h0, pn, mul_zero, sub_zero]
  -- Step 1
  have circle : ∀ t ∈ I, v t = (μ / ℓ) • normal L (x t) + c := fun t ht => by
    rw [← sub_eq_iff_eq_add']
    exact h.step1 hI hL mom t ht t₀ h0
  have n1 : ∀ t ∈ I, ‖normal L (x t)‖ = 1 := fun t ht => norm_normal hL (h.nz t ht) (px t ht)
  -- Step 2: `ℓ/r = μ/ℓ + ⟨c, n⟩`
  have radius : ∀ t ∈ I, ℓ / ‖x t‖ = μ / ℓ + ⟪c, normal L (x t)⟫ := fun t ht => by
    rw [← inner_normal hL (mom t ht), circle t ht, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, n1 t ht]
    ring
  refine ⟨fun t ht => ⟨mom t ht, px t ht, pv t ht⟩, c, pc, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rw [circle t ht, add_sub_cancel_right, norm_smul, n1 t ht, mul_one,
      Real.norm_of_nonneg (by positivity)]
  · let ν := ℓ⁻¹ • L
    have hν : ‖ν‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hl
    have pν : ∀ {y : E3}, ⟪L, y⟫ = 0 → ⟪ν, y⟫ = 0 := fun hy => by
      rw [real_inner_smul_left, hy, mul_zero]
    -- the direction `θ = 0`, chosen such that `c = |c| n(0)`
    obtain ⟨d, hd, pd, cd⟩ : ∃ d : E3, ‖d‖ = 1 ∧ ⟪L, d⟫ = 0 ∧ c = ‖c‖ • cross ν d := by
      by_cases hc : c = 0
      · have hx := norm_ne_zero_iff.mpr (h.nz t₀ h0)
        refine ⟨‖x t₀‖⁻¹ • x t₀, ?_, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx]
        · rw [inner_smul_right, px t₀ h0, mul_zero]
        · rw [hc, norm_zero, zero_smul]
      · have hc' := norm_ne_zero_iff.mpr hc
        refine ⟨‖c‖⁻¹ • cross c ν, ?_, ?_, ?_⟩
        · rw [norm_smul, norm_cross (by rw [real_inner_comm, pν pc]), hν, norm_inv, norm_norm,
            mul_one, inv_mul_cancel₀ hc']
        · rw [inner_smul_right, cross_smul, inner_smul_right, inner_cross_right, mul_zero, mul_zero]
        · rw [cross_smul, cross_cross, pν pc, real_inner_self_eq_norm_sq, hν, zero_smul, sub_zero,
            one_pow, one_smul, smul_smul, mul_inv_cancel₀ hc', one_smul]
    have pd' := pν pd
    -- the polar equation, with `n · c = |c| cos θ`
    have key : ∀ t ∈ I, ‖x t‖ + ‖c‖ * ℓ / μ * ⟪d, x t⟫ = ℓ ^ 2 / μ := fun t ht => by
      have hr := norm_ne_zero_iff.mpr (h.nz t ht)
      have ncx : ⟪c, normal L (x t)⟫ = ‖c‖ * ⟪d, x t⟫ / ‖x t‖ := by
        have : normal L (x t) = ‖x t‖⁻¹ • cross ν (x t) := by
          rw [normal, cross_smul, smul_cross, smul_comm]
        rw [this, inner_smul_right]
        conv_lhs => rw [cd]
        rw [real_inner_smul_left, turned hν pd']
        ring
      have := radius t ht
      rw [ncx] at this
      field_simp at this ⊢
      linear_combination -this
    have hp : 0 < ℓ ^ 2 / μ := by positivity
    refine ⟨d, hd, pd, ?_, fun e1 => ?_, fun e1 t ht => ?_, fun e1 => ?_⟩
    · have : ∀ t, ∃ θ : ℝ, t ∈ I →
          x t = ‖x t‖ • (Real.cos θ • d + Real.sin θ • cross ν d) := fun t => by
        by_cases ht : t ∈ I
        · obtain ⟨θ, hθ⟩ := polar hν hd pd' (pν (px t ht))
          exact ⟨θ, fun _ => hθ⟩
        · exact ⟨0, fun h => absurd h ht⟩
      choose θ hθ using this
      refine ⟨θ, fun t ht => ⟨hθ t ht, ?_⟩⟩
      have dx : ⟪d, x t⟫ = ‖x t‖ * Real.cos (θ t) := by
        conv_lhs => rw [hθ t ht]
        rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_cross_right, real_inner_self_eq_norm_sq, hd]
        ring
      rw [← key t ht, dx]
      ring
    · refine ⟨_, _, ?_, (ellipse hd (by positivity) hp e1 (key t₀ h0)).1,
        fun t ht => (ellipse hd (by positivity) hp e1 (key t ht)).2⟩
      rw [inner_smul_right, pd, mul_zero]
    · have := key t ht
      rw [e1, one_mul] at this
      rw [← this, add_sub_cancel_right, abs_norm]
    · refine ⟨_, _, ?_, ?_, (hyperbola hd hp e1 (key t₀ h0)).1,
        fun t ht => (hyperbola hd hp e1 (key t ht)).2⟩
      · rw [inner_smul_right, pd, mul_zero]
      · exact mul_pos two_pos (div_pos hp (by nlinarith))
  · -- Step 3
    have hr := norm_ne_zero_iff.mpr (h.nz t ht)
    have E : energy μ (x t) (v t) = 1 / 2 * ‖c‖ ^ 2 - μ ^ 2 / (2 * ℓ ^ 2) := by
      have a : μ / ‖x t‖ = μ / ℓ * (μ / ℓ + ⟪c, normal L (x t)⟫) := by
        rw [← radius t ht]
        field_simp
      have b : ‖v t‖ ^ 2 = μ ^ 2 / ℓ ^ 2 + 2 * μ / ℓ * ⟪c, normal L (x t)⟫ + ‖c‖ ^ 2 := by
        rw [circle t ht, norm_add_sq_real, norm_smul, n1 t ht, real_inner_smul_left,
          real_inner_comm, mul_one, Real.norm_eq_abs, sq_abs]
        ring
      rw [energy, a, b]
      ring
    refine ⟨?_, ?_⟩
    · rw [E]
      field_simp
      ring
    · rw [zero_sub, norm_neg, E, sub_neg, ← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
      have : μ ^ 2 / (2 * ℓ ^ 2) = 1 / 2 * (μ / ℓ) ^ 2 := by ring
      rw [this]
      constructor <;> intro h <;> linarith

end Arche.Lessons.Mechanics.VelocityCircle
