import Arche.Lessons.Mechanics.Rigid
import Mathlib.Tactic

/-!
The rotation of a rigid body about its first and its third axis is stable: near these axes the
two conserved quantities hold the motion fast.
-/

open Set

namespace Arche.Lessons.Mechanics.RigidStability

open Vectors Global Rigid

/-- The vector with the component `m` on the axis `k`. -/
noncomputable def onAxis (k : Fin 3) (m : ℝ) : E3 := EuclideanSpace.single k m

variable {T : Set ℝ} {M : ℝ → E3}

/-- The argument for both axes. If `F = αX² + βY²` with `α, β > 0` and `X² + Y² + Z²` are constant,
the point `(X, Y, Z)` stays near `(0, 0, m)`. The number `δ` depends only on `α, β, m, ε`. -/
lemma hold_fast {α β m ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : m ≠ 0) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : Set ℝ) (X Y Z : ℝ → ℝ), T.OrdConnected → 0 ∈ T → ContinuousOn Z T →
      (∀ t ∈ T, α * X t ^ 2 + β * Y t ^ 2 = α * X 0 ^ 2 + β * Y 0 ^ 2) →
      (∀ t ∈ T, X t ^ 2 + Y t ^ 2 + Z t ^ 2 = X 0 ^ 2 + Y 0 ^ 2 + Z 0 ^ 2) →
      X 0 ^ 2 + Y 0 ^ 2 + (Z 0 - m) ^ 2 < δ ^ 2 →
      ∀ t ∈ T, X t ^ 2 + Y t ^ 2 + (Z t - m) ^ 2 < ε ^ 2 := by
  let η := min α β
  have hη : 0 < η := lt_min hα hβ
  let C := (α + β) / η
  have hC : 0 < C := by positivity
  have hm' : 0 < |m| := abs_pos.mpr hm
  let D := 2 * |m| + 1 + C
  have hD : 0 < D := by positivity
  obtain ⟨δ, hδ, small⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ |m| ∧ δ * D ≤ m ^ 2 / 2 ∧
      δ * D ≤ |m| * ε / 2 ∧ δ * C ≤ ε ^ 2 / 2 := by
    have hm2 : 0 < m ^ 2 := by positivity
    refine ⟨min 1 (min |m| (min (m ^ 2 / 2 / D) (min (|m| * ε / 2 / D) (ε ^ 2 / 2 / C)))),
      by positivity, min_le_left _ _, ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ hD]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← le_div_iff₀ hD]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · rw [← le_div_iff₀ hC]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
  obtain ⟨s1, s2, s3, s4, s5⟩ := small
  refine ⟨δ, hδ, fun T X Y Z hT h0 cZ hF hN near => ?_⟩
  have z0 : |Z 0 - m| < δ := by
    refine abs_lt_of_sq_lt_sq ?_ hδ.le
    nlinarith [sq_nonneg (X 0), sq_nonneg (Y 0)]
  have xy0 : X 0 ^ 2 + Y 0 ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg (Z 0 - m)]
  -- `F` is small, so `X² + Y²` is small for all `t`
  have xy : ∀ t ∈ T, X t ^ 2 + Y t ^ 2 ≤ C * δ := by
    intro t ht
    have h1 : η * (X t ^ 2 + Y t ^ 2) ≤ α * X t ^ 2 + β * Y t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left α β) (sq_nonneg (X t)),
        mul_le_mul_of_nonneg_right (min_le_right α β) (sq_nonneg (Y t))]
    have h2 : α * X 0 ^ 2 + β * Y 0 ^ 2 ≤ (α + β) * (X 0 ^ 2 + Y 0 ^ 2) := by
      nlinarith [mul_nonneg hα.le (sq_nonneg (Y 0)), mul_nonneg hβ.le (sq_nonneg (X 0))]
    have h3 : (α + β) * (X 0 ^ 2 + Y 0 ^ 2) ≤ (α + β) * δ := by
      gcongr
      nlinarith
    rw [show C * δ = (α + β) * δ / η by ring, le_div_iff₀ hη]
    linarith [hF t ht]
  -- `Z²` stays near `m²`
  have zz : ∀ t ∈ T, |Z t ^ 2 - m ^ 2| ≤ δ * D := by
    intro t ht
    have a : |Z 0 ^ 2 - m ^ 2| ≤ δ * (2 * |m| + 1) := by
      rw [show Z 0 ^ 2 - m ^ 2 = (Z 0 - m) * ((Z 0 - m) + 2 * m) by ring, abs_mul]
      have : |(Z 0 - m) + 2 * m| ≤ 2 * |m| + 1 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]
        linarith
      exact mul_le_mul z0.le this (abs_nonneg _) hδ.le
    have b : |(X 0 ^ 2 + Y 0 ^ 2) - (X t ^ 2 + Y t ^ 2)| ≤ δ * C := by
      have h1 : 1 ≤ C := by
        rw [le_div_iff₀ hη, one_mul]
        linarith [min_le_left α β]
      have h2 := xy t ht
      have h3 : X 0 ^ 2 + Y 0 ^ 2 ≤ C * δ := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (X 0), sq_nonneg (Y 0), sq_nonneg (X t), sq_nonneg (Y t)]
    have e : Z t ^ 2 - m ^ 2 =
        (Z 0 ^ 2 - m ^ 2) + ((X 0 ^ 2 + Y 0 ^ 2) - (X t ^ 2 + Y t ^ 2)) := by
      linear_combination hN t ht
    rw [e]
    refine (abs_add_le _ _).trans ?_
    simp only [D]
    linarith
  -- so `Z` never vanishes and keeps its sign, which is the sign of `m`
  have sign : ∀ t ∈ T, 0 < m * Z t := by
    refine keeps_sign hT (cZ.const_mul m) (fun t ht e => ?_) h0 ?_
    · have z : Z t = 0 := (mul_eq_zero.mp e).resolve_left hm
      have := zz t ht
      rw [z, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg m)] at this
      have : 0 < m ^ 2 := by positivity
      linarith
    · have h1 : m * Z 0 = m ^ 2 + m * (Z 0 - m) := by ring
      have h2 : |m * (Z 0 - m)| < m ^ 2 := by
        rw [abs_mul, ← sq_abs m, sq]
        exact mul_lt_mul_of_pos_left (z0.trans_le s2) hm'
      rw [h1]
      linarith [(abs_lt.mp h2).1]
  intro t ht
  have hz : m ^ 2 * (Z t - m) ^ 2 ≤ m ^ 2 * (ε ^ 2 / 4) := by
    have h1 : m ^ 2 * (Z t - m) ^ 2 ≤ (Z t ^ 2 - m ^ 2) ^ 2 := by
      rw [show (Z t ^ 2 - m ^ 2) ^ 2 = (Z t + m) ^ 2 * (Z t - m) ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [sign t ht, sq_nonneg (Z t)]
    have h2 : (Z t ^ 2 - m ^ 2) ^ 2 ≤ (|m| * ε / 2) ^ 2 := by
      rw [← sq_abs (Z t ^ 2 - m ^ 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((zz t ht).trans s4) 2
    have h3 : (|m| * ε / 2) ^ 2 = m ^ 2 * (ε ^ 2 / 4) := by
      rw [div_pow, mul_pow, sq_abs]
      ring
    linarith
  have hz' := le_of_mul_le_mul_left hz (by positivity)
  have := xy t ht
  have : 0 < ε ^ 2 := by positivity
  nlinarith

/-- Part (b). The point `P` is `(m, 0, 0)` or `(0, 0, m)`, and the solution lives on any interval
that contains `0`. -/
theorem stable {I : Fin 3 → ℝ} (h : Moments I) {m : ℝ} (hm : m ≠ 0) {k : Fin 3}
    (hk : k = 0 ∨ k = 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : Set ℝ) (M : ℝ → E3), T.OrdConnected → 0 ∈ T → Solves I T M →
      ‖M 0 - onAxis k m‖ < δ → ∀ t ∈ T, ‖M t - onAxis k m‖ < ε := by
  obtain ⟨a, b, c⟩ := h.diff
  have cont : ∀ {T : Set ℝ} {M : ℝ → E3}, Solves I T M → ∀ i, ContinuousOn (fun t => M t i) T :=
    fun hM i t ht => (hasDerivWithinAt_coord.mp (hM t ht) i).continuousWithinAt
  rcases hk with rfl | rfl
  · -- `F = |M|²/(2I₁) - E`
    obtain ⟨δ, hδ, H⟩ := hold_fast (α := 1 / 2 * (1 / I 0 - 1 / I 1))
      (β := 1 / 2 * (1 / I 0 - 1 / I 2)) (by positivity) (by positivity) hm hε
    refine ⟨δ, hδ, fun T M hT h0 hM near t ht => ?_⟩
    have dist : ∀ s, ‖M s - onAxis 0 m‖ ^ 2 = M s 1 ^ 2 + M s 2 ^ 2 + (M s 0 - m) ^ 2 := by
      intro s
      rw [norm_sq]
      simp [onAxis]
      ring
    have N := fun t ht => norm_const (σ := 1) hT (fun s hs => by simpa using hM s hs) t ht 0 h0
    have E := fun t ht => energy_const hT hM t ht 0 h0
    simp only [norm_sq] at N
    simp only [energy, Fin.sum_univ_three] at E
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [dist]
    refine H T (fun s => M s 1) (fun s => M s 2) (fun s => M s 0) hT h0 (cont hM 0)
      (fun t ht => ?_) (fun t ht => by linarith [N t ht]) ?_ t ht
    · linear_combination 1 / (2 * I 0) * N t ht - E t ht
    · rw [← dist]
      exact pow_lt_pow_left₀ near (norm_nonneg _) two_ne_zero
  · -- `F = E - |M|²/(2I₃)`
    obtain ⟨δ, hδ, H⟩ := hold_fast (α := 1 / 2 * (1 / I 0 - 1 / I 2))
      (β := 1 / 2 * (1 / I 1 - 1 / I 2)) (by positivity) (by positivity) hm hε
    refine ⟨δ, hδ, fun T M hT h0 hM near t ht => ?_⟩
    have dist : ∀ s, ‖M s - onAxis 2 m‖ ^ 2 = M s 0 ^ 2 + M s 1 ^ 2 + (M s 2 - m) ^ 2 := by
      intro s
      rw [norm_sq]
      simp [onAxis]
    have N := fun t ht => norm_const (σ := 1) hT (fun s hs => by simpa using hM s hs) t ht 0 h0
    have E := fun t ht => energy_const hT hM t ht 0 h0
    simp only [norm_sq] at N
    simp only [energy, Fin.sum_univ_three] at E
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [dist]
    refine H T (fun s => M s 0) (fun s => M s 1) (fun s => M s 2) hT h0 (cont hM 2)
      (fun t ht => ?_) N ?_ t ht
    · linear_combination E t ht - 1 / (2 * I 2) * N t ht
    · rw [← dist]
      exact pow_lt_pow_left₀ near (norm_nonneg _) two_ne_zero

end Arche.Lessons.Mechanics.RigidStability
