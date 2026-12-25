import Arche.Lessons.ContinuousFunctions.Uniform

set_option autoImplicit false

namespace Arche.Developments.FastestKilometre.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.cont.extreme.fastest-kilometre`: a watch that looks at the
times `0, τ, 2τ, …`, and the note on `√x`.
-/

open Set

/-- The definition of the reading: `f` is uniformly continuous on the set `D` of real numbers if for
every `ε > 0` there is one `δ > 0` that is good for all points of `D`. -/
def UniformOn (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, |y - x| < δ → |f y - f x| < ε

/-- It says the same as Mathlib's definition. -/
theorem uniformOn_iff {f : ℝ → ℝ} {D : Set ℝ} : UniformOn f D ↔ UniformContinuousOn f D := by
  rw [Metric.uniformContinuousOn_iff]
  simp only [UniformOn, Real.dist_eq]
  constructor <;> intro h ε hε <;> obtain ⟨δ, hδ, H⟩ := h ε hε <;>
    exact ⟨δ, hδ, fun x hx y hy k => by
      rw [abs_sub_comm] at k ⊢
      exact H x hx y hy k⟩

/-- A continuous function on `[a, b]` is uniformly continuous. -/
theorem uniformOn_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    UniformOn f (Icc a b) :=
  uniformOn_iff.2 (Arche.Lessons.ContinuousFunctions.Uniform.coverings hab hf)

/-- The last look before the time `t` is less than `τ` away. -/
theorem last_look {L t τ : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 L) :
    ∃ k : ℕ, k * τ ∈ Icc 0 L ∧ |t - k * τ| < τ := by
  have h0 := Nat.floor_le (div_nonneg ht.1 hτ.le)
  have h1 := Nat.lt_floor_add_one (t / τ)
  rw [le_div_iff₀ hτ] at h0
  rw [div_lt_iff₀ hτ] at h1
  refine ⟨⌊t / τ⌋₊, ⟨by positivity, h0.trans ht.2⟩, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Near `0` the function `√x` is as steep as one likes. -/
theorem sqrt_steep (M r : ℝ) (hr : 0 < r) :
    ∃ x, 0 < x ∧ x ≤ r ∧ M * |x - 0| < |√x - √0| := by
  have hK : 0 < |M| + 1 := by positivity
  have hm : 0 < min (√r) (1 / (|M| + 1)) := lt_min (Real.sqrt_pos.2 hr) (by positivity)
  set m := min (√r) (1 / (|M| + 1))
  have h1 : m ≤ √r := min_le_left _ _
  have h2 : m * (|M| + 1) ≤ 1 := (le_div_iff₀ hK).1 (min_le_right _ _)
  refine ⟨m ^ 2, by positivity, ?_, ?_⟩
  · calc m ^ 2 ≤ √r ^ 2 := by gcongr
      _ = r := Real.sq_sqrt hr.le
  · rw [Real.sqrt_sq hm.le, Real.sqrt_zero, sub_zero, sub_zero, abs_of_pos hm,
      abs_of_pos (by positivity)]
    have : M * m ^ 2 ≤ |M| * m ^ 2 := by gcongr; exact le_abs_self M
    nlinarith [mul_le_mul_of_nonneg_left h2 hm.le]

/-- The claim `m4`. The first part is stated for all sufficiently small `τ`, as the reading says it. In
the second part `δ = ε / v` is also the tolerance of the note. -/
theorem certificate :
    (∀ (L : ℝ) (s : ℝ → ℝ) (ε : ℝ), 0 < L → ContinuousOn s (Icc 0 L) → 0 < ε →
      ∃ δ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ δ →
        ∀ t ∈ Icc 0 L, ∃ k : ℕ, k * τ ∈ Icc 0 L ∧ |s t - s (k * τ)| < ε) ∧
    (∀ (L : ℝ) (s : ℝ → ℝ) (ε v : ℝ), 0 < L → 0 < ε → 0 < v →
      (∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, |s t - s t'| ≤ v * |t - t'|) →
      (∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, |t - t'| < ε / v → |s t - s t'| < ε) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ ε / v →
        ∀ t ∈ Icc 0 L, ∃ k : ℕ, k * τ ∈ Icc 0 L ∧ |s t - s (k * τ)| < ε) ∧
    UniformOn (fun x => √x) (Icc 0 1) ∧
    ¬ ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |√x - √y| ≤ M * |x - y| := by
  refine ⟨fun L s ε hL hs hε => ?_, fun L s ε v hL hε hv h => ?_,
    uniformOn_Icc zero_le_one Real.continuous_sqrt.continuousOn, fun ⟨M, h⟩ => ?_⟩
  · obtain ⟨δ, hδ, H⟩ := uniformOn_Icc hL.le hs ε hε
    refine ⟨δ, hδ, fun τ hτ le t ht => ?_⟩
    obtain ⟨k, hk, d⟩ := last_look hτ ht
    exact ⟨k, hk, H _ hk t ht (d.trans_le le)⟩
  · have near : ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L, |t - t'| < ε / v → |s t - s t'| < ε := by
      intro t ht t' ht' d
      rw [lt_div_iff₀ hv] at d
      linarith [h t ht t' ht']
    refine ⟨near, fun τ hτ le t ht => ?_⟩
    obtain ⟨k, hk, d⟩ := last_look hτ ht
    exact ⟨k, hk, near t ht _ hk (d.trans_le le)⟩
  · obtain ⟨x, x0, x1, lt⟩ := sqrt_steep M 1 one_pos
    exact lt.not_ge (h x ⟨x0.le, x1⟩ 0 ⟨le_rfl, zero_le_one⟩)

end Arche.Developments.FastestKilometre.Claim4
