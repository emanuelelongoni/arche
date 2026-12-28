import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare3.Rays

open Filter Topology Complex
open scoped ComplexConjugate

noncomputable def value (u : ℂ) (t : ℝ) := exp (1 / (t * u))

lemma split_exp (u : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    value u t = (Real.exp (u.re / t) : ℂ) * exp ((↑(-u.im / t) : ℂ) * I) := by
  have h : 1 / ((t : ℂ) * u) = conj u / t := by
    rw [one_div, mul_inv_rev, inv_eq_conj hu, div_eq_mul_inv]
  rw [value, h, ofReal_exp, ← exp_add]
  apply congrArg Complex.exp
  apply Complex.ext <;> simp

lemma modulus (u : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    ‖value u t‖ = Real.exp (u.re / t) := by
  rw [split_exp u hu, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma right (u : ℂ) (hu : ‖u‖ = 1) (h : 0 < u.re) :
    Tendsto (fun t => ‖value u t‖) (𝓝[>] 0) atTop := by
  simp_rw [modulus u hu, div_eq_mul_inv]
  exact Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop h)

lemma left (u : ℂ) (hu : ‖u‖ = 1) (h : u.re < 0) :
    Tendsto (value u) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [modulus u hu, div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg h)

section
open Filter Topology Real

private lemma positive_phase (b : ℝ) (hb : 0 < b) (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ᶠ t : ℝ in 𝓝[>] 0, Complex.exp ((↑(b / t) : ℂ) * Complex.I) = v := by
  have ha : Complex.exp (v.arg * Complex.I) = v := by
    simpa [hv] using Complex.norm_mul_exp_arg_mul_I v
  intro h
  obtain ⟨ε, hε, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt ((b / ε - v.arg) / (2 * π))
  let y := v.arg + n * (2 * π)
  have hy : b / ε < y := by
    dsimp [y]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn]
  have hy0 : 0 < y := (div_pos hb hε).trans hy
  have ht : b / y < ε := by
    rw [div_lt_iff₀ hy0, mul_comm]
    exact (div_lt_iff₀ hε).mp hy
  apply he (show b / y ∈ Set.Ioo 0 ε from ⟨div_pos hb hy0, ht⟩)
  rw [div_div_cancel₀ hb.ne']
  dsimp [y]
  push_cast
  rw [add_mul, mul_assoc (n : ℂ), Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, ha]

lemma phase (b : ℝ) (hb : b ≠ 0) (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ᶠ t : ℝ in 𝓝[>] 0, Complex.exp ((↑(b / t) : ℂ) * Complex.I) = v := by
  rcases hb.lt_or_gt with h|h
  · refine (positive_phase (-b) (neg_pos.mpr h) v⁻¹ (by simp [hv])).mono ?_
    intro t ht
    simpa [neg_div, neg_mul, Complex.exp_neg] using ht
  · exact positive_phase b h v hv


end

open Filter Topology

theorem trig :
    Tendsto (fun z : ℂ => Complex.sin z / z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z : ℂ => ‖Complex.cos z / z^3‖) (𝓝[≠] 0) atTop := by
  refine ⟨Complex.tendsto_sin_div_nhdsNE_zero, ?_⟩
  have h : Tendsto (fun z : ℂ => z^3) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ht.pow 3
    · filter_upwards [self_mem_nhdsWithin] with z hz using pow_ne_zero 3 hz
  simp only [div_eq_mul_inv, norm_mul, norm_inv]
  exact Complex.continuous_cos.continuousWithinAt.norm.pos_mul_atTop (by simp)
    (tendsto_norm_nhdsNE_zero.comp h).inv_tendsto_nhdsGT_zero


lemma directions (u : ℂ) (hu : ‖u‖ = 1) (hi : u.im ≠ 0)
    (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ᶠ t in 𝓝[>] 0, value u t = (‖value u t‖ : ℂ) * v := by
  refine (phase (-u.im) (neg_ne_zero.mpr hi) v hv).mono ?_
  intro t ht
  rw [modulus u hu, split_exp u hu, ht]

theorem certificate :
    (∀ u : ℂ, ‖u‖ = 1 →
      (0 < u.re → Tendsto (fun t => ‖value u t‖) (𝓝[>] 0) atTop) ∧
      (u.re < 0 → Tendsto (value u) (𝓝[>] 0) (𝓝 0)) ∧
      (u.re = 0 → (∀ t : ℝ, 0 < t → ‖value u t‖ = 1) ∧
        ¬ ∃ z, Tendsto (value u) (𝓝[>] 0) (𝓝 z)) ∧
      (0 < u.re → u ≠ 1 → ∀ v : ℂ, ‖v‖ = 1 →
        ∃ᶠ t in 𝓝[>] 0, value u t = (‖value u t‖ : ℂ) * v)) ∧
    Tendsto (fun z : ℂ => Complex.sin z / z) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z : ℂ => ‖Complex.cos z / z^3‖) (𝓝[≠] 0) atTop := by
  refine ⟨?_, trig⟩
  intro u hu
  have hsq := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hsq
  refine ⟨right u hu, left u hu, ?_, ?_⟩
  · intro h
    have hi : u.im ≠ 0 := by intro he; simp [h, he] at hsq
    have hm (t) : ‖value u t‖ = 1 := by simp [modulus u hu, h]
    refine ⟨fun t _ => hm t, ?_⟩
    rintro ⟨z, hz⟩
    have unique (v : ℂ) (hv : ‖v‖ = 1) : z = v := by
      by_contra hne
      apply directions u hu hi v hv
      simpa [hm] using hz.eventually_ne hne
    exact (by norm_num : (1 : ℂ) ≠ -1) ((unique 1 (by simp)).symm.trans (unique (-1) (by simp)))
  · intro h hne
    apply directions u hu
    intro he
    apply hne
    apply Complex.ext
    · simp only [one_re]
      nlinarith
    · exact he

end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare3.Rays
