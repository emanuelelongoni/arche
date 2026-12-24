import Arche.Lessons.HardySpaces.PickSchur

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Arche.Lessons.HardySpaces.TwoPoints

open Arche.Lessons.HardySpaces (D mem_D)
open Arche.Lessons.HardySpaces.PickMatrix

variable {a b : ℂ}

private lemma pos (ha : ‖a‖ < 1) : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]

private lemma ne (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 - conj a * b ≠ 0 := by
  intro h
  have e : ‖conj a * b‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, norm_conj] at e
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- `|1 - āb|² - |a - b|² = (1 - |a|²)(1 - |b|²)`. -/
lemma identity (a b : ℂ) :
    ‖1 - conj a * b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
    conj_re, conj_im]
  ring

private lemma side (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖(a - b) / (1 - conj a * b)‖ ^ 2 =
    1 - (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖1 - conj a * b‖ ^ 2 := by
  have h : ‖1 - conj a * b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ne ha hb))
  rw [norm_div, div_pow, ← identity, eq_sub_iff_add_eq, ← add_div, add_sub_cancel, div_self h]

/-- A hermitian matrix of size two with a positive first entry. -/
lemma psd_two {M : Fin 2 → Fin 2 → ℂ} {p q : ℝ} (hp : 0 < p) (h0 : M 0 0 = p) (h1 : M 1 1 = q)
    (h : M 1 0 = conj (M 0 1)) : Psd M ↔ ‖M 0 1‖ ^ 2 ≤ p * q := by
  constructor
  · intro H
    have := entries H 0 1
    rw [h0, h1, mul_conj'] at this
    exact_mod_cast this
  · intro H c
    have e : ∑ i, ∑ j, M i j * c i * conj (c j) =
        ((p⁻¹ * (‖p * c 0 + conj (M 0 1) * c 1‖ ^ 2 + (p * q - ‖M 0 1‖ ^ 2) * ‖c 1‖ ^ 2) : ℝ) : ℂ) := by
      have p0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
      push_cast
      rw [← mul_conj', ← mul_conj', ← mul_conj', eq_inv_mul_iff_mul_eq₀ p0]
      simp only [Fin.sum_univ_two, h0, h1, h, map_add, map_mul, conj_conj, conj_ofReal]
      ring
    rw [e, zero_le_real]
    have := sub_nonneg.mpr H
    positivity

lemma partA {z₁ z₂ w₁ w₂ : ℂ} (hz : z₁ ≠ z₂) (h1 : z₁ ∈ D) (h2 : z₂ ∈ D) (k1 : w₁ ∈ D)
    (k2 : w₂ ∈ D) :
    (∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ x ∈ D, ‖f x‖ ≤ 1) ∧ f z₁ = w₁ ∧ f z₂ = w₂) ↔
      ‖(w₁ - w₂) / (1 - conj w₁ * w₂)‖ ≤ ‖(z₁ - z₂) / (1 - conj z₁ * z₂)‖ := by
  have P := PickSchur.pick one_le_two ![z₁,z₂] ![w₁,w₂] (by simp [Fin.forall_fin_two, h1, h2])
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hz, hz.symm])
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at P
  rw [P]
  change Psd (Q ![z₁,z₂] ![w₁,w₂]) ↔ _
  rw [mem_D] at h1 h2 k1 k2
  have p1 := pos h1
  have p2 := pos h2
  have q1 := pos k1
  have q2 := pos k2
  have Z : 0 < ‖1 - conj z₁ * z₂‖ ^ 2 := pow_pos (norm_pos_iff.mpr (ne h1 h2)) 2
  have W : 0 < ‖1 - conj w₁ * w₂‖ ^ 2 := pow_pos (norm_pos_iff.mpr (ne k1 k2)) 2
  have swap (a b : ℂ) : ‖1 - a * conj b‖ = ‖1 - conj a * b‖ := by
    rw [← norm_conj]; simp
  rw [psd_two (p := (1 - ‖w₁‖ ^ 2) / (1 - ‖z₁‖ ^ 2)) (q := (1 - ‖w₂‖ ^ 2) / (1 - ‖z₂‖ ^ 2))
    (div_pos q1 p1) (by simp [Q, mul_conj']) (by simp [Q, mul_conj'])
    (by simp [Q, mul_comm]), ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    side k1 k2, side h1 h2, sub_le_sub_iff_left, div_mul_div_comm]
  have e : ‖Q ![z₁,z₂] ![w₁,w₂] 0 1‖ ^ 2 = ‖1 - conj w₁ * w₂‖ ^ 2 / ‖1 - conj z₁ * z₂‖ ^ 2 := by
    simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, div_pow, swap]
  rw [e, div_le_div_iff₀ Z (mul_pos p1 p2), div_le_div_iff₀ Z W, mul_comm (‖1 - conj w₁ * w₂‖ ^ 2)]

lemma partB (t : ℝ) : (∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ x ∈ D, ‖f x‖ ≤ 1) ∧
    f 0 = 1 / 2 ∧ f (1 / 2) = t) ↔ 0 ≤ t ∧ t ≤ 4 / 5 := by
  have h0 : (0 : ℂ) ∈ D := mem_D.mpr (by simp)
  have h2 : (1 / 2 : ℂ) ∈ D := mem_D.mpr (by norm_num)
  have crit (ht : |t| < 1) : ‖((1 / 2 : ℂ) - t) / (1 - conj (1 / 2 : ℂ) * t)‖ ≤
      ‖((0 : ℂ) - 1 / 2) / (1 - conj 0 * (1 / 2))‖ ↔ 0 ≤ t ∧ t ≤ 4 / 5 := by
    have e1 : ((1 / 2 : ℂ) - t) / (1 - conj (1 / 2 : ℂ) * t) =
        (((1 / 2 - t) / (1 - t / 2) : ℝ) : ℂ) := by
      have : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
      rw [this]; push_cast; ring
    have e2 : ‖((0 : ℂ) - 1 / 2) / (1 - conj 0 * (1 / 2))‖ = 1 / 2 := by norm_num
    obtain ⟨l,u⟩ := abs_lt.mp ht
    have d : 0 < 1 - t / 2 := by linarith
    rw [e1, e2, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos d, div_le_iff₀ d, abs_le]
    constructor
    · rintro ⟨x,y⟩; constructor <;> linarith
    · rintro ⟨x,y⟩; constructor <;> linarith
  constructor
  · rintro ⟨f,df,b,v0,v2⟩
    have lt : |t| < 1 := by
      rcases PickSchur.strict df b with ⟨c,hc⟩ | s
      · have e : (t : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
          rw [← v2, hc h2, ← hc h0, v0]; norm_num
        rw [ofReal_inj.mp e]; norm_num [abs_lt]
      · have := s _ h2
        rwa [v2, norm_real, Real.norm_eq_abs] at this
    exact (crit lt).mp ((partA (by norm_num) h0 h2 h2 (mem_D.mpr (by simpa using lt))).mp
      ⟨f,df,b,v0,v2⟩)
  · intro h
    have lt : |t| < 1 := by rw [abs_of_nonneg h.1]; linarith
    exact (partA (by norm_num) h0 h2 h2 (mem_D.mpr (by simpa using lt))).mpr ((crit lt).mpr h)

/-- x.ana.hardy.two-points.solution -/
theorem twoPoints :
    (∀ z₁ z₂ w₁ w₂ : ℂ, z₁ ≠ z₂ → z₁ ∈ D → z₂ ∈ D → w₁ ∈ D → w₂ ∈ D →
      ((∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ x ∈ D, ‖f x‖ ≤ 1) ∧ f z₁ = w₁ ∧ f z₂ = w₂) ↔
        ‖(w₁ - w₂) / (1 - conj w₁ * w₂)‖ ≤ ‖(z₁ - z₂) / (1 - conj z₁ * z₂)‖)) ∧
    {t : ℝ | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ (∀ x ∈ D, ‖f x‖ ≤ 1) ∧
      f 0 = 1 / 2 ∧ f (1 / 2) = t} = Set.Icc 0 (4 / 5) :=
  ⟨fun _ _ _ _ hz h1 h2 k1 k2 => partA hz h1 h2 k1 k2, Set.ext partB⟩

end Arche.Lessons.HardySpaces.TwoPoints
