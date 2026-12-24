import Arche.Lessons.HardySpaces.Outer

/-! # No nonzero function in a Hardy space vanishes on a half circle -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.FalseBoundary
noncomputable section
open Zeros Boundary Blaschke

/-- The upper half circle. -/
def E : Set Circle := {ζ | 0 < (ζ : ℂ).im}

lemma measE : MeasurableSet E := (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- The point `-1`. -/
def u : Circle := Circle.exp π

lemma u_mul (ζ : Circle) : ((u * ζ : Circle) : ℂ) = -ζ := by simp [u]

instance : m.IsHaarMeasure where

instance : (𝓝[≠] (1 : Circle)).NeBot := by
  have t : Tendsto (fun t : ℝ => Circle.exp t) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => Circle.exp t := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht h
      have h1 := congrArg (fun ζ : Circle => (ζ : ℂ).im) h
      simp only [Circle.coe_exp, exp_ofReal_mul_I_im, Circle.coe_one, one_im] at h1
      exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' h1
  exact t.neBot

lemma real_null : m {ζ : Circle | (ζ : ℂ).im = 0} = 0 := by
  refine (Set.Finite.subset (s := {1, u}) (by simp) fun ζ h => ?_).measure_zero m
  have h1 := Circle.normSq_coe ζ
  rw [mem_ofPred_eq] at h
  rw [normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at h1
  rcases h1 with h1 | h1
  · left; ext; exact Complex.ext (by simpa using h1) (by simpa using h)
  · right; rw [mem_singleton_iff]; ext
    exact Complex.ext (by simpa [u] using h1) (by simpa [u] using h)

/-- For almost every `ζ` exactly one of the points `ζ` and `-ζ` lies in `E`. -/
lemma cover : ∀ᵐ ζ ∂m, (ζ ∈ E ↔ u * ζ ∉ E) := by
  have : ∀ᵐ ζ : Circle ∂m, (ζ : ℂ).im ≠ 0 := by
    rw [ae_iff]; simpa using real_null
  filter_upwards [this] with ζ h
  simp only [E, mem_ofPred_eq, u_mul, neg_im, not_lt]
  constructor
  · intro h1; linarith
  · intro h1; exact lt_of_le_of_ne (by linarith) h.symm

lemma rot : MeasurePreserving (fun ζ => u * ζ) m m := measurePreserving_mul_left m u

lemma half : m E = 1 / 2 := by
  have h1 : m ((fun ζ => u * ζ) ⁻¹' E) = m E := rot.measure_preimage measE.nullMeasurableSet
  have h2 : m ((fun ζ => u * ζ) ⁻¹' E) = m Eᶜ := by
    refine measure_congr ?_
    filter_upwards [cover] with ζ h
    change u * ζ ∈ E ↔ ζ ∉ E; tauto
  have h3 := measure_add_measure_compl (μ := m) measE
  rw [← h2, h1, measure_univ, ← two_mul] at h3
  rw [ENNReal.eq_div_iff two_ne_zero (by simp), h3]

variable {f : ℂ → ℂ} {fs : Circle → ℂ} {p : ℝ≥0∞}

lemma dil_neg (r : ℝ) (ζ : Circle) : f (-(r * ζ)) = dil f r (u * ζ) := by
  simp only [dil, u_mul, mul_neg]

/-- `g(z) = f(z) f(-z)` belongs to `H^(p/2)`, by the inequality of Cauchy and Schwarz. -/
lemma product (hf : MemH p f) : MemH (p / 2) fun z => f z * f (-z) := by
  have n : DifferentiableOn ℂ (fun z => f (-z)) D :=
    hf.1.comp (by fun_prop) fun z hz => by simpa [mem_D] using hz
  refine ⟨hf.1.mul n, lt_of_le_of_lt (b := hnorm p f * hnorm p f) (iSup₂_le fun r hr => ?_)
    (ENNReal.mul_lt_top hf.2 hf.2)⟩
  have c := (cont_dil hf.1.continuousOn hr).aestronglyMeasurable (μ := m)
  have : ENNReal.HolderTriple p p (p / 2) := ⟨by
    rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul, ENNReal.div_eq_inv_mul,
      mul_comm]⟩
  have H := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := m) (p := p) (q := p) (r := p / 2)
    (fun x y : ℂ => x * y) 1 (by fun_prop) c (c.comp_measurePreserving rot)
    (ae_of_all _ fun ζ => by simp)
  rw [eLpNorm_comp_measurePreserving c rot, ENNReal.coe_one, one_mul] at H
  refine le_trans (le_of_eq ?_) (H.trans (mul_le_mul' (dil_le_hnorm p f hr) (dil_le_hnorm p f hr)))
  congr 1; ext ζ
  simp only [dil, Function.comp, u_mul, mul_neg]

/-- `ana.hardy.false-boundary.witness`. For the upper half circle `E`, of measure `1/2`, and every
`0 < p ≤ ∞`, a function in `H^p` whose radial limits vanish almost everywhere on `E` is `0`. So
the claim that for every Borel set `E` with `0 < m(E) < 1` there is a function in `H^p`, not `0`,
with `f^* = 0` almost everywhere on `E`, is false for every `p`; and it fails for every set with
`m(E) > 0`. -/
theorem witness (p : ℝ≥0∞) (hp : p ≠ 0) :
    (MeasurableSet E ∧ m E = 1 / 2 ∧ ∀ f fs, MemH p f → IsBdry f fs → (∀ᵐ ζ ∂m, ζ ∈ E → fs ζ = 0) →
      ∀ z ∈ D, f z = 0) ∧
    (¬ ∀ A : Set Circle, MeasurableSet A → 0 < m A → m A < 1 →
      ∃ f fs, MemH p f ∧ (∃ z ∈ D, f z ≠ 0) ∧ IsBdry f fs ∧ ∀ᵐ ζ ∂m, ζ ∈ A → fs ζ = 0) ∧
    ∀ A : Set Circle, 0 < m A →
      ¬ ∃ f fs, MemH p f ∧ (∃ z ∈ D, f z ≠ 0) ∧ IsBdry f fs ∧ ∀ᵐ ζ ∂m, ζ ∈ A → fs ζ = 0 := by
  have key : ∀ f fs, MemH p f → IsBdry f fs → (∀ᵐ ζ ∂m, ζ ∈ E → fs ζ = 0) → ∀ z ∈ D, f z = 0 := by
    intro f fs hf bf h0
    have hg := product hf
    have bg : IsBdry (fun z => f z * f (-z)) fun ζ => fs ζ * fs (u * ζ) := by
      filter_upwards [bf, rot.quasiMeasurePreserving.ae bf] with ζ h1 h2
      refine (h1.mul h2).congr fun r => ?_
      simp only [dil, u_mul, mul_neg]
    have p2 : p / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hp, by simp⟩
    have g0 := (((Boundary.boundary (p / 2) p2).1 _ hg).2 _ bg).1.2.2 (by
      filter_upwards [cover, h0, rot.quasiMeasurePreserving.ae h0] with ζ h1 h2 h3
      by_cases h : ζ ∈ E
      · rw [h2 h, zero_mul]
      · rw [h3 (by tauto), mul_zero])
    have n : DifferentiableOn ℂ (fun z => f (-z)) D :=
      hf.1.comp (by fun_prop) fun z hz => by simpa [mem_D] using hz
    rcases (anal hf.1).eq_zero_or_eq_zero_of_mul_eq_zero (anal n) g0 connD with h | h
    · exact h
    · intro z hz
      simpa using h (-z) (by simpa [mem_D] using hz)
  refine ⟨⟨measE, half, key⟩, fun h => ?_, fun A hA ⟨f, fs, hf, nz, bf, h0⟩ => ?_⟩
  · obtain ⟨f, fs, hf, ⟨z, hz, h1⟩, bf, h0⟩ := h E measE (by rw [half]; simp) (by
      rw [half]; exact ENNReal.div_lt_of_lt_mul (by norm_num))
    exact h1 (key f fs hf bf h0 z hz)
  · have := (Outer.outer.1 p f fs hp hf nz bf).1
    refine hA.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [this, h0] with ζ h1 h2 h3
    exact h1 (h2 h3)

end
end Arche.Lessons.HardySpaces.FalseBoundary
