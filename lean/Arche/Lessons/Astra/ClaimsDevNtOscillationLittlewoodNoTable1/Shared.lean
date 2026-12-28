import Mathlib
import Arche.Lessons.ExplicitFormula.Zeros
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
open Filter MeasureTheory Complex TauCeti TauCeti.LFunctions
open Arche.Lessons.ExplicitFormula Arche.Lessons.ExplicitFormula.Zeros
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Shared

def upper (T : ℝ) := (box T).filter fun z => 0 < z.im

def S (T v : ℝ) := ∑ z ∈ upper T, (ord z : ℝ) *
    (2 / ‖z‖ * Real.cos (z.im * v - z.arg))

lemma mult {z : ℂ} : zetaZeroMult z ≠ 0 ↔ z ∈ strip := by
  rw [zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero]
  exact ⟨fun h => ⟨(zetaEntireCompletion_eq_zero_iff.mp h).1,
    re_mem_Ioo_of_zetaEntireCompletion_eq_zero h⟩,
    fun h => zetaEntireCompletion_eq_zero_iff.mpr ⟨h.1,h.2.1⟩⟩

lemma nz {z : ℂ} (h : z ∈ strip) : z ≠ 0 := by
  intro e
  have := h.2.1
  simp [e] at this

lemma order {z : ℂ} (h : z ∈ strip) : ord z = zetaZeroMult z :=
  (zetaZeroMult_eq_analyticOrderNatAt_riemannZeta (Gammaℝ_ne_zero_of_re_pos h.2.1)).symm

lemma flipMem {z : ℂ} {T : ℝ} (h : z ∈ box T) : conj z ∈ box T := by
  obtain ⟨hz,ht⟩ := memBox.mp h
  exact memBox.mpr ⟨mult.mp (by rw [zetaZeroMult_conj]; exact mult.mpr hz), by simpa⟩

lemma pair (T : ℝ) (f : ℂ → ℂ) (hf : ∀ z, f (conj z) = conj (f z)) :
    (∑ z ∈ box T, (ord z : ℂ) * f z) =
      ((∑ z ∈ upper T, (ord z : ℝ) * (2 * (f z).re) : ℝ) : ℂ) := by
  classical
  let g (z : ℂ) := (ord z : ℂ) * f z
  have e : ∑ z ∈ (box T).filter (fun z => ¬ 0 < z.im), g z =
      ∑ z ∈ upper T, g (conj z) := by
    symm
    refine Finset.sum_bij' (fun z _ => conj z) (fun z _ => conj z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨flipMem a, by simp; linarith⟩
    · intro z hz
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hz
      have c : z.im ≠ 0 := fun d => zetaEntireCompletion_ne_zero_of_im_eq_zero d
        (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mp (mult.mpr (memBox.mp a).1))
      exact Finset.mem_filter.mpr ⟨flipMem a, by simp; exact lt_of_le_of_ne (not_lt.mp b) c⟩
    · simp
    · simp
    · intros; rfl
  change ∑ z ∈ box T, g z = _
  rw [← Finset.sum_filter_add_sum_filter_not (s := box T) (p := fun z => 0 < z.im) g, e]
  change (∑ z ∈ upper T, g z) + _ = _
  rw [← Finset.sum_add_distrib, ofReal_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have a := (Finset.mem_filter.mp hz).1
  simp only [g, hf, order (memBox.mp a).1, order (memBox.mp (flipMem a)).1,
    zetaZeroMult_conj, ofReal_mul, ofReal_natCast, ofReal_ofNat, ← mul_add, add_conj]

def phase (v : ℝ) (z : ℂ) : ℂ := exp ((↑(z.im * v) : ℂ) * I) / z

lemma phaseConj (v : ℝ) (z : ℂ) : phase v (conj z) = conj (phase v z) := by
  simp [phase, ← Complex.exp_conj]

lemma phaseRe (v : ℝ) (z : ℂ) :
    2 * (phase v z).re = 2 / ‖z‖ * Real.cos (z.im * v - z.arg) := by
  by_cases h : z = 0
  · simp [h, phase]
  unfold phase
  rw [div_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub,
    cos_arg h, sin_arg, normSq_eq_norm_sq]
  field_simp


lemma series (T v : ℝ) :
    (∑ z ∈ box T, (ord z : ℂ) * phase v z) = S T v := by
  rw [pair T _ (phaseConj v)]
  simp only [phaseRe, S]

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Shared
