import Mathlib

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierSeries.Bessel

abbrev T := AddCircle (1 : ℝ)
abbrev F := C(T, ℂ)
abbrev μ : Measure T := AddCircle.haarAddCircle
abbrev L : F →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
abbrev e (n : ℤ) : F := AddCircle.fourier n
abbrev a (f : F) := AddCircle.fourierCoeff f

lemma coord (f : F) (i : ℤ) : inner ℂ (L (e i)) (L f) = a f i := by
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp [a, AddCircle.fourierCoeff, e, mul_comm]

/-- ana.fourier.bessel.proof (a). Integrate a nonconstant wave by its primitive. -/
theorem orth (i j : ℤ) : inner ℂ (L (e i)) (L (e j)) = if i = j then 1 else 0 := by
  rw [coord, a, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [one_div, inv_one, one_smul, zero_add, smul_eq_mul, e, ← AddCircle.fourier_add]
  split_ifs with h
  · subst j
    simp
  have hn : i - j ≠ 0 := sub_ne_zero.mpr h
  rw [show -i + j = -(i-j) by ring]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => AddCircle.hasDerivAt_div_mul_fourier_neg (T := 1) inferInstance hn x)
    ((by fun_prop : Continuous (fun x : ℝ => AddCircle.fourier (-(i-j)) (x : T))).intervalIntegrable 0 1)]
  simp [AddCircle.coe_period]

def poly (s : Finset ℤ) (c : ℤ → ℂ) : F := ∑ i ∈ s, c i • e i

/-- ana.fourier.bessel.proof (b). Complete the square one frequency at a time. -/
theorem squares (f : F) (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖L (f - poly s c)‖ ^ 2 = ‖L f‖ ^ 2 - ∑ i ∈ s, ‖a f i‖ ^ 2 +
      ∑ i ∈ s, ‖c i - a f i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [poly]
  | @insert i s hi ih =>
    have cross : inner ℂ (L (e i)) (L (poly s c)) = 0 := by
      simp only [poly, map_sum, map_smul, inner_sum, inner_smul_right, orth]
      exact Finset.sum_eq_zero fun j hj => by
        simp [show i ≠ j from fun h => hi (h ▸ hj)]
    have unit : ‖L (e i)‖ = 1 := by
      have h := orth i i
      rw [inner_self_eq_norm_sq_to_K, ite_eq_left rfl] at h
      have h' : ‖L (e i)‖ ^ 2 = 1 := by
        change (‖L (e i)‖ : ℂ) ^ 2 = 1 at h
        exact_mod_cast h
      nlinarith [norm_nonneg (L (e i))]
    rw [show poly (insert i s) c = c i • e i + poly s c from Finset.sum_insert hi,
      add_comm, ← sub_sub, map_sub L (f - _), map_smul, norm_sub_rev,
      norm_sub_sq (𝕜 := ℂ), inner_smul_left, norm_smul, unit, ih,
      Finset.sum_insert hi, Finset.sum_insert hi, norm_sub_sq (𝕜 := ℂ) (c i),
      RCLike.inner_apply', map_sub, inner_sub_right, coord, cross]
    simp only [sub_zero]
    ring

/-- ana.fourier.bessel.proof (b). The Fourier choice minimizes the error. -/
theorem best (f : F) (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖L (f - poly s (a f))‖ ≤ ‖L (f - poly s c)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [squares, squares]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, norm_zero, Finset.sum_const_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- ana.fourier.bessel.proof (c). The square sum is bounded and coefficients vanish. -/
theorem bessel (f : F) :
    Summable (fun i => ‖a f i‖ ^ 2) ∧ (∑' i, ‖a f i‖ ^ 2) ≤ ‖L f‖ ^ 2 ∧
      Tendsto (a f) cofinite (𝓝 0) := by
  have bound (s : Finset ℤ) : ∑ i ∈ s, ‖a f i‖ ^ 2 ≤ ‖L f‖ ^ 2 := by
    have h := squares f s (a f)
    simp [-map_sub] at h
    linarith [sq_nonneg ‖L (f - poly s (a f))‖]
  have hs := summable_of_sum_le (fun i => sq_nonneg _) bound
  refine ⟨hs, Real.tsum_le_of_sum_le (fun i => sq_nonneg _) bound, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hs.tendsto_cofinite_zero.sqrt

/-- ana.fourier.bessel.proof. All three conclusions for any finite set of modes. -/
theorem complete (f : F) :
    (∀ i j : ℤ, inner ℂ (L (e i)) (L (e j)) = if i = j then 1 else 0) ∧
    (∀ (s : Finset ℤ) (c : ℤ → ℂ),
      ‖L (f - poly s c)‖ ^ 2 = ‖L f‖ ^ 2 - ∑ i ∈ s, ‖a f i‖ ^ 2 +
        ∑ i ∈ s, ‖c i - a f i‖ ^ 2) ∧
    (∀ (s : Finset ℤ) (c : ℤ → ℂ),
      ‖L (f - poly s (a f))‖ ≤ ‖L (f - poly s c)‖) ∧
    Summable (fun i => ‖a f i‖ ^ 2) ∧ (∑' i, ‖a f i‖ ^ 2) ≤ ‖L f‖ ^ 2 ∧
      Tendsto (a f) cofinite (𝓝 0) :=
  ⟨orth, squares f, best f, bessel f⟩

end Arche.Lessons.FourierSeries.Bessel
