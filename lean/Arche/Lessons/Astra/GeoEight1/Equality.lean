import Arche.Lessons.Astra.GeoEight1.Decay
import Arche.Lessons.Astra.GeoEight1.Poisson

open Matrix
namespace Arche.Lessons.Astra.GeoEight1.Equality
open Shared Decay
variable {n : ℕ} {A : Mat n} {f g : E n → ℝ} {C r : ℝ}

lemma dual (hA : A.det ≠ 0) : ((Aᵀ)⁻¹).det ≠ 0 := by
  rw [det_nonsing_inv, det_transpose, Ring.inverse_eq_inv']
  exact inv_ne_zero hA

lemma shift (hA : A.det ≠ 0) (hf : Continuous f) (ht : ∀ y, hat f y = (g y : ℂ))
    (df : Decay f C) (dg : Decay g C) (v : E n) :
    (∑' m, (f (pt A m + v) : ℂ)) =
    ((|A.det| : ℝ) : ℂ)⁻¹ * ∑' k, (g (pt (Aᵀ)⁻¹ k) : ℂ) * phase (pt (Aᵀ)⁻¹ k) v := by
  have hs : Summable fun k => hat f (pt (Aᵀ)⁻¹ k) := by
    simp only [ht, Complex.summable_ofReal]
    simpa using summable (dual hA) dg 0
  simpa only [ht] using Poisson.poisson hA hf (integral hf df) (major hA df) hs v

lemma zeroShift (hA : A.det ≠ 0) (hf : Continuous f) (ht : ∀ y, hat f y = (g y : ℂ))
    (df : Decay f C) (dg : Decay g C) :
    (∑' m, f (pt A m)) * |A.det| = ∑' k, g (pt (Aᵀ)⁻¹ k) := by
  have h := shift hA hf ht df dg 0
  simp only [add_zero, phase, inner_zero_right, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one, ← Complex.ofReal_tsum, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [h, mul_comm, mul_inv_cancel_left₀ (abs_ne_zero.mpr hA)]
