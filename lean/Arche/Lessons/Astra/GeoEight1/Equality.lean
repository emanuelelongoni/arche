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

theorem certificate (hA : A.det ≠ 0) (hf : Continuous f) (ht : ∀ y, hat f y = (g y : ℂ))
    (df : Decay f C) (dg : Decay g C) (_hr : 0 < r)
    (neg : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (pos : ∀ y, 0 ≤ g y) (pg : 0 < g 0)
    (sep : ∀ m : Z n, m ≠ 0 → r ≤ ‖pt A m‖) :
    0 < f 0 ∧ g 0 / f 0 ≤ |A.det| ∧
    (|A.det| = g 0 / f 0 →
      (∀ m : Z n, m ≠ 0 → f (pt A m) = 0) ∧
      (∀ k : Z n, k ≠ 0 → g (pt (Aᵀ)⁻¹ k) = 0)) := by
  let F := fun m => f (pt A m)
  let G := fun k => g (pt (Aᵀ)⁻¹ k)
  have sf : Summable F := by simpa [F] using summable hA df 0
  have sg : Summable G := by simpa [G] using summable (dual hA) dg 0
  have uf := hasSum_ite_eq (0 : Z n) (f 0)
  have lg := hasSum_ite_eq (0 : Z n) (g 0)
  have fl : F ≤ (fun m => if m = 0 then f 0 else 0) := by
    intro m
    by_cases h : m = 0
    · simp [F,h]
    simpa [h,F] using neg _ (sep m h)
  have gl : (fun k => if k = 0 then g 0 else 0) ≤ G := by
    intro k
    by_cases h : k = 0
    · simp [G,h]
    simpa [h,G] using pos (pt (Aᵀ)⁻¹ k)
  have hD := abs_pos.mpr hA
  have H : (∑' m, F m) * |A.det| = ∑' k, G k := zeroShift hA hf ht df dg
  have u := sf.tsum_le_tsum fl uf.summable
  rw [uf.tsum_eq] at u
  have l := lg.summable.tsum_le_tsum gl sg
  rw [lg.tsum_eq] at l
  have bound : g 0 ≤ f 0 * |A.det| :=
    l.trans (H.ge.trans (mul_le_mul_of_nonneg_right u hD.le))
  have pf := pos_of_mul_pos_left (pg.trans_le bound) hD.le
  refine ⟨pf, (div_le_iff₀ pf).mpr (by rwa [mul_comm]), fun e => ⟨?_,?_⟩⟩
  · intro m hm
    by_contra hn
    have lt : F m < (if m = 0 then f 0 else 0) := by
      simpa [F,hm] using lt_of_le_of_ne (neg _ (sep m hm)) hn
    have h := sf.tsum_lt_tsum fl lt uf.summable
    rw [uf.tsum_eq] at h
    linarith [mul_lt_mul_of_pos_right h hD, (eq_div_iff pf.ne').mp e]
  · intro k hk
    by_contra hn
    have lt : (if k = 0 then g 0 else 0) < G k := by
      simpa [G,hk] using lt_of_le_of_ne (pos (pt (Aᵀ)⁻¹ k)) (Ne.symm hn)
    have h := lg.summable.tsum_lt_tsum gl lt sg
    rw [lg.tsum_eq] at h
    linarith [mul_le_mul_of_nonneg_right u hD.le, (eq_div_iff pf.ne').mp e]

end Arche.Lessons.Astra.GeoEight1.Equality
