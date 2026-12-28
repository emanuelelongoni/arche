import Mathlib
namespace Arche.Lessons.Astra.NtOscillation2.Transfer
open MeasureTheory Set Real Filter Topology
noncomputable section

def count (x : ℝ) := (Nat.primeCounting ⌊x⌋₊ : ℝ)
def offset (x : ℝ) := ∫ u in (2:ℝ)..x, 1 / log u
def error (x : ℝ) := (count x - offset x) * log x / √x

theorem signs (hl : ∀ B : ℝ, (∃ᶠ x in atTop, B < error x) ∧
    (∃ᶠ x in atTop, error x < B)) (C : ℝ) (X : ℝ) :
    (∃ x ≥ max 2 X, C + offset x < count x) ∧
    (∃ x ≥ max 2 X, count x < C + offset x) := by
  have ht := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.const_mul C
  rw [mul_zero] at ht
  have he : ∀ᶠ x : ℝ in atTop, max 2 X ≤ x ∧ C * (log x / √x) ∈ Ioo (-1:ℝ) 1 := by
    simpa [sqrt_eq_rpow] using (eventually_ge_atTop (max 2 X)).and
      (ht.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one))
  have hp {x : ℝ} (hx : max 2 X ≤ x) : 0 < log x / √x := by
    have hx' := (le_max_left _ _).trans hx
    exact div_pos (log_pos (by linarith)) (sqrt_pos.mpr (by linarith))
  constructor
  · obtain ⟨x,h,hx,_,hu⟩ := ((hl 1).1.and_eventually he).exists
    rw [error,mul_div_assoc] at h
    exact ⟨x,hx,by linarith [(mul_lt_mul_iff_left₀ (hp hx)).mp (hu.trans h)]⟩
  · obtain ⟨x,h,hx,hl',_⟩ := ((hl (-1)).2.and_eventually he).exists
    rw [error,mul_div_assoc] at h
    exact ⟨x,hx,by linarith [(mul_lt_mul_iff_left₀ (hp hx)).mp (h.trans hl')]⟩

end
end Arche.Lessons.Astra.NtOscillation2.Transfer
