import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Total
open MeasureTheory Set Real Filter Topology
noncomputable section

open intervalIntegral

def S (f : ℝ → ℝ) (y : ℝ) :=
  if y ≤ 0 then y else if 1 ≤ y then ∫ x in (0:ℝ)..1, f x else ∫ x in (0:ℝ)..y, f x

def H (f : ℝ → ℝ) (x t y : ℝ) := (x-y)^2/(2*t) + S f y

lemma initialSegment (f : ℝ → ℝ) (hf : AntitoneOn f (Icc 0 1))
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    y*(∫ x in (0:ℝ)..1, f x) ≤ ∫ x in (0:ℝ)..y, f x := by
  have i : IntervalIntegrable f volume 0 y :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hy.1]; exact hf.mono (Icc_subset_Icc le_rfl hy.2))
  have j : IntervalIntegrable f volume y 1 :=
    AntitoneOn.intervalIntegrable (by rw [uIcc_of_le hy.2]; exact hf.mono (Icc_subset_Icc hy.1 le_rfl))
  have a := integral_mono_on hy.1 (intervalIntegrable_const (c := f y)) i
    (fun x hx => hf ⟨hx.1,hx.2.trans hy.2⟩ hy hx.2)
  have b := integral_mono_on hy.2 j (intervalIntegrable_const (c := f y))
    (fun x hx => hf hy ⟨hy.1.trans hx.1,hx.2⟩ hx.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at a b
  rw [← integral_add_adjacent_intervals i j]
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hy.2),
    mul_le_mul_of_nonneg_left b hy.1]

lemma middle {M t y : ℝ} (ht : 2 ≤ t) (hm : 0 ≤ M) (hy : 0 ≤ y) :
    M ≤ (M+t/2-y)^2/(2*t) + y*M := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith : 0 < 2*t)]
  linarith [sq_nonneg (M-(t/2-y)),mul_nonneg (mul_nonneg hm hy)
    (show 0 ≤ t-2 by linarith)]

theorem certificate (f : ℝ → ℝ) (hf : AntitoneOn f (Icc 0 1))
    (hb : MapsTo f (Icc 0 1) (Icc 0 1)) (x t : ℝ) (ht : 2 ≤ t) :
    let M := ∫ y in (0:ℝ)..1, f y
    (x < M + t/2 → ∀ y ≠ x-t, H f x t (x-t) < H f x t y) ∧
    (M + t/2 < x → ∀ y ≠ x, H f x t x < H f x t y) := by
  intro M
  have ti : 0 < 2*t := by linarith
  have int := AntitoneOn.intervalIntegrable (μ := volume)
    (show AntitoneOn f (uIcc 0 1) by rw [uIcc_of_le zero_le_one]; exact hf)
  have lo : 0 ≤ M := by
    simpa [M] using integral_mono_on (show (0:ℝ) ≤ 1 by norm_num) (intervalIntegrable_const (c := (0:ℝ))) int
      (fun y hy => (hb hy).1)
  have hi : M ≤ 1 := by
    simpa [M] using integral_mono_on (show (0:ℝ) ≤ 1 by norm_num) int (intervalIntegrable_const (c := (1:ℝ)))
      (fun y hy => (hb hy).2)
  let z := M+t/2
  have mid (y : ℝ) : M ≤ H f z t y := by
    unfold H S
    split
    · rw [← sub_le_iff_le_add, le_div_iff₀ ti]
      unfold z
      linarith [sq_nonneg (M-t/2-y)]
    · split
      · exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) ti.le)
      · exact (middle ht lo (show 0 ≤ y by linarith)).trans
          (add_le_add le_rfl (initialSegment f hf y ⟨by linarith,by linarith⟩))
  constructor
  · intro hx y ne
    have e : H f x t (x-t) = x-t/2 := by
      rw [H,S,ite_eq_left (show x-t ≤ 0 by linarith)]
      field_simp
      ring
    rw [e,H,← sub_lt_iff_lt_add,lt_div_iff₀ ti]
    by_cases a : y ≤ 0
    · rw [S,ite_eq_left a]
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    have b := mid y
    rw [H,← sub_le_iff_le_add,le_div_iff₀ ti] at b
    change x < z at hx
    have w := mul_pos (sub_pos.mpr hx) (show 0 < z-x+2*(y+t-z) by unfold z at hx ⊢; linarith)
    unfold z at w b
    linarith
  · intro hx y ne
    have e : H f x t x = M := by
      rw [H,S,ite_eq_right (show ¬x ≤ 0 by linarith),ite_eq_left (show 1 ≤ x by linarith)]
      simp [M]
    rw [e,H,← sub_lt_iff_lt_add, lt_div_iff₀ ti]
    by_cases a : 1 ≤ y
    · have sy : S f y = M := by rw [S,ite_eq_right (by linarith),ite_eq_left a]
      rw [sy,sub_self,zero_mul]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm)
    have b := mid y
    rw [H,← sub_le_iff_le_add,le_div_iff₀ ti] at b
    have w := mul_pos (sub_pos.mpr hx) (show 0 < x+z-2*y by unfold z; linarith)
    unfold z at b w
    linarith

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Total
