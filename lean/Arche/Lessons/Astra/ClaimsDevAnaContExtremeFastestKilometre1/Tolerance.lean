import Arche.Developments.FastestKilometre.Claim3
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaContExtremeFastestKilometre1.Tolerance

open Set

def Good (f : ℝ → ℝ) (D : Set ℝ) (e d : ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, |x - y| < d → |f x - f y| < e

variable {e d : ℝ}

private theorem ordered {f : ℝ → ℝ}
    (bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, y ≤ x → x - y < d →
      |f x - f y| < e) : Good f (Icc 0 1) e d := by
  intro x hx y hy h
  rcases le_total y x with h' | h'
  · exact bound x hx y hy h' ((le_abs_self _).trans_lt h)
  · rw [abs_sub_comm] at h ⊢
    exact bound y hy x hx h' ((le_abs_self _).trans_lt h)

lemma root (he : 0 < e) (h1 : e ≤ 1) : Good Real.sqrt (Icc 0 1) e d ↔ d ≤ e^2 := by
  constructor
  · intro h
    by_contra! hlt
    have r := h (e^2) ⟨sq_nonneg _,by nlinarith⟩ 0 (by simp)
      (by rw [sub_zero,abs_of_nonneg (sq_nonneg _)]; exact hlt)
    rw [Real.sqrt_sq he.le,Real.sqrt_zero,sub_zero,abs_of_pos he] at r
    exact lt_irrefl _ r
  · intro hd
    apply ordered
    intro x hx y hy hxy h
    have hle := Real.sqrt_le_sqrt hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    nlinarith [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1,
      mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr hle)]

lemma square (he : 0 < e) (h1 : e ≤ 1) :
    Good (fun x => x^2) (Icc 0 1) e d ↔ d ≤ 1 - √(1 - e) := by
  have sq := Real.sq_sqrt (sub_nonneg.mpr h1)
  have pos := Real.sqrt_nonneg (1 - e)
  constructor
  · intro h
    by_contra! hlt
    have le : √(1 - e) ≤ 1 := by nlinarith
    have r := h 1 (by simp) _ ⟨pos,le⟩ (by rw [abs_of_nonneg (sub_nonneg.mpr le)]; exact hlt)
    dsimp at r
    rw [one_pow,sq,sub_sub_cancel,abs_of_pos he] at r
    exact lt_irrefl _ r
  · intro hd
    apply ordered
    intro x hx y hy hxy h
    rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr; exact hy.1))]
    have gap : √(1 - e) < 1 - (x - y) := by linarith
    have a := mul_self_lt_mul_self pos gap
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hxy)]

lemma reciprocal (h1 : e ≤ 1) (hd : 0 < d) :
    ¬ Good (fun x => 1 / x) (Ioc 0 1) e d := by
  intro h
  let x := min d 1
  have hp : 0 < x := lt_min hd one_pos
  have hx : x ≤ 1 := min_le_right _ _
  have small : x ≤ d := min_le_left _ _
  have good : Arche.Developments.FastestKilometre.Claim3.Good x d :=
    fun y hy h' near => (h y ⟨hy,h'⟩ x ⟨hp,hx⟩ near).trans_le h1
  have le := (Arche.Developments.FastestKilometre.Claim3.good_iff hp d).mp good
  rw [le_div_iff₀ (by positivity)] at le
  nlinarith [mul_le_mul_of_nonneg_right small hp.le]

lemma whole (h1 : e ≤ 1) (hd : 0 < d) :
    ¬ Good (fun x => x^2) univ e d := by
  intro h
  have r := h (1/d + d/2) (mem_univ _) (1/d) (mem_univ _)
    (by rw [add_sub_cancel_left,abs_of_pos (by positivity)]; linarith)
  dsimp at r
  have eq : (1/d + d/2)^2 - (1/d)^2 = 1 + (d/2)^2 := by field_simp; ring
  rw [eq,abs_of_pos (by positivity)] at r
  nlinarith [sq_nonneg (d/2)]

/-- Claim m9, including the two sharp thresholds. -/
theorem certificate (he : 0 < e) (h1 : e ≤ 1) (hd : 0 < d) :
    (Good Real.sqrt (Icc 0 1) e d ↔ d ≤ e^2) ∧
    (Good (fun x => x^2) (Icc 0 1) e d ↔ d ≤ 1 - √(1 - e)) ∧
    ¬ Good (fun x => 1 / x) (Ioc 0 1) e d ∧
    ¬ Good (fun x => x^2) univ e d :=
  ⟨root he h1, square he h1, reciprocal h1 hd, whole h1 hd⟩

end Arche.Lessons.Astra.ClaimsDevAnaContExtremeFastestKilometre1.Tolerance
