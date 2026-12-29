import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared

namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Lap

open Shared Arche.Lessons.Loops.Lifting
open scoped unitInterval Real
set_option autoImplicit false

variable {E : Set ℂ} {N : Finset ℝ} {r : ℝ} (D : Setup E N r) (p : N)

lemma coords (s : I) :
    (lap D p s).val.re = p.val - r * Real.sin (s.val * (2 * π)) ∧
    (lap D p s).val.im = -(r * Real.cos (s.val * (2 * π))) := by
  change ((p.val:ℂ) - Complex.I * r * ((1 * e (((-1:ℤ):ℝ) * s.val) : Circle):ℂ)).re = _ ∧
    ((p.val:ℂ) - Complex.I * r * ((1 * e (((-1:ℤ):ℝ) * s.val) : Circle):ℂ)).im = _
  simp only [one_mul, e, Circle.coe_exp, Complex.exp_re, Complex.exp_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im]
  simp [sub_eq_add_neg]

theorem up : ∃ t : I, 0 < t ∧ t < 1 ∧ (lap D p t).val.re = p.val ∧
    0 < (lap D p t).val.im ∧
    (∀ s ∈ Set.Icc (0:I) 1, s ≠ t → lap D p s ∈ clear E N) ∧
    (∃ a : I, a < t ∧ ∀ s ∈ Set.Ioo a t, (lap D p s).val.re < p.val) ∧
    (∃ a : I, t < a ∧ ∀ s ∈ Set.Ioo t a, p.val < (lap D p s).val.re) := by
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have ht : t.val * (2 * π) = π := by dsimp [t]; ring
  have ht₀ : 0 < t := by change (0:ℝ) < 1/2; norm_num
  have ht₁ : t < 1 := by change (1:ℝ)/2 < 1; norm_num
  have left (s : I) (hs : s ∈ Set.Ioo 0 t) : (lap D p s).val.re < p.val := by
    rw [(coords D p s).1]
    apply sub_lt_self
    apply mul_pos D.pos
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hs.1 (by positivity))
      ((mul_lt_mul_of_pos_right (show s.val < t.val from hs.2) (by positivity : 0 < 2 * π)).trans_eq ht)
  have right (s : I) (hs : s ∈ Set.Ioo t 1) : p.val < (lap D p s).val.re := by
    rw [(coords D p s).1]
    have hn : Real.sin (s.val * (2 * π)) < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := s.val * (2 * π) - π)
        (sub_pos.mpr (ht.symm.trans_lt (mul_lt_mul_of_pos_right (show t.val < s.val from hs.1)
          (by positivity : 0 < 2 * π)))) (by
            have hh := mul_lt_mul_of_pos_right (show s.val < 1 from hs.2) (by positivity : 0 < 2 * π)
            linarith)
      rwa [Real.sin_sub_pi,neg_pos] at h
    linarith [mul_neg_of_pos_of_neg D.pos hn]
  refine ⟨t, ht₀, ht₁, ?_, ?_, ?_, ⟨0, ht₀, left⟩, ⟨1, ht₁, right⟩⟩
  · simp [(coords D p t).1,ht]
  · simp [(coords D p t).2,ht,D.pos]
  · intro s hs hne q hq hq'
    have hqeq : q = p.val := by
      rw [(coords D p s).1] at hq'
      have lo := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (s.val * (2 * π))) D.pos.le
      have hi := mul_le_mul_of_nonneg_left (Real.sin_le_one (s.val * (2 * π))) D.pos.le
      rcases lt_trichotomy q p.val with h|h|h
      · linarith [D.gap q hq _ p.property h,D.pos]
      · exact h
      · linarith [D.gap _ p.property q hq h,D.pos]
    rw [hqeq] at hq'
    rcases hs.1.eq_or_lt with h|h
    · rw [← h, Path.source]
      exact bottom D p
    rcases hs.2.eq_or_lt with h'|h'
    · rw [h', Path.target]
      exact bottom D p
    rcases hne.lt_or_gt with hst|hst
    · exact ((left s ⟨h,hst⟩).ne hq').elim
    · exact ((right s ⟨hst,h'⟩).ne' hq').elim

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Lap
