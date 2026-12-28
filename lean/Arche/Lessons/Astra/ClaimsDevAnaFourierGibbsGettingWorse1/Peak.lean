import Arche.Lessons.FourierPointwise.Gibbs

open MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Shared Kernel Gibbs

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Peak

lemma slope (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/(2*n+1)) :
    (t ≤ 1/(2*((n:ℝ)+1)) → 1 ≤ D n t) ∧
    (1/(2*((n:ℝ)+1)) ≤ t → D n t ≤ 1) := by
  rcases ht.eq_or_lt with rfl|ht
  · constructor
    · intro _
      simp [D]
    · intro h
      exact False.elim ((not_lt_of_ge h) (by positivity))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)] at hu
  have half : t ≤ 1/2 := by nlinarith
  have sp := sin_pos ht half
  have tr := Real.sin_sub_sin ((2*n+1)*π*t) (π*t)
  rw [show ((2*(n:ℝ)+1)*π*t-π*t)/2 = n*π*t by ring,
    show ((2*(n:ℝ)+1)*π*t+π*t)/2 = (n+1)*π*t by ring] at tr
  have hπ := Real.pi_pos
  have hi : ((n:ℝ)+1)*π*t ≤ π := by
    nlinarith [mul_le_mul_of_nonneg_right hu hπ.le,show (0:ℝ) ≤ n*π*t by positivity]
  have a : 0 ≤ 2*Real.sin (n*π*t) := mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  rw [D_quot n ht half,le_div_iff₀ sp,div_le_iff₀ sp,one_mul]
  constructor
  · intro h
    rw [le_div_iff₀ (by positivity)] at h
    have b : 0 ≤ Real.cos ((n+1)*π*t) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [show 0 ≤ ((n:ℝ)+1)*π*t by positivity])
      (by linarith [mul_le_mul_of_nonneg_right h hπ.le])
    linarith [mul_nonneg a b]
  · intro h
    rw [div_le_iff₀ (by positivity)] at h
    have b : Real.cos ((n+1)*π*t) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [mul_le_mul_of_nonneg_right h hπ.le]) (by linarith)
    linarith [mul_nonpos_of_nonneg_of_nonpos a b]

lemma arch (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/(2*n+1)) :
    s n x ≤ s n (1/(2*((n:ℝ)+1))) := by
  let a := 1/(2*((n:ℝ)+1))
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/(2*n+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have sub (x y : ℝ) : s n x + (∫ t in x..y, D n t) = s n y + (y-x) := by
    rw [s_eq,s_eq,P,P,← intervalIntegral.integral_add_adjacent_intervals
      ((D_cont n).intervalIntegrable 0 x) ((D_cont n).intervalIntegrable x y)]
    ring
  rcases le_total x a with h|h
  · have le := intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := (1:ℝ)) (μ := volume)) ((D_cont n).intervalIntegrable x a)
      (fun t ht => (slope n hn (hx.trans ht.1) (ht.2.trans hb)).1 ht.2)
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at le
    linarith [sub x a]
  · have le := intervalIntegral.integral_mono_on h ((D_cont n).intervalIntegrable a x (μ := volume))
      (intervalIntegrable_const (c := (1:ℝ)))
      (fun t ht => (slope n hn (ha.le.trans ht.1) (ht.2.trans hu)).2 ht.1)
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at le
    linarith [sub a x]

theorem peak (n : ℕ) (hn : 1 ≤ n) (hv : 1/2 ≤ s n (1/(2*((n:ℝ)+1)))) :
    IsGreatest (Set.range (s n)) (s n (1/(2*((n:ℝ)+1)))) := by
  refine ⟨⟨_,rfl⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  have eq : s n x = s n (Int.fract x) := by
    have := ((s_per n).int_mul ⌊x⌋) (Int.fract x)
    rw [← this]; congr 1; rw [← Int.self_sub_floor]; ring
  rw [eq]
  rcases le_total (Int.fract x) (1/2) with h|h
  · rcases le_total (Int.fract x) (1/(2*n+1)) with a|a
    · exact arch n hn (Int.fract_nonneg _) a
    · have top := arch n hn (by positivity) (le_refl (1/(2*n+1:ℝ)))
      rw [at_first] at top
      linarith [(left_half n (Int.fract_nonneg x) h).2]
  · exact (right_half n h (Int.fract_lt_one x).le).trans hv

end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Peak

