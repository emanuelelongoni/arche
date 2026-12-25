import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim8

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m8` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the solution of the problem "The average is reached".
-/

/-- The function that is 0 on `[0, 1]` and 1 after it. -/
noncomputable def step (x : ℝ) : ℝ := if x ≤ 1 then 0 else 1

/-- A continuous function takes its average strictly between `a` and `b`: the mean value theorem
for the area. -/
theorem average (f : ℝ → ℝ) (a b : ℝ) (e : a < b) (h : ContinuousOn f (Icc a b)) :
    ∃ t : ℝ, a < t ∧ t < b ∧ f t = 1 / (b - a) * integral f a b := by
  have A := (Fundamental.antiderivative e h).1
  obtain ⟨t, ht, T⟩ := exists_hasDerivAt_eq_slope (Fundamental.area f a) f e
    (fun t ht => (A t ht).continuousWithinAt)
    (fun t ht => (A t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [T]
  simp only [Fundamental.area, integral_self]
  ring

/-- The integral of `step` over a piece is the length of the part of the piece after 1. -/
theorem step_sums {x y : ℝ} (p : Defs.Partition x y) :
    lower step p ≤ max y 1 - max x 1 ∧ max y 1 - max x 1 ≤ upper step p := by
  induction p with
  | @one x y e =>
    have B : Bounded step x y := ⟨1, fun t _ => by unfold step; split_ifs <;> norm_num⟩
    have hx := B.bounds (left_mem_Icc.2 e.le)
    have hy := B.bounds (right_mem_Icc.2 e.le)
    change lo step x y * (y - x) ≤ _ ∧ _ ≤ hi step x y * (y - x)
    rcases le_or_gt y 1 with h | h
    · have s : step y = 0 := ite_eq_left h
      rw [s] at hy
      rw [max_eq_right h, max_eq_right (e.le.trans h)]
      constructor <;> nlinarith
    · have s : step y = 1 := ite_eq_right h.not_ge
      rw [s] at hy
      rw [max_eq_left h.le]
      rcases le_or_gt x 1 with k | k
      · have s : step x = 0 := ite_eq_left k
        rw [s] at hx
        rw [max_eq_right k]
        constructor <;> nlinarith
      · rw [max_eq_left k.le]
        constructor <;> nlinarith
  | join p q l r =>
    rw [lower_join, upper_join]
    constructor <;> linarith [l.1, l.2, r.1, r.2]

/-- The claim `m8`. -/
theorem certificate :
    -- a continuous function reaches its average
    (∀ (f : ℝ → ℝ) (a b : ℝ), a < b → ContinuousOn f (Icc a b) →
      ∃ t : ℝ, a < t ∧ t < b ∧ f t = 1 / (b - a) * integral f a b) ∧
    -- the step is integrable with the average 1/2, and never takes this value
    ((∀ x ∈ Icc (0 : ℝ) 1, step x = 0) ∧ (∀ x ∈ Ioc (1 : ℝ) 2, step x = 1) ∧
      Integrable step 0 2 ∧ 1 / (2 - 0) * integral step 0 2 = 1 / 2 ∧ ∀ x : ℝ, step x ≠ 1 / 2) ∧
    -- the logarithm, as the area under `1/x`, stays below `b - 1`
    (∀ b : ℝ, 1 < b → integral (fun x => 1 / x) 1 b = Real.log b ∧ Real.log b < b - 1) := by
  refine ⟨average, ⟨fun x hx => ite_eq_left hx.2, fun x hx => ite_eq_right hx.1.not_ge, ?_⟩, ?_⟩
  · have I : Integrable step 0 2 := by
      refine Classes.increasing two_pos fun x _ y _ h => ?_
      unfold step
      split_ifs <;> linarith
    refine ⟨I, ?_, fun x => by unfold step; split_ifs <;> norm_num⟩
    rw [I.unique (c := 1) fun p => by
      have := step_sums p
      norm_num at this
      exact this]
    norm_num
  · intro b hb
    have C : ContinuousOn (fun x : ℝ => 1 / x) (Icc 1 b) :=
      continuousOn_const.div continuousOn_id fun x hx => (one_pos.trans_le hx.1).ne'
    have L : integral (fun x => 1 / x) 1 b = Real.log b := by
      rw [Fundamental.second (Classes.continuous hb C) Real.log fun t ht => by
        rw [one_div]
        exact (Real.hasDerivAt_log (one_pos.trans_le ht.1).ne').hasDerivWithinAt]
      simp
    refine ⟨L, ?_⟩
    -- the average is a value `1/t` with `t > 1`, so it is less than 1
    obtain ⟨t, h1, -, T⟩ := average _ 1 b hb C
    have s : 1 / t < 1 := (div_lt_one (one_pos.trans h1)).2 h1
    rw [T, L, one_div, inv_mul_lt_iff₀ (sub_pos.2 hb), mul_one] at s
    exact s

end Arche.Developments.BrokenMilometer.Claim8
