import Arche.Developments.WhatWasDropped.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.deriv.newton.what-was-dropped`, stated in the section
"A bad start". The step is `side x = (x + 2/x)/2`.
-/

open Filter Topology

/-- The distance from the root after a step. -/
theorem side_sub {x : ℝ} (hx : 0 < x) : side x - √2 = (x - √2) ^ 2 / (2 * x) := by
  have sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold side
  field_simp
  linear_combination (-1 : ℝ) * sq

/-- From every positive start the walk converges to `√2`. -/
theorem walk_tendsto {x : ℝ} (hx : 0 < x) : Tendsto (fun n => side^[n] x) atTop (𝓝 √2) := by
  have root : 0 < √2 := by positivity
  have low {y : ℝ} (hy : 0 < y) : √2 ≤ side y := by
    rw [← sub_nonneg, side_sub hy]; positivity
  have large (n : ℕ) : √2 ≤ side^[n + 1] x := by
    induction n with
    | zero => exact low hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact low (root.trans_le ih)
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_of_shrinking (q := 1 / 2)
    (by norm_num) (by norm_num) large fun n => ?_)
  have h := large n
  have pos := root.trans_le h
  rw [Function.iterate_succ_apply' side (n + 1), side_sub pos, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) root.le]

/-- The claim `m2`. -/
theorem certificate :
    -- a step squares the number `a² - 2b²`
    (∀ a b : ℤ, (a ^ 2 + 2 * b ^ 2) ^ 2 - 2 * (2 * a * b) ^ 2 = (a ^ 2 - 2 * b ^ 2) ^ 2) ∧
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
      side (a / b) = ((a ^ 2 + 2 * b ^ 2 : ℤ) : ℝ) / ((2 * a * b : ℤ) : ℝ)) ∧
    -- the walk from 3
    (side 3 = 11 / 6 ∧ side (11 / 6) = 193 / 132 ∧ side (193 / 132) = 72097 / 50952) ∧
    ((3 : ℝ) ^ 2 - 2 = 7 ∧ (11 / 6 : ℝ) ^ 2 - 2 = 49 / 6 ^ 2 ∧
      (193 / 132 : ℝ) ^ 2 - 2 = 7 ^ 4 / 132 ^ 2 ∧
      (72097 / 50952 : ℝ) ^ 2 - 2 = 7 ^ 8 / 50952 ^ 2 ∧
      49 = 7 ^ 2 ∧ 2401 = 7 ^ 4 ∧ 5764801 = 7 ^ 8) ∧
    -- the limit
    ∀ x : ℝ, 0 < x → Tendsto (fun n => side^[n] x) atTop (𝓝 √2) := by
  refine ⟨fun a b => by ring, fun a b ha hb => ?_, ?_, by norm_num, fun x hx => walk_tendsto hx⟩
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    unfold side
    push_cast
    field_simp
  · unfold side; norm_num

end Arche.Developments.WhatWasDropped.Claim2
