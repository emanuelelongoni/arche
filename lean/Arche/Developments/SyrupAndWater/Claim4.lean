import Arche.Lessons.First.W5Exchange.Limits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.exchange.limits.syrup-and-water`, stated in the pause
after the theorem on the exchange of two limits.

`LimAt f a L` is the notion of the text: the values `f x` are as close to `L` as one likes for all
`x` in the domain that are close enough to `a`.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Exchange.Limits

/-- The maps of the example, on the positive numbers: the first is `0`, and all later ones are
`sin (1/x)`. (The number `n = 0` does not occur in the text.) -/
noncomputable def f (n : ℕ) (x : Ioi (0 : ℝ)) : ℝ := if n ≤ 1 then 0 else Real.sin (1 / x)

/-- `sin (1/x)` has no limit at `0`: close to `0` it takes the values `0` and `1`. -/
theorem no_limit : ¬ ∃ L : ℝ, LimAt (fun x : Ioi (0 : ℝ) => Real.sin (1 / x)) 0 L := by
  rintro ⟨L, h⟩
  obtain ⟨δ, hδ, h⟩ := h (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have pi := Real.two_le_pi
  have p : (0 : ℝ) ≤ k := k.cast_nonneg
  -- a point `1/t` with `t ≥ k + 1` is closer than `δ` to `0`
  have near (t : ℝ) (ht : (k : ℝ) + 1 ≤ t) : |Real.sin t - L| < 1 / 2 := by
    have pt : 0 < t := by linarith
    have := h ⟨1 / t, one_div_pos.2 pt⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.2 pt)]
      exact (one_div_le_one_div_of_le (by linarith) ht).trans_lt hk)
    simpa only [one_div_one_div, Real.dist_eq] using this
  have a := near (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) (by push_cast; nlinarith)
  have b := near (Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) (by push_cast; nlinarith)
  rw [← zero_add (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)), Real.sin_add_nat_mul_two_pi,
    Real.sin_zero] at a
  rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two] at b
  linarith [(abs_lt.1 a).1, (abs_lt.1 b).2]

/-- The claim `m4`. -/
theorem certificate :
    -- the maps of the text
    ((∀ x, f 1 x = 0) ∧ ∀ n, 2 ≤ n → ∀ x, f n x = Real.sin (1 / x)) ∧
    -- 0 can be reached from the positive numbers
    (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) ∧
    -- the convergence is uniform: from the second map on nothing changes
    TendstoUniformly f (fun x : Ioi (0 : ℝ) => Real.sin (1 / x)) atTop ∧
    -- the first map has a limit at 0
    LimAt (f 1) 0 0 ∧
    -- the limit function has none, and so none of the later maps has one
    (¬ ∃ L : ℝ, LimAt (fun x : Ioi (0 : ℝ) => Real.sin (1 / x)) 0 L) ∧
    ∀ n, 2 ≤ n → ¬ ∃ L : ℝ, LimAt (f n) 0 L := by
  have late (n : ℕ) (hn : 2 ≤ n) : f n = fun x : Ioi (0 : ℝ) => Real.sin (1 / x) :=
    funext fun x => ite_eq_right (by omega)
  refine ⟨⟨fun x => ite_eq_left le_rfl, fun n hn x => congrFun (late n hn) x⟩, by simp, ?_, ?_,
    no_limit, fun n hn => by rw [late n hn]; exact no_limit⟩
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [eventually_ge_atTop 2] with n hn x
    rw [late n hn, dist_self]
    exact hε
  · intro ε hε
    refine ⟨1, one_pos, fun x _ => ?_⟩
    rw [f, ite_eq_left le_rfl, dist_self]
    exact hε

end Arche.Developments.SyrupAndWater.Claim4
