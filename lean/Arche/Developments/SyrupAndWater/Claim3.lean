import Arche.Lessons.First.W5Exchange.FalseLimits

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.exchange.limits.syrup-and-water`, stated in the
refutation "Tents".

`tent n` is the tent of the atom `ana.exchange.false-continuous-limit.witness`; the first part says
that it is given by the three formulas of the claim.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Exchange.FalseLimits

/-- The claim `m3`. -/
theorem certificate :
    -- the three pieces of the tent, which agree where they meet
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      (0 ≤ x → x ≤ 1 / n → tent n x = n * x) ∧
      (1 / n ≤ x → x ≤ 2 / n → tent n x = 2 - n * x) ∧
      (2 / n ≤ x → tent n x = 0)) ∧
    -- they are continuous on [0,1]
    (∀ n : ℕ, 1 ≤ n → Continuous fun x : Icc (0 : ℝ) 1 => tent n x) ∧
    -- they converge to 0 at each point; at `x > 0` the tent has passed by as soon as `2/n ≤ x`
    (∀ x : Icc (0 : ℝ) 1, Tendsto (fun n => tent n x) atTop (𝓝 0)) ∧
    -- each takes the value 1, at `1/n`, and this is its largest value
    (∀ n : ℕ, 1 ≤ n → 1 / (n : ℝ) ∈ Icc (0 : ℝ) 1 ∧ tent n (1 / n) = 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ tent n x ∧ tent n x ≤ 1) ∧
    -- they do not converge uniformly
    ¬ TendstoUniformly (fun n (x : Icc (0 : ℝ) 1) => tent n x) (fun _ => 0) atTop := by
  obtain ⟨cont, lim, -, no, -⟩ := continuous_limit_not_uniform
  exact ⟨fun n hn x => ⟨fun _ => tent_left, tent_middle hn, tent_right hn⟩, cont, lim,
    fun n hn => ⟨top_mem hn, tent_top hn, fun x hx => tent_mem hn hx.1⟩, no⟩

end Arche.Developments.SyrupAndWater.Claim3
