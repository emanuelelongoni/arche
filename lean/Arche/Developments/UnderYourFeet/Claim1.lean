import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.UnderYourFeet.Claim1

open Filter Topology Set

/-!
Certificate for the claim `m1` of `dev.ana.deriv.sign.under-your-feet`, stated in the section "A path
with a hole that nobody sees".

The only numbers here are the fractions `ℚ`. Limits are limits over fractions, in the distance
`|x - y|`. The domain is `Icc 0 2`, the fractions from 0 to 2 with both ends.
-/

/-- The path: 0 if `x² < 2`, and 1 if not. -/
def f (x : ℚ) : ℚ := if x ^ 2 < 2 then 0 else 1

/-- The claim `m1`. -/
theorem certificate :
    -- no fraction has the square 2
    (∀ x : ℚ, x ^ 2 ≠ 2) ∧
    -- so the two cases are all, and `f` has the values of the reading
    (∀ x : ℚ, x ^ 2 < 2 ∧ f x = 0 ∨ x ^ 2 > 2 ∧ f x = 1) ∧
    -- around every fraction of the domain `f` is constant on the fractions near by
    (∀ x ∈ Icc (0 : ℚ) 2, ∃ δ > 0, ∀ y ∈ Icc (0 : ℚ) 2, |y - x| < δ → f y = f x) ∧
    -- so `f` is continuous
    ContinuousOn f (Icc 0 2) ∧
    -- and has the slope 0 at every point, also at the ends
    (∀ x ∈ Icc (0 : ℚ) 2,
      Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[Icc 0 2 \ {x}] x) (𝓝 0)) ∧
    -- the same in terms of `ε` and `δ`
    (∀ x ∈ Icc (0 : ℚ) 2, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Icc (0 : ℚ) 2, y ≠ x → |y - x| < δ →
      |(f y - f x) / (y - x) - 0| < ε) ∧
    -- and there are fractions near by, so these limits say something
    (∀ x ∈ Icc (0 : ℚ) 2, (𝓝[Icc 0 2 \ {x}] x).NeBot) ∧
    -- it climbs from 0 to 1
    f 0 = 0 ∧ f 2 = 1 := by
  have no : ∀ x : ℚ, x ^ 2 ≠ 2 := by
    intro x h
    have h' : (x : ℝ) ^ 2 = 2 := by exact_mod_cast h
    refine irrational_sqrt_two ⟨|x|, ?_⟩
    rw [← h', Real.sqrt_sq_eq_abs, Rat.cast_abs]
  have cases : ∀ x : ℚ, x ^ 2 < 2 ∧ f x = 0 ∨ x ^ 2 > 2 ∧ f x = 1 := by
    intro x
    rcases (no x).lt_or_gt with h | h
    · exact .inl ⟨h, by simp [f, h]⟩
    · exact .inr ⟨h, by simp [f, h.not_gt]⟩
  have near : ∀ x : ℚ, ∀ᶠ y in 𝓝 x, f y = f x := by
    intro x
    have c : ContinuousAt (fun y : ℚ => y ^ 2) x := by fun_prop
    rcases cases x with ⟨h, e⟩ | ⟨h, e⟩
    · filter_upwards [c.eventually (gt_mem_nhds h)] with y hy
      rw [e]; simp [f, hy]
    · filter_upwards [c.eventually (lt_mem_nhds h)] with y hy
      rw [e]; simp [f, hy.not_gt]
  have ball : ∀ x : ℚ, ∃ δ > 0, ∀ y : ℚ, |y - x| < δ → f y = f x := by
    intro x
    obtain ⟨δ, pos, H⟩ := (nhds_basis_abs_sub_lt x).eventually_iff.1 (near x)
    exact ⟨δ, pos, fun y hy => H hy⟩
  refine ⟨no, cases, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_, fun x _ ε hε => ?_,
    fun x hx => ?_, by norm_num [f], by norm_num [f]⟩
  · obtain ⟨δ, pos, H⟩ := ball x
    exact ⟨δ, pos, fun y _ => H y⟩
  · exact (tendsto_const_nhds.congr' ((near x).mono fun y hy => hy.symm)).mono_left
      nhdsWithin_le_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (near x)] with y hy
    have hy : f y = f x := hy
    rw [hy, sub_self, zero_div]
  · obtain ⟨δ, pos, H⟩ := ball x
    refine ⟨δ, pos, fun y _ _ hy => ?_⟩
    rw [H y hy, sub_self, zero_div, sub_zero, abs_zero]
    exact hε
  · rw [← mem_closure_iff_nhdsWithin_neBot]
    rcases hx.2.lt_or_eq with h | h
    · refine closure_mono (show Ioo x 2 ⊆ Icc 0 2 \ {x} from
        fun y hy => ⟨⟨hx.1.trans hy.1.le, hy.2.le⟩, hy.1.ne'⟩) ?_
      rw [closure_Ioo h.ne]
      exact left_mem_Icc.2 h.le
    · subst h
      refine closure_mono (show Ioo (0 : ℚ) 2 ⊆ Icc 0 2 \ {2} from
        fun y hy => ⟨⟨hy.1.le, hy.2.le⟩, hy.2.ne⟩) ?_
      rw [closure_Ioo (by norm_num)]
      exact ⟨by norm_num, le_rfl⟩

end Arche.Developments.UnderYourFeet.Claim1
