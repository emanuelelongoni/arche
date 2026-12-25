import Arche.Developments.CountableLists.Claim1
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open Set

namespace Arche.Developments.CountableLists.Claim2

/-!
Certificate for the claim `m2` of `dev.top.base.construct.countable-lists`, stated in the section
"A list of open sets".
-/

/-- The intervals with rational ends `a < b`. -/
def rationalIntervals : Set (Set ℝ) := {V | ∃ a b : ℚ, a < b ∧ V = Ioo (a : ℝ) b}

/-- All open intervals with real ends `a < b`. -/
def allIntervals : Set (Set ℝ) := {V | ∃ a b : ℝ, a < b ∧ V = Ioo a b}

/-- Between `x - r` and `x`, and between `x` and `x + r`, there are fractions. -/
theorem fence {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < b ∧ Ioo (a : ℝ) b ⊆ U := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show x - r < x by linarith)
  obtain ⟨b, hxb, hb⟩ := exists_rat_btwn (show x < x + r by linarith)
  refine ⟨a, b, hax, hxb, fun y hy => h ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨ha.trans hy.1, hy.2.trans hb⟩

theorem rational_countable : rationalIntervals.Countable :=
  (countable_range fun p : ℚ × ℚ => Ioo (p.1 : ℝ) p.2).mono <| by
    rintro _ ⟨a, b, _, h⟩
    exact ⟨(a, b), h.symm⟩

theorem rational_base : IsBase rationalIntervals := by
  refine ⟨fun V ⟨a, b, _, h⟩ => h ▸ isOpen_Ioo, fun U hU x hx => ?_⟩
  obtain ⟨a, b, ha, hb, h⟩ := fence hU hx
  exact ⟨_, ⟨a, b, by exact_mod_cast ha.trans hb, rfl⟩, ⟨ha, hb⟩, h⟩

theorem all_base : IsBase allIntervals := by
  refine ⟨fun V ⟨a, b, _, h⟩ => h ▸ isOpen_Ioo, fun U hU x hx => ?_⟩
  obtain ⟨V, ⟨a, b, hab, h⟩, hV⟩ := rational_base.2 U hU x hx
  exact ⟨V, ⟨a, b, by exact_mod_cast hab, h⟩, hV⟩

theorem all_not_countable : ¬ allIntervals.Countable := by
  intro h
  have inj : Function.Injective fun a : ℝ => Ioo a (a + 1) := fun a b k => by
    have h1 := congrArg sInf k
    simpa only [csInf_Ioo (lt_add_one _)] using h1
  refine Cardinal.not_countable_real ((h.preimage inj).mono ?_)
  exact fun a _ => ⟨a, a + 1, by linarith, rfl⟩

/-- The claim `m2`. -/
theorem certificate :
    -- the sets `{x : x < a}` are open, and different for different `a`
    (∀ a : ℝ, IsOpen {x : ℝ | x < a}) ∧ (∀ a b : ℝ, a ≠ b → {x : ℝ | x < a} ≠ {x | x < b}) ∧
    -- around `x` in an open set `U` there are rational ends `a < x < b` with all between them in `U`
    (∀ U : Set ℝ, IsOpen U → ∀ x ∈ U, ∃ a b : ℚ, (a : ℝ) < x ∧ x < b ∧ Ioo (a : ℝ) b ⊆ U) ∧
    -- the intervals with rational ends form a countable base
    rationalIntervals.Countable ∧ IsBase rationalIntervals ∧
    -- each open set is the union of those intervals with rational ends that it contains
    (∀ U : Set ℝ, IsOpen U → U = ⋃₀ {V ∈ rationalIntervals | V ⊆ U}) ∧
    -- all open intervals together form an uncountable base
    IsBase allIntervals ∧ ¬ allIntervals.Countable := by
  refine ⟨fun a => isOpen_Iio, fun a b h k => h (Iio_injective k), fun U hU x hx => fence hU hx,
    rational_countable, rational_base, fun U hU => ?_, all_base, all_not_countable⟩
  refine Subset.antisymm (fun x hx => ?_) (sUnion_subset fun V hV => hV.2)
  obtain ⟨V, hV, hxV, h⟩ := rational_base.2 U hU x hx
  exact ⟨V, ⟨hV, h⟩, hxV⟩

end Arche.Developments.CountableLists.Claim2
