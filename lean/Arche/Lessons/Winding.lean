import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! Winding numbers on the circle of circumference four, at every basepoint. -/
namespace Arche.Lessons.Winding
open unitInterval

/-- The period four is positive, as Mathlib's winding number requires. -/
local instance period_pos : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

/-- At every point `b` of `ℝ/4ℤ`, the winding number is a bijection from the fundamental group
to `ℤ`. It turns the product of the group into addition, and also the concatenation "first `p`,
then `q`" of loops, so the order in which Mathlib multiplies classes does not matter. For every
continuous real lift `f` of a loop it equals `(f 1 - f 0) / 4`, and every loop has such a lift. -/
theorem winding (b : AddCircle (4 : ℝ)) :
    Function.Bijective
      (AddCircle.windingNumber : FundamentalGroup (AddCircle (4 : ℝ)) b → ℤ) ∧
    (∀ g h : FundamentalGroup (AddCircle (4 : ℝ)) b,
      AddCircle.windingNumber (g * h) =
        AddCircle.windingNumber g + AddCircle.windingNumber h) ∧
    (∀ p q : Path b b,
      AddCircle.windingNumber (.of (.mk (p.trans q))) =
        AddCircle.windingNumber (.of (.mk p)) + AddCircle.windingNumber (.of (.mk q))) ∧
    (∀ (p : Path b b) (f : C(I, ℝ)), (∀ t, ((f t : ℝ) : AddCircle (4 : ℝ)) = p t) →
      (AddCircle.windingNumber (.of (.mk p)) : ℝ) = (f 1 - f 0) / 4) ∧
    (∀ p : Path b b, ∃ f : C(I, ℝ), ∀ t, ((f t : ℝ) : AddCircle (4 : ℝ)) = p t) := by
  have mul (g h : FundamentalGroup (AddCircle (4 : ℝ)) b) :
      AddCircle.windingNumber (g * h) =
        AddCircle.windingNumber g + AddCircle.windingNumber h := by
    simp [AddCircle.windingNumber]
  refine ⟨Multiplicative.toAdd.bijective.comp (AddCircle.windingNumberIso b).bijective,
    mul, fun p q => ?_, fun p f hf => AddCircle.windingNumber_eq_div p f (funext hf),
    fun p => ?_⟩
  · rw [add_comm, ← mul]
    rfl
  · obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨f, hf, -⟩ := (AddCircle.isAddQuotientCoveringMap_coe (4 : ℝ)).isCoveringMap
      |>.exists_path_lifts p.toContinuousMap s (p.source.trans hs.symm)
    exact ⟨f, congrFun hf⟩

end Arche.Lessons.Winding
