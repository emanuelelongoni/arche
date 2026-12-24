import Mathlib
import Arche.Lessons.Transcendence.Values

namespace Arche.Lessons.Transcendence.Graph
open Real

private lemma expSin {x : ℝ} (hx : IsAlgebraic ℚ x) (hn : x ≠ 0) :
    Transcendental ℚ (exp x) ∧ Transcendental ℚ (sin x) := by
  obtain ⟨he,hs,_⟩ := Values.values (Values.realAlg.mpr hx) (Complex.ofReal_ne_zero.mpr hn)
  rw [← Complex.ofReal_exp] at he
  rw [← Complex.ofReal_sin] at hs
  exact ⟨fun h => he (Values.realAlg.mpr h),fun h => hs (Values.realAlg.mpr h)⟩

/-- x.nt.transc.graph.solution. Each equivalence includes membership of the stated point. -/
theorem graphs (x y : ℝ) :
    (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ y = exp x ↔ x = 0 ∧ y = 1) ∧
    (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ y = sin x ↔ x = 0 ∧ y = 0) ∧
    (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ y = sin (x+1) ↔ x = -1 ∧ y = 0) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨hx,hy,rfl⟩
    have h : x = 0 := Classical.byContradiction fun hn => (expSin hx hn).1 hy
    simp [h]
  · rintro ⟨rfl,rfl⟩
    exact ⟨isAlgebraic_zero,isAlgebraic_one,exp_zero.symm⟩
  · rintro ⟨hx,hy,rfl⟩
    have h : x = 0 := Classical.byContradiction fun hn => (expSin hx hn).2 hy
    simp [h]
  · rintro ⟨rfl,rfl⟩
    exact ⟨isAlgebraic_zero,isAlgebraic_zero,sin_zero.symm⟩
  · rintro ⟨hx,hy,rfl⟩
    have h : x+1 = 0 := Classical.byContradiction fun hn => (expSin (hx.add isAlgebraic_one) hn).2 hy
    exact ⟨by linarith, by rw [h,sin_zero]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨isAlgebraic_one.neg,isAlgebraic_zero,by simp⟩

end Arche.Lessons.Transcendence.Graph
