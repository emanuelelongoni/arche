import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A fan of two-segment paths around the midpoint. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Dust

open Set Complex

noncomputable section

/-- The height as a fraction of the length of the segment. -/
def bend (p q : ℂ) (s : ℝ) : ℂ := (p+q)/2 + s*I*(q-p)

def height (p q z : ℂ) : ℝ :=
  ((z-p)/(q-p)).im / (2*((z-p)/(q-p)).re)

/-- From a point of the first side other than the endpoint one recovers the height. -/
lemma recover {p q z : ℂ} {s : ℝ} (hpq : p ≠ q) (hz : z ≠ p)
    (h : z ∈ segment ℝ p (bend p q s)) : height p q z = s := by
  rw [segment_eq_image'] at h
  obtain ⟨t, _, rfl⟩ := h
  have ht : t ≠ 0 := by rintro rfl; simp at hz
  have hd := sub_ne_zero.mpr hpq.symm
  have e : (p + t • (bend p q s - p) - p) / (q-p) = (t:ℂ) * (1/2 + s*I) := by
    rw [real_smul, div_eq_iff hd, bend]; ring
  unfold height
  rw [e]
  simp
  field_simp

/-- The two closed segments include their common corner and both endpoints. -/
theorem avoid {E : Set ℂ} (hE : E.Countable) {p q : ℂ}
    (hp : p ∉ E) (hq : q ∉ E) (hpq : p ≠ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℂ, dist r ((p+q)/2) < ε ∧ Disjoint (segment ℝ p r ∪ segment ℝ r q) E := by
  have hc : Continuous (bend p q) := by unfold bend; fun_prop
  obtain ⟨δ, hd, close⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  have bad := (hE.image (height p q)).union (hE.image (fun z => -height q p z))
  have good : ¬ Ioo 0 δ ⊆ height p q '' E ∪ (fun z => -height q p z) '' E :=
    fun h => hd.not_ge (by simpa using bad.mono h)
  obtain ⟨s, hs, hs'⟩ := not_subset.mp good
  refine ⟨bend p q s, ?_, Set.disjoint_left.mpr fun z hz he => hs' ?_⟩
  · have h := close (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
    simpa [bend] using h
  · rcases hz with h | h
    · exact .inl ⟨z, he, recover hpq (by rintro rfl; contradiction) h⟩
    · rw [segment_symm, show bend p q s = bend q p (-s) by unfold bend; push_cast; ring] at h
      exact .inr ⟨z, he, by dsimp only; rw [recover hpq.symm (by rintro rfl; contradiction) h, neg_neg]⟩

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Dust
