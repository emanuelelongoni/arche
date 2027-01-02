import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Laws

/-! Three pairs of physical distances determine the two entries of the limiting band. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Distances

open Labels Band Laws Concentration Real
open scoped Classical Topology
noncomputable section

theorem scale {z a b : ℝ} (p : pair z a b) :
    144*(z*(2-z)) = a*b := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

def u₁ (P : Point) := P.1*(2-P.1)
def u₂ (P : Point) := P.2*(2-P.2)
def u₃ (P : Point) := (1+P.2-P.1)*(2-(1+P.2-P.1))

variable {P : Point}

theorem products {a b c d e f : ℝ} (h : distances P a b c d e f) :
    144*u₁ P = a*b ∧ 144*(u₂ P+u₃ P) = c*d + e*f ∧
    144^2*(u₂ P * u₃ P) = (c*d)*(e*f) := by
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨scale h₁,?_⟩
  rw [mul_add,sq,mul_mul_mul_comm 144 144]
  unfold u₂ u₃
  rcases h₂ with ⟨h,g⟩|⟨h,g⟩ <;> rw [scale h,scale g] <;> constructor <;> ring

theorem band_values (P : Point) :
    3 - D P = u₂ P + u₃ P - u₁ P ∧ β P * η P = u₂ P * u₃ P := by
  unfold D u₁ u₂ u₃ β η
  constructor <;> ring

theorem exists_region (h₁ : 0 < u₁ P) (hs : 0 < u₂ P + u₃ P) (h₂₃ : 0 < β P * η P) :
    ∃ W, admissible W ∧ focuses W P ∧ deep W := by
  have pos (z : ℝ) (hz : 0 < z*(2-z)) : 0 < z ∧ z < 2 := by
    rcases mul_pos_iff.mp hz with h|h <;> constructor <;> linarith
  obtain ⟨ht,ht'⟩ := pos _ h₁
  rw [(band_values P).2] at h₂₃
  have hu : 0 < u₂ P ∧ 0 < u₃ P := by
    rcases mul_pos_iff.mp h₂₃ with h|h
    · exact h
    · linarith [h.1,h.2]
  obtain ⟨hx,hx'⟩ := pos _ hu.1
  obtain ⟨hy,hy'⟩ := pos _ hu.2
  exact Boxes.interior P ht ht' hx hx' (by linarith) (by linarith)

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Distances
