import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Twist
open MeasureTheory Set Real Filter Topology
noncomputable section

abbrev P := ℝ × ℝ
def a (v w : P) := v.1*w.1 + v.2*w.2 + v.2*w.1 - v.1*w.2
def sqLen (v : P) := v.1^2 + v.2^2
def err (U : ℝ) : P := (3,4) - (U,0)

theorem certificate :
    (∀ U, a (err U) (1,0) = 0 ↔ U = 7) ∧ sqLen (err 7) = 32 ∧
    IsLeast (Set.range (fun U => sqLen (err U))) 16 ∧
    (∀ v, a v v = sqLen v) ∧
    (∀ v w, a v w ^ 2 ≤ 2 * sqLen v * sqLen w) ∧
    sqLen (err 7) = 2 * sqLen (err 3) := by
  refine ⟨?_, by norm_num [sqLen,err], ⟨⟨3,by norm_num [sqLen,err]⟩,?_⟩,
    fun v => by unfold a sqLen; ring, ?_, by norm_num [sqLen,err]⟩
  · intro U
    simp [a,err]
    constructor <;> intro h <;> linarith
  · rintro _ ⟨U,rfl⟩
    simp [sqLen,err]
    nlinarith [sq_nonneg (3-U)]
  · intro v w
    unfold a sqLen
    nlinarith [sq_nonneg ((v.1+v.2)*w.2 - (v.2-v.1)*w.1)]

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Twist
