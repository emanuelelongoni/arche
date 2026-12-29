import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Chain
open Real
noncomputable def speed (g μ l : ℝ) := √(g*μ/l)
noncomputable def thread (μ l : ℝ) := l/μ

theorem certificate {g a b l : ℝ} (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    speed g a (l/4) / speed g a l = 2 ∧
    thread a (l/4) / thread a l = 1/4 ∧
    speed g b l / speed g a l = √(b/a) ∧
    (speed g b (l/4) / speed g a (l/4)) / (speed g b l / speed g a l) = 1 := by
  have eq (s : ℝ) (hs : 0 < s) : speed g b s / speed g a s = √(b/a) := by
    unfold speed
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  refine ⟨?_,?_,eq _ hl,?_⟩
  · unfold speed
    rw [← Real.sqrt_div (by positivity),show g*a/(l/4)/(g*a/l) = 2^2 by field_simp;ring,
      Real.sqrt_sq (by norm_num)]
  · unfold thread
    field_simp
  · rw [eq _ (by positivity),eq _ hl,div_self (by positivity)]
end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Chain
