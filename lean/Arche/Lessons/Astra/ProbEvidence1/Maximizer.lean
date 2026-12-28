import Arche.Lessons.Astra.ProbEvidence1.Taylor

open Filter Set

namespace Arche.Lessons.Astra.ProbEvidence1.Maximizer

/-- At an interior likelihood maximum the log likelihood is also maximal. -/
theorem maximizer {S : Type*} {p : ℝ → S → ℝ} {Θ : Set ℝ} (ho : IsOpen Θ) (X : ℕ → S)
    (hp : ∀ i, ∀ t ∈ Θ, 0 < p t (X i))
    (hd : ∀ i, ∀ t ∈ Θ, ContDiffAt ℝ 3 (fun s => Real.log (p s (X i))) t)
    (n : ℕ) (t : ℝ) (ht : t ∈ Θ)
    (hmax : ∀ s ∈ Θ, (∏ i ∈ Finset.range n, p s (X i)) ≤ ∏ i ∈ Finset.range n, p t (X i)) :
    Taylor.score (fun u x => Real.log (p u x)) X n t = 0 := by
  have lm : IsLocalMax (fun u => ∑ i ∈ Finset.range n, Real.log (p u (X i))) t := by
    filter_upwards [ho.mem_nhds ht] with s hs
    have le := Real.log_le_log (Finset.prod_pos (fun i _ => hp i s hs)) (hmax s hs)
    rwa [Real.log_prod (fun i _ => (hp i s hs).ne'),
      Real.log_prod (fun i _ => (hp i t ht).ne')] at le
  apply lm.hasDerivAt_eq_zero
  unfold Taylor.score
  exact HasDerivAt.fun_sum fun i _ =>
    ((hd i t ht).differentiableAt (by norm_num)).hasDerivAt

end Arche.Lessons.Astra.ProbEvidence1.Maximizer
