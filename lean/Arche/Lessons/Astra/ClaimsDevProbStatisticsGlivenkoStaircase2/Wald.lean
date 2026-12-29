import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Wald

def info (p : ℝ) :=
  p * (deriv Real.log p)^2 + (1-p) * (deriv (fun t : ℝ => Real.log (1-t)) p)^2

def radius (n : ℕ) (p : ℝ) := 1.96 / Real.sqrt (n * info p)

theorem approximate_interval :
    (∀ p : ℝ, 0 < p → p < 1 → info p = 1/(p*(1-p))) ∧
    (∀ p : ℝ, 0 < p → p < 1 → 80 * Real.log p + 320 * Real.log (1-p) ≤
      80 * Real.log 0.2 + 320 * Real.log 0.8) ∧
    (80/400:ℝ) = 0.2 ∧ 1 / (400 * info 0.2) = 0.0004 ∧
    Real.sqrt 0.0004 = 0.02 ∧ radius 400 (80/400) = 0.0392 ∧
    ∀ w ∈ ({0.039,0.020,0.784,0.001} : Set ℝ),
      |radius 400 (80/400) - w| < 0.0005 ↔ w = 0.039 := by
  have formula (p : ℝ) (hp : 0 < p) (h : p < 1) : info p = 1/(p*(1-p)) := by
    have d := (((hasDerivAt_id' p).const_sub (1:ℝ)).log (sub_pos.mpr h).ne').deriv
    unfold info
    rw [d,Real.deriv_log]
    have hn := (sub_pos.mpr h).ne'
    field_simp
    ring
  have ht : (80/400:ℝ) = 0.2 := by norm_num
  have hi : info 0.2 = 6.25 := by rw [formula _ (by norm_num) (by norm_num)]; norm_num
  have hr : radius 400 (80/400) = 0.0392 := by
    rw [ht, radius, hi]
    norm_num
  have best (p : ℝ) (hp : 0 < p) (h : p < 1) :
      80 * Real.log p + 320 * Real.log (1-p) ≤ 80 * Real.log 0.2 + 320 * Real.log 0.8 := by
    have q := sub_pos.mpr h
    have a := Real.log_le_sub_one_of_pos (by positivity : 0 < p/0.2)
    have b := Real.log_le_sub_one_of_pos (by positivity : 0 < (1-p)/0.8)
    rw [Real.log_div hp.ne' (by norm_num)] at a
    rw [Real.log_div q.ne' (by norm_num)] at b
    norm_num at a b ⊢
    linarith only [a,b]
  refine ⟨formula,best,ht,by rw [hi]; norm_num,by norm_num,hr,?_⟩
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl <;> rw [hr] <;> norm_num

end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Wald

