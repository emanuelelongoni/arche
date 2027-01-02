import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Counts

noncomputable section

def uniform (t : ℝ) : ℝ := if t ≤ 0 then 0 else if t ≤ 1 then t else 1

def empirical {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :=
  (∑ i, if x i ≤ t then (1:ℝ) else 0) / n

def distance {n : ℕ} (x : Fin n → ℝ) := ⨆ t, |empirical x t - uniform t|

lemma attained {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (b : ℝ)
    (hu : ∀ t, |empirical x t - uniform t| ≤ b)
    (ha : |empirical x a - uniform a| = b) : distance x = b := by
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt hu
  exact fun _ h => ⟨a, ha.symm ▸ h⟩

theorem largest_distance :
    distance ![1/2] = 1/2 ∧ distance ![1/4,3/4] = 1/4 ∧
    distance ![1/4,1/2] = 1/2 := by
  refine ⟨attained _ (1/2) _ ?_ ?_, attained _ (1/4) _ ?_ ?_, attained _ (1/2) _ ?_ ?_⟩
  all_goals
    try intro t
    simp only [empirical,Fin.sum_univ_succ]
    norm_num [uniform]
  all_goals
    rw [abs_le]
    split_ifs <;> constructor <;> linarith

/-- Ordered resamples in which all three labels occur once. -/
def once : Finset (Fin 3 → Fin 3) :=
  Finset.univ.image fun e : Equiv.Perm (Fin 3) => (e : Fin 3 → Fin 3)

theorem new_samples :
    Fintype.card (Fin 3 → Fin 3) = 27 ∧
    (∀ x, x ∈ once ↔ ∀ i, ∃! j, x j = i) ∧ once.card = 6 ∧
    (once.card : ℝ) / Fintype.card (Fin 3 → Fin 3) = 2/9 ∧
    Fintype.card (Sym (Fin 3) 3) = 10 := by
  have n : Fintype.card (Fin 3 → Fin 3) = 27 := by simp
  have k : once.card = 6 := by
    unfold once
    rw [Finset.card_image_of_injective _ (fun _ _ h => Equiv.ext (congrFun h)),
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨n,?_,k,by norm_num [n,k],?_⟩
  · intro x
    rw [← Function.bijective_iff_existsUnique,once,Finset.mem_image]
    constructor
    · rintro ⟨e,_,rfl⟩
      exact e.bijective
    · intro h
      exact ⟨Equiv.ofBijective x h, Finset.mem_univ _,rfl⟩
  · rw [Sym.card_sym_eq_choose,Fintype.card_fin]
    decide

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Counts
