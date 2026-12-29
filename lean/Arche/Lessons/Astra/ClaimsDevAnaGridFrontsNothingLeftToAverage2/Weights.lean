import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Weights

noncomputable section

def front (j : ℤ) : ℝ := if j ≤ 0 then 1 else 0
def observed (j : ℤ) : ℝ :=
  if j ≤ -1 then 1 else if j = 0 then 11/10 else if j = 1 then 6/10 else 0

def step (a : ℤ →₀ ℝ) (v : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ m ∈ a.support, a m * v (j-m)

lemma recover (a : ℤ →₀ ℝ) (j : ℤ) :
    a j = step a front j - step a front (j+1) := by
  unfold step
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [front]
  · intro m _ hm
    have h : j-m ≤ 0 ↔ j+1-m ≤ 0 := by omega
    simp [front, h]
  · intro hj
    have he : a j = 0 := by simpa using hj
    simp [he]

private lemma known (a : ℤ →₀ ℝ) (h : step a front = observed) :
    a (-1) = -1/10 ∧ a 0 = 1/2 ∧ a 1 = 6/10 ∧ a.support = {-1, 0, 1} := by
  have e (j : ℤ) : a j = observed j - observed (j+1) := by rw [recover a j, h]
  have h₁ : a (-1) = -1/10 := by rw [e]; norm_num [observed]
  have h₂ : a 0 = 1/2 := by rw [e]; norm_num [observed]
  have h₃ : a 1 = 6/10 := by rw [e]; norm_num [observed]
  refine ⟨h₁, h₂, h₃, ?_⟩
  ext j
  simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hn
    by_contra he
    apply hn
    rw [e]
    unfold observed
    split_ifs <;> first | ring1 | omega
  · rintro (rfl | rfl | rfl) <;> norm_num [h₁, h₂, h₃]

private lemma possible : ∃ a : ℤ →₀ ℝ, step a front = observed := by
  let a : ℤ →₀ ℝ :=
    Finsupp.single (-1) (-1/10) + Finsupp.single 0 (1/2) + Finsupp.single 1 (6/10)
  have hs : a.support = {-1, 0, 1} := by
    ext j
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : j = -1
    · norm_num [h, a, Finsupp.single_apply]
    by_cases h' : j = 0
    · norm_num [h', a, Finsupp.single_apply]
    by_cases h'' : j = 1
    · norm_num [h'', a, Finsupp.single_apply]
    simp [a, h, h', h'']
  refine ⟨a, ?_⟩
  funext j
  rw [step, hs]
  norm_num [a, Finsupp.single_apply, front, observed]
  split_ifs <;> first | ring1 | omega

theorem certificate :
    (∃ a : ℤ →₀ ℝ, step a front = observed) ∧
    ∀ a : ℤ →₀ ℝ, step a front = observed →
      a (-1) = -1/10 ∧ a 0 = 1/2 ∧ a 1 = 6/10 ∧
      (∑ m ∈ a.support, a m * (m : ℝ)) = 7/10 ∧
      ∀ b c : ℝ, ∀ j : ℤ, step a (fun i => b*i+c) j = b*((j:ℝ)-7/10)+c := by
  refine ⟨possible, ?_⟩
  intro a h
  obtain ⟨h₁,h₂,h₃,hs⟩ := known a h
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · rw [hs]
    norm_num [h₁,h₂,h₃]
  · intro b c j
    rw [step, hs]
    norm_num [h₁,h₂,h₃]
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Weights
