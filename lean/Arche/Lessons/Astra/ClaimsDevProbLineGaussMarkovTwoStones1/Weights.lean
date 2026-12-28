import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones1.Weights

open Finset

theorem m2 :
    (∀ a b c : ℝ, a + b + c = 1 ∧ a - b = 0 ↔
      ∃ s : ℝ, a = s ∧ b = s ∧ c = 1 - 2*s) ∧
    (∀ s : ℝ, s^2 + s^2 + (1-2*s)^2 = 6*s^2 - 4*s + 1) ∧
    (∀ s : ℝ, 1/3 ≤ 6*s^2 - 4*s + 1 ∧ (6*s^2 - 4*s + 1 = 1/3 ↔ s = 1/3)) ∧
    (∀ s : ℝ, ![s,s,1-2*s] = ![0,0,1] + s • ![1,1,-2]) ∧
    (![1,1,-2] : Fin 3 → ℝ) ⬝ᵥ ![1,1,1] = 0 ∧
    (![1,1,-2] : Fin 3 → ℝ) ⬝ᵥ ![1,-1,0] = 0 := by
  refine ⟨?_, fun s => by ring, ?_, ?_, by norm_num [dotProduct,Fin.sum_univ_succ],
    by norm_num [dotProduct,Fin.sum_univ_succ]⟩
  · intro a b c
    constructor
    · rintro ⟨h,k⟩
      exact ⟨a,rfl,by linarith,by linarith⟩
    · rintro ⟨s,rfl,rfl,rfl⟩
      constructor <;> ring
  · intro s
    refine ⟨by nlinarith [sq_nonneg (3*s-1)], ?_, ?_⟩
    · intro he
      have z : (3*s-1)^2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp z]
    · rintro rfl
      norm_num
  · intro s
    funext i
    fin_cases i <;> simp; ring

open scoped Classical in
theorem m3 {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    let m := (∑ i, x i) / n
    (∑ i, (x i - m)^2) ≤ ∑ i, (x i)^2 ∧
    (∑ i, (x i)^2) ≤ (n : ℝ) ∧
    (∀ k : ℕ, n = 2*k → #{i | x i = 1} = k → #{i | x i = -1} = k →
      (∑ i, (x i - m)^2) = (n : ℝ)) := by
  intro m
  have sm : ∑ i, x i = n * m := by
    by_cases h : n = 0
    · subst n
      simp
    · exact (mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast h)).symm
  have iden : (∑ i, (x i - m)^2) = (∑ i, x i ^ 2) - n * m^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sm]
    ring
  rw [iden]
  refine ⟨sub_le_self _ (by positivity), ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := sum_le_sum fun i _ => by nlinarith [(hx i).1, (hx i).2]
      _ = _ := by simp
  · intro k hn hp hm
    let a := univ.filter (fun i => x i = 1)
    let b := univ.filter (fun i => x i = -1)
    have dis : Disjoint a b := disjoint_left.mpr fun i hi hj => by
      linarith [(mem_filter.mp hi).2, (mem_filter.mp hj).2]
    have eq : a ∪ b = univ := eq_univ_of_card _ (by
      rw [card_union_of_disjoint dis, Fintype.card_fin]
      change a.card = k at hp
      change b.card = k at hm
      omega)
    have calcSum (f : ℝ → ℝ) : ∑ i, f (x i) = k * f 1 + k * f (-1) := by
      rw [← eq, sum_union dis,
        sum_congr (s₂ := a) rfl (fun i hi => congrArg f (mem_filter.mp hi).2),
        sum_congr (s₂ := b) rfl (fun i hi => congrArg f (mem_filter.mp hi).2)]
      simp [a,b,hp,hm]
    have z : m = 0 := by
      unfold m
      rw [calcSum (fun t => t)]
      simp
    rw [z, calcSum (fun t => t^2)]
    simp [hn]
    ring

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones1.Weights
