import Mathlib

open Set Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Signs

theorem border_values :
    (∀ C : ℝ, (∀ s t : ℝ, (s,t) ≠ (0,0) → 0 < 2*s^2 + 8*s*t + C*t^2) ↔ 8 < C) ∧
    (∀ c : ℝ, 0 < c → ((∀ s t : ℝ, (s,t) ≠ (0,0) → 0 < s^2 + c*s*t + 4*t^2) ↔ c < 4)) := by
  constructor
  · intro C
    constructor
    · intro h
      linarith [h (-2) 1 (by norm_num)]
    · intro h s t hst
      rw [show 2*s^2 + 8*s*t + C*t^2 = 2*(s+2*t)^2 + (C-8)*t^2 by ring]
      by_cases ht : t = 0
      · subst t
        simp at hst ⊢
        positivity
      · have : 0 < C - 8 := sub_pos.mpr h
        positivity
  · intro c hc
    constructor
    · intro h
      linarith [h (-2) 1 (by norm_num)]
    · intro h s t hst
      rw [show s^2 + c*s*t + 4*t^2 = (s+c/2*t)^2 + (4-c^2/4)*t^2 by ring]
      by_cases ht : t = 0
      · subst t
        simp at hst ⊢
        positivity
      · have : 0 < 4-c^2/4 := by nlinarith
        positivity

private theorem nonflat (g : ℝ → ℝ) (x : ℝ) (h : deriv (deriv g) x ≠ 0) :
    ¬ g =ᶠ[𝓝 x] (fun _ => g x) := by
  intro he
  apply h
  rw [he.deriv.deriv_eq]
  simp

theorem opposite_pure_terms (f : ℝ → ℝ → ℝ) (a b : ℝ)
    (hx : HasDerivAt (fun t => f t b) 0 a) (hy : HasDerivAt (f a) 0 b)
    (hxx : deriv (deriv (fun t => f t b)) a < 0)
    (hyy : 0 < deriv (deriv (f a)) b) :
    (∀ U ∈ 𝓝 ((a,b) : ℝ × ℝ),
      (∃ x, (x,b) ∈ U ∧ f x b < f a b) ∧ (∃ y, (a,y) ∈ U ∧ f a b < f a y)) ∧
    ∀ B : ℝ, deriv (deriv (fun t => f t b)) a * deriv (deriv (f a)) b - B^2 < 0 := by
  constructor
  · intro U hU
    constructor
    · have hl : ∀ᶠ x in 𝓝 a, f x b ≤ f a b :=
        isLocalMax_of_deriv_deriv_neg hxx hx.deriv hx.continuousAt
      have hm : ∀ᶠ x in 𝓝 a, (x,b) ∈ U :=
        (show Continuous (fun x : ℝ => (x,b)) by fun_prop).continuousAt.preimage_mem_nhds hU
      by_contra! h
      apply nonflat _ _ hxx.ne
      filter_upwards [hl, hm] with x hx' hm'
      exact le_antisymm hx' (h x hm')
    · have hl : ∀ᶠ y in 𝓝 b, f a b ≤ f a y :=
        isLocalMin_of_deriv_deriv_pos hyy hy.deriv hy.continuousAt
      have hm : ∀ᶠ y in 𝓝 b, (a,y) ∈ U :=
        (show Continuous (fun y : ℝ => (a,y)) by fun_prop).continuousAt.preimage_mem_nhds hU
      by_contra! h
      apply nonflat _ _ hyy.ne'
      filter_upwards [hl, hm] with y hy' hm'
      exact le_antisymm (h y hm') hy'
  · intro B
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos hxx hyy).trans_le (sq_nonneg B))

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Signs
