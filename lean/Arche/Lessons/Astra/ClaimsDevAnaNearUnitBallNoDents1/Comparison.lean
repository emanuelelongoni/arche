import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaNearUnitBallNoDents1.Comparison

noncomputable def taxicab (x : ℝ × ℝ) : ℝ := |x.1| + |x.2|

/-- The best lower and upper constants, with the maximum taken over the corners. -/
def Sharp (S : Finset (ℝ × ℝ)) (N : (ℝ × ℝ) → ℝ) : Prop :=
  ∃ h : S.Nonempty,
    IsGreatest {c : ℝ | ∀ x, c * taxicab x ≤ N x} (1 / S.sup' h taxicab) ∧
    IsLeast {c : ℝ | ∀ x, N x ≤ c * taxicab x} (max (N (1, 0)) (N (0, 1)))

private lemma sum_bound (p q : ℝ × ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    taxicab (a • p + b • q) ≤ a * taxicab p + b * taxicab q := by
  have h := add_le_add (abs_add_le (a * p.1) (b * q.1)) (abs_add_le (a * p.2) (b * q.2))
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
  simp only [taxicab, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

theorem sharp (S : Finset (ℝ × ℝ)) (N : (ℝ × ℝ) → ℝ)
    (unit : ∀ p ∈ S, N p = 1)
    (hom : ∀ (t : ℝ) p, N (t • p) = |t| * N p)
    (tri : ∀ x y, N (x+y) ≤ N x + N y)
    (rep : ∀ x : ℝ × ℝ, ∃ p ∈ S, ∃ q ∈ S, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ x = a • p + b • q ∧ N x = a+b) :
    Sharp S N := by
  have hs : S.Nonempty := by
    obtain ⟨p,hp,_⟩ := rep 0
    exact ⟨p,hp⟩
  let M := S.sup' hs taxicab
  have bound (x : ℝ × ℝ) : taxicab x ≤ N x * M := by
    obtain ⟨p,hp,q,hq,a,b,ha,hb,e,n⟩ := rep x
    rw [n, e, add_mul]
    exact (sum_bound p q ha hb).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' taxicab hp) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' taxicab hq) hb))
  obtain ⟨v,hv,eq⟩ := S.exists_mem_eq_sup' hs taxicab
  have pos : 0 < M := by
    have nonneg : 0 ≤ M := by
      unfold M
      rw [eq, taxicab]
      positivity
    refine lt_of_le_of_ne nonneg ?_
    intro h
    have := bound (1, 0)
    norm_num [taxicab, ← h] at this
  refine ⟨hs, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ pos).mpr (bound x)
  · intro c hc
    apply (le_div_iff₀ pos).mpr
    rw [show M = taxicab v from eq, ← unit v hv]
    exact hc v
  · intro x
    have e : x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) = x := by ext <;> simp
    have h := tri (x.1 • (1, 0)) (x.2 • (0, 1))
    rw [e, hom, hom] at h
    refine h.trans ?_
    rw [mul_comm _ (taxicab x), taxicab, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  · intro c hc
    exact max_le (by simpa [taxicab] using hc (1,0)) (by simpa [taxicab] using hc (0,1))

end Arche.Lessons.Astra.ClaimsDevAnaNearUnitBallNoDents1.Comparison
