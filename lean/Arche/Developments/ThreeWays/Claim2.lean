import Arche.Lessons.Next.N1Circle.Degree

set_option autoImplicit false

namespace Arche.Developments.ThreeWays.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.circle.degree.three-ways`, stated in the section "What is
allowed" and in its note on the coefficients.
-/

open Arche.Lessons.Next.N1Circle.Degree
open scoped ComplexConjugate

/-- The value at `t` of the sum of the terms `cₖ e^{ikt}` with `k` from `-n` to `n`. -/
noncomputable def sum (n : ℕ) (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (k * t * Complex.I)

theorem sum_eq (n : ℕ) (c : ℤ → ℂ) (t : ℝ) : sum n c t =
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (t * Complex.I) ^ k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_intCast_mul]
  ring_nf

/-- The conjugate of `∑ cₖ uᵏ` is the sum with the coefficients `conj c₋ₖ`. -/
theorem conj_sum (n : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    conj (sum n c t) = sum n (fun k => conj (c (-k))) t := by
  rw [sum, map_sum, sum]
  refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ (by simp) (by simp) fun k _ => ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · rw [map_mul, ← Complex.exp_conj]
    simp

/-- If the sum of `cₖ e^{ikt}`, with `k` from `-n` to `n` and complex `cₖ`, is `0` for every real
`t`, then all `cₖ` are `0`. The sum is real for every `t` if and only if `c₋ₖ` is the conjugate of
`cₖ` for all these `k`. -/
theorem certificate (n : ℕ) (c : ℤ → ℂ) :
    ((∀ t : ℝ, sum n c t = 0) → ∀ k ∈ Finset.Icc (-(n : ℤ)) n, c k = 0) ∧
    ((∀ t : ℝ, ∃ r : ℝ, sum n c t = r) ↔
      ∀ k ∈ Finset.Icc (-(n : ℤ)) n, c (-k) = conj (c k)) := by
  have zero (c : ℤ → ℂ) (h : ∀ t : ℝ, sum n c t = 0) : ∀ k ∈ Finset.Icc (-(n : ℤ)) n, c k = 0 :=
    step1 n c fun t => by rw [← sum_eq, h]
  refine ⟨zero c, fun h k hk => ?_, fun h t => ?_⟩
  · have h1 := zero (fun k => conj (c (-k)) - c k) (fun t => by
      obtain ⟨r, hr⟩ := h t
      have h2 := conj_sum n c t
      rw [hr, Complex.conj_ofReal, ← hr] at h2
      have h3 : sum n (fun k => conj (c (-k)) - c k) t =
          sum n (fun k => conj (c (-k))) t - sum n c t := by
        simp only [sum, sub_mul, Finset.sum_sub_distrib]
      rw [h3, ← h2, sub_self]) k hk
    have h2 := congrArg conj (sub_eq_zero.mp h1)
    rwa [Complex.conj_conj] at h2
  · refine Complex.conj_eq_iff_real.mp ?_
    rw [conj_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [h k hk, Complex.conj_conj]

end Arche.Developments.ThreeWays.Claim2
