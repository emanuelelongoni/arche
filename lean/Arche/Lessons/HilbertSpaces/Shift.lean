import Mathlib

namespace Arche.Lessons.HilbertSpaces.Shift
open scoped ComplexConjugate ComplexInnerProductSpace
open Metric

noncomputable abbrev E := lp (fun _ : ℕ => ℂ) 2

/-- x.ana.hilbert.shift.solution. Coordinates are indexed starting at zero. -/
theorem disc (S : E →L[ℂ] E) (first : ∀ a, S a 0 = 0)
    (next : ∀ a n, S a (n+1) = a n) :
    (∀ z : ℂ, ∀ a, S a = z • a → a = 0) ∧
    (∀ z : ℂ, ‖z‖ < 1 → ¬ Function.Surjective (fun a => S a - z • a)) ∧
    spectrum ℂ S = closedBall 0 1 := by
  have eigen (z : ℂ) (a : E) (h : S a = z • a) : a = 0 := by
    have recu (n : ℕ) : a n = z * a (n+1) := by
      rw [← next a n, h]
      rfl
    ext n
    change a n = 0
    by_cases hz : z = 0
    · rw [recu n, hz, zero_mul]
    induction n with
    | zero =>
      have e : z * a 0 = 0 := by rw [← first a, h]; rfl
      exact (mul_eq_zero.mp e).resolve_left hz
    | succ n ih =>
      exact (mul_eq_zero.mp ((recu n).symm.trans ih)).resolve_left hz
  have inside (z : ℂ) (hz : ‖z‖ < 1) :
      ¬ Function.Surjective (fun a => S a - z • a) := by
    let b : E := ⟨fun n => (conj z)^n, memℓp_gen (by
      have g := summable_geometric_of_lt_one (sq_nonneg ‖z‖)
        (pow_lt_one₀ (norm_nonneg z) hz (by decide : (2:ℕ) ≠ 0))
      simpa [norm_pow, ← pow_mul, Nat.mul_comm] using g)⟩
    have bn : b ≠ 0 := by
      intro h
      have e : (conj z)^0 = 0 := congrArg (fun x : E => x 0) h
      simp at e
    have ortho (a : E) : ⟪b, S a⟫ = z * ⟪b, a⟫ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
        (lp.summable_inner (𝕜 := ℂ) b (S a)).tsum_eq_zero_add, first,
        inner_zero_right, zero_add, ← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [next]
      change ⟪(conj z)^(n+1), a n⟫ = z * ⟪(conj z)^n, a n⟫
      simp [RCLike.inner_apply, pow_succ]
      ring
    intro onto
    obtain ⟨a, ha⟩ := onto b
    apply bn
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    calc
      ⟪b, b⟫ = ⟪b, S a - z • a⟫ := congrArg (inner ℂ b) ha.symm
      _ = 0 := by rw [inner_sub_right, inner_smul_right, ortho, sub_self]
  refine ⟨eigen, inside, Set.Subset.antisymm ?_ ?_⟩
  · have bound : ‖S‖ ≤ 1 := by
      apply S.opNorm_le_bound zero_le_one
      intro a
      rw [one_mul]
      have ip : ⟪S a, S a⟫ = ⟪a, a⟫ := by
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
          (lp.summable_inner (𝕜 := ℂ) (S a) (S a)).tsum_eq_zero_add]
        simp [first, next]
      have h := congrArg (RCLike.re (K := ℂ)) ip
      simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
      exact le_of_sq_le_sq (by simpa using h.le) (norm_nonneg _)
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact (spectrum.norm_le_norm_of_mem hz).trans bound
  · rw [← closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    apply closure_minimal _ (spectrum.isClosed ℂ S)
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    apply inside z hz
    intro b
    refine ⟨(↑u⁻¹ : E →L[ℂ] E) (-b), ?_⟩
    have h := congrArg (fun T : E →L[ℂ] E => T (-b)) u.val_inv
    rw [hu] at h
    change z • ((↑u⁻¹ : E →L[ℂ] E) (-b)) - S _ = -b at h
    exact neg_injective (by rw [neg_sub]; exact h)
end Arche.Lessons.HilbertSpaces.Shift
