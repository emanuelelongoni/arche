import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.contract.picard.one-future`, stated in
the section "Two wrong films".
-/

open Set Filter Topology Function

theorem small_after (k : ℕ) (hk : 25 ≤ k) : (10 : ℝ) ^ k / k.factorial < 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have h : (25 : ℝ) ≤ k := by exact_mod_cast hk
    have e : (10 : ℝ) ^ (k + 1) / (k + 1).factorial = 10 ^ k / k.factorial * (10 / (k + 1)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [e]
    exact (mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))).trans_lt ih

theorem hump (k : ℕ) : (10 : ℝ) ^ k / k.factorial < 2800 := by
  rcases lt_or_ge k 25 with h | h
  · interval_cases k <;> norm_num [Nat.factorial]
  · exact (small_after k h).trans (by norm_num)

/-- The claim `m4`. The films are the continuous functions on `[0,T]`, with the largest distance. -/
theorem certificate :
    (∀ (n : ℕ), 0 < n → ∀ (F : States n → States n) (L : ℝ)
      (_ : ∀ p q, ‖F p - F q‖ ≤ L * ‖p - q‖) (T : ℝ) (_ : 0 ≤ T) (p : States n),
      ∃ S : C(Icc 0 T, States n) → C(Icc 0 T, States n),
        -- `S` is the correction: `(Sx)(t) = p + ∫₀ᵗ F(x(s)) ds`
        (∀ (x : C(Icc 0 T, States n)) (z : ℝ → States n), (∀ t : Icc 0 T, z t = x t) →
          ∀ t : Icc 0 T, S x t = p + ∫ s in (0 : ℝ)..t, F (z s)) ∧
        -- the distance after `k` corrections
        (∀ (x y : C(Icc 0 T, States n)) (D : ℝ), (∀ t, ‖x t - y t‖ ≤ D) →
          ∀ (k : ℕ) (t : Icc 0 T), ‖S^[k] x t - S^[k] y t‖ ≤ (L * t) ^ k / k.factorial * D) ∧
        -- `k!` wins, and some number of corrections together is a contraction
        Tendsto (fun k : ℕ => (L * T) ^ k / k.factorial) atTop (𝓝 0) ∧
        ∃ k : ℕ, 1 ≤ k ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
          ∀ x y, dist (S^[k] x) (S^[k] y) ≤ q * dist x y) ∧
    -- the hump
    (∀ k : ℕ, (10 : ℝ) ^ k / k.factorial < 2800) ∧
    (2700 : ℝ) < 10 ^ 10 / (Nat.factorial 10) ∧
    (1 : ℝ) < 10 ^ 24 / (Nat.factorial 24) ∧
    ∀ k : ℕ, 25 ≤ k → (10 : ℝ) ^ k / k.factorial < 1 := by
  refine ⟨fun n hn F L hF T hT p => ?_, hump, by norm_num [Nat.factorial],
    by norm_num [Nat.factorial], small_after⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hF' : Tame L F := hF
  have hL := hF'.nonneg
  refine ⟨correct hT hF'.continuous p, fun x z hz t => correct_apply hT _ p x z hz t,
    fun x y D h k t => ?_, FloorSemiring.tendsto_pow_div_factorial_atTop _,
    some_iterate_contracts hT hL (correct_step hT hF' p)⟩
  simp only [← dist_eq_norm] at h ⊢
  exact iterate_bound hT hL (correct_step hT hF' p) h k t

end Arche.Developments.OneFuture.Claim4
