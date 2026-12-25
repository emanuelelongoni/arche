import Arche.Developments.TheHeadStart.Claim1
import Arche.Developments.TheHeadStart.Claim2

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.series.rearrangement.the-head-start`, stated in the
section "The head start". The partial sums `S n` of `1 - 1/2 + 1/3 - ⋯` and `F n` of
`1 + 1/3 - 1/2 + 1/5 + 1/7 - 1/4 + ⋯` are those of the claim `m2`, whose certificate shows that the
second has the same terms in another order.
-/

open Filter Topology Finset
open Claim2 (S F friend friend_one friend_two S_two F_three)

/-- `H n = 1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, 1 / (k : ℝ)

theorem H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := by
  rw [H, sum_Icc_succ_top (by omega), H]
  push_cast
  rfl

/-- The even terms up to `1/(2n)` are half of `H n`. -/
theorem evens (n : ℕ) : ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 2) = 1 / 2 * H n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [sum_range_succ, ih, H_succ]
    field_simp

/-- The odd terms up to `1/(2n)` are all terms without the even ones. -/
theorem odds (n : ℕ) : ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 1) = H (2 * n) - 1 / 2 * H n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, H_succ, H_succ, H_succ]
    push_cast
    field_simp
    ring

/-- The claim `m3`. -/
theorem certificate :
    -- the old sum after `2n` terms, written without a minus
    (∀ n, S (2 * n) = H (2 * n) - H n ∧ H (2 * n) - H n = ∑ k ∈ Icc (n + 1) (2 * n), 1 / (k : ℝ)) ∧
    -- the new sum after `3n` terms: the positive and the negative ones, and both together
    (∀ n, ∑ i ∈ range (2 * n), 1 / (2 * (i : ℝ) + 1) = H (4 * n) - 1 / 2 * H (2 * n) ∧
      ∑ i ∈ range n, 1 / (2 * (i : ℝ) + 2) = 1 / 2 * H n ∧
      F (3 * n) = (H (4 * n) - H (2 * n)) + (H (2 * n) - H n) / 2) ∧
    -- the old order has a value `s`, which is more than `1/2`, and the new one has the value `3s/2`
    ∃ s, 1 / 2 < s ∧ Tendsto S atTop (𝓝 s) ∧ Tendsto F atTop (𝓝 (3 / 2 * s)) := by
  have hS (n : ℕ) : S (2 * n) = H (2 * n) - H n := by rw [S_two, odds, evens]; ring
  have hodd (n : ℕ) :
      ∑ i ∈ range (2 * n), 1 / (2 * (i : ℝ) + 1) = H (4 * n) - 1 / 2 * H (2 * n) := by
    rw [odds, show 2 * (2 * n) = 4 * n by ring]
  have hF (n : ℕ) : F (3 * n) = (H (4 * n) - H (2 * n)) + (H (2 * n) - H n) / 2 := by
    rw [F_three, hodd, evens]; ring
  refine ⟨fun n => ⟨hS n, ?_⟩, fun n => ⟨hodd n, evens n, hF n⟩, Real.log 2,
    Claim1.certificate.2.2.2.1, Claim1.certificate.2.2.1, ?_⟩
  · have e (m k : ℕ) : Icc (m + 1) k = Ioc m k := by ext i; simp only [mem_Icc, mem_Ioc]; omega
    rw [H, H, sub_eq_iff_eq_add', e n, e 0, e 0]
    have := sum_Ioc_consecutive (fun k : ℕ => 1 / (k : ℝ)) (Nat.zero_le n)
      (show n ≤ 2 * n by omega)
    exact this.symm
  · have t : Tendsto S atTop (𝓝 (Real.log 2)) := Claim1.certificate.2.2.1
    have two : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
    have third : Tendsto (fun n : ℕ => n / 3) atTop atTop :=
      tendsto_atTop.2 fun m => (eventually_ge_atTop (3 * m)).mono fun n hn => by omega
    -- both brackets go to `s`
    have b2 : Tendsto (fun n => H (2 * n) - H n) atTop (𝓝 (Real.log 2)) :=
      (t.comp two).congr hS
    have b1 : Tendsto (fun n => H (4 * n) - H (2 * n)) atTop (𝓝 (Real.log 2)) :=
      (b2.comp two).congr fun n => by
        rw [Function.comp_apply, show 2 * (2 * n) = 4 * n by ring]
    have main : Tendsto (fun n => F (3 * n)) atTop (𝓝 (3 / 2 * Real.log 2)) := by
      have := b1.add (b2.div_const 2)
      rw [show Real.log 2 + Real.log 2 / 2 = 3 / 2 * Real.log 2 by ring] at this
      exact this.congr fun n => (hF n).symm
    -- between `3n` and `3n + 3` terms nothing much happens
    have small : Tendsto (fun n => F n - F (3 * (n / 3))) atTop (𝓝 0) := by
      have z : Tendsto (fun q : ℕ => 2 * (1 / ((q : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      refine squeeze_zero_norm (fun n => ?_) (z.comp third)
      rw [Function.comp_apply]
      have q0 : (0 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      generalize hq : n / 3 = q at *
      have l1 : 1 / (4 * (q : ℝ) + 1) ≤ 1 / ((q : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have l2 : 1 / (4 * (q : ℝ) + 3) ≤ 1 / ((q : ℝ) + 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have p1 : 0 ≤ 1 / (4 * (q : ℝ) + 1) := by positivity
      have p2 : 0 ≤ 1 / (4 * (q : ℝ) + 3) := by positivity
      have s1 : F (3 * q + 1) = F (3 * q) + 1 / (4 * (q : ℝ) + 1) := by
        rw [F, sum_Icc_succ_top (by omega), friend_one, F]
      have s2 : F (3 * q + 2) = F (3 * q + 1) + 1 / (4 * (q : ℝ) + 3) := by
        rw [F, sum_Icc_succ_top (by omega), friend_two, F]
      rcases show n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 by omega with rfl | rfl | rfl
      · rw [sub_self, norm_zero]; linarith
      · rw [s1, add_sub_cancel_left, Real.norm_of_nonneg p1]; linarith
      · rw [s2, s1, Real.norm_of_nonneg (by linarith)]; linarith
    have := (main.comp third).add small
    rw [add_zero] at this
    exact this.congr fun n => by rw [Function.comp_apply]; ring

end Arche.Developments.TheHeadStart.Claim3
