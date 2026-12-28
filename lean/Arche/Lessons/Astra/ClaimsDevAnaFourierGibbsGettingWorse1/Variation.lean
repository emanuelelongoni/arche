import Arche.Lessons.FourierPointwise.Jordan

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Variation

open Set _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise.Shared (D)

noncomputable section

def oscillation (t : ℝ) := Real.sqrt |t| * Real.sin (1/t)

private def x (n : ℕ) : ℝ := 1 / (π/2 + n*π)

private lemma xpos (n : ℕ) : 0 < x n := by unfold x; positivity

private lemma anti : Antitone x := by
  intro n m h
  unfold x
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) Real.pi_pos.le))

private lemma peak (n : ℕ) : oscillation (x n) = (-1 : ℝ)^n * Real.sqrt (x n) := by
  rw [oscillation, abs_of_pos (xpos n), show 1 / x n = π/2 + n*π by simp [x],
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, mul_comm]

private lemma height (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ π * |oscillation (x n) - oscillation (x (n+1))| := by
  have eq : oscillation (x n) - oscillation (x (n+1)) =
      (-1 : ℝ)^n * (Real.sqrt (x n) + Real.sqrt (x (n+1))) := by
    rw [peak, peak, pow_succ]
    ring
  rw [eq, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]
  have h : x n ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < π/2 + n*π)).mpr
    linarith [Real.pi_gt_three, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.pi_pos.le]
  calc
    _ ≤ π * x n := by
      unfold x
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [Real.pi_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.le_sqrt_self_iff.mpr h).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
      Real.pi_pos.le

/-- The drops of a decreasing sequence with a lower bound telescope. -/
private lemma drops {r : ℝ} (u : ℕ → ℝ) (hu : Antitone u)
    (mem : ∀ k, u k ∈ Icc (-r) r) (v : ℝ → ℝ) (hv : MonotoneOn v (Icc (-r) r)) :
    Summable (fun k => v (u k) - v (u (k+1))) := by
  refine summable_of_sum_range_le (c := v (u 0) - v (-r))
    (fun k => sub_nonneg.mpr (hv (mem _) (mem _) (hu (Nat.le_succ k)))) ?_
  intro m
  rw [Finset.sum_range_sub' (fun k => v (u k))]
  exact sub_le_sub_left (hv ⟨le_rfl, (mem m).1.trans (mem m).2⟩ (mem m) (mem m).1) _

private lemma unbounded {r : ℝ} (hr : 0 < r) :
    ¬ BoundedVariationOn oscillation (Icc (-r) r) := by
  intro h
  obtain ⟨v, w, hv, hw, he⟩ := Arche.Lessons.FourierPointwise.Jordan.split (by linarith) h
  obtain ⟨N, hn⟩ := exists_nat_gt (1 / r / π)
  have hN : x N ≤ r := by
    rw [x, div_le_iff₀ (by positivity)]
    have h' := (div_lt_iff₀ Real.pi_pos).mp hn
    have h'' := (div_lt_iff₀ hr).mp h'
    nlinarith [mul_pos hr Real.pi_pos]
  let u := fun k : ℕ => x (k+N)
  have hu : Antitone u := fun _ _ h => anti (Nat.add_le_add_right h N)
  have mem : ∀ k, u k ∈ Icc (-r) r := fun k =>
    ⟨(neg_nonpos.mpr hr.le).trans (xpos _).le, (anti (Nat.le_add_left N k)).trans hN⟩
  have hd : Summable (fun k => oscillation (x k) - oscillation (x (k+1))) := by
    rw [← summable_nat_add_iff N]
    refine ((drops u hu mem v hv).sub (drops u hu mem w hw)).congr ?_
    intro k
    dsimp [u]
    rw [he, he, show k+1+N = k+N+1 by omega]
    ring
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (hd.norm.mul_left π)
  intro k
  simpa only [Nat.cast_add, Nat.cast_one, Real.norm_eq_abs] using height k

theorem certificate :
    (∀ (g : ℝ → ℝ) (δ ε : ℝ), 0 < δ → δ ≤ 1/2 → MonotoneOn g (Ioc 0 δ) →
      (∀ t ∈ Ioc 0 δ, 0 ≤ g t ∧ g t ≤ ε) →
      IntervalIntegrable g volume 0 δ ∧ ∀ N : ℕ, |∫ t in (0:ℝ)..δ, g t * D N t| ≤ ε) ∧
    oscillation 0 = 0 ∧ ∀ r : ℝ, 0 < r → ¬ BoundedVariationOn oscillation (Icc (-r) r) :=
  ⟨fun _ _ _ h0 h1 hg rg => Arche.Lessons.FourierPointwise.Jordan.steps hg h0 h1 rg,
    by simp [oscillation], fun _ hr => unbounded hr⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Variation
