import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Spectral

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Edge

open Filter Finset Spectral
open scoped Topology

noncomputable section

variable {N : ℕ} {a : Fin N → ℝ} {v : Fin N → Fin N → ℝ} {x : ℤ}

/-- A column has squared norm one or, for a missing neighbour, zero. -/
private lemma column_bound (ho : ortho v) (y : ℤ) (c : ℝ) :
    (∑ k, (c * coord (v k) y)^2) ≤ c^2 := by
  by_cases h : 0 ≤ y ∧ y < N
  · simp only [mul_pow, ← mul_sum, total ho h, mul_one, le_refl]
  · have ne : ¬ (0 ≤ y ∧ y.toNat < N) := by omega
    simp [coord, ne, sq_nonneg]

private lemma three (u r s : ℝ) : (u + r + s)^2 ≤ 3 * (u^2 + r^2 + s^2) := by
  nlinarith [sq_nonneg (u - r), sq_nonneg (u - s), sq_nonneg (r - s)]

/-- Square the local recurrence after subtracting the limiting diagonal d. -/
private lemma second (ho : ortho v) (d : ℝ) {D R S : ℝ}
    (he : ∀ k, a k * coord (v k) x = D * coord (v k) x +
      R * coord (v k) (x + 1) + S * coord (v k) (x - 1)) :
    (∑ k, ((a k - d) * coord (v k) x)^2) ≤ 3 * ((D - d)^2 + R^2 + S^2) := by
  calc
    _ ≤ ∑ k, 3 * (((D - d) * coord (v k) x)^2 +
        (R * coord (v k) (x + 1))^2 + (S * coord (v k) (x - 1))^2) := by
      refine sum_le_sum fun k _ => ?_
      have e : (a k - d) * coord (v k) x = (D - d) * coord (v k) x +
          R * coord (v k) (x + 1) + S * coord (v k) (x - 1) := by
        rw [sub_mul, he]
        ring
      rw [e]
      exact three _ _ _
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (column_bound ho _ _) (column_bound ho _ _))
          (column_bound ho _ _)) (by norm_num)

/-- A term on the wrong side of the moving threshold lies at least half the
limiting gap from d. -/
private lemma separated {b d l : ℝ} (h : |l - b| < |d - b| / 2) (u c : ℝ) :
    |(if u ≤ l then c^2 else 0) - (if d < b then 1 else 0) * c^2| * (|d - b| / 2)^2 ≤
      ((u - d) * c)^2 := by
  by_cases h₁ : u ≤ l
  · by_cases h₂ : d < b
    · simp [h₁, h₂, sq_nonneg]
    · have gap : |d - b| / 2 ≤ d - u := by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h₂))] at h ⊢
        linarith [(abs_lt.mp h).2]
      have sqgap : (|d - b| / 2)^2 ≤ (u - d)^2 := by
        rw [← neg_sub d u, neg_sq]
        exact pow_le_pow_left₀ (by positivity) gap 2
      simpa only [h₁, h₂, ↓reduceIte, zero_mul, sub_zero, abs_of_nonneg (sq_nonneg c),
        mul_pow, mul_comm (c^2)] using mul_le_mul_of_nonneg_right sqgap (sq_nonneg c)
  · by_cases h₂ : d < b
    · have gap : |d - b| / 2 ≤ u - d := by
        rw [abs_of_neg (sub_neg.mpr h₂)] at h ⊢
        linarith [(abs_lt.mp h).1]
      have sqgap := pow_le_pow_left₀ (by positivity) gap 2
      simpa only [h₁, h₂, ↓reduceIte, one_mul, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg c),
        mul_pow, mul_comm (c^2)] using mul_le_mul_of_nonneg_right sqgap (sq_nonneg c)
    · simp [h₁, h₂, sq_nonneg]

private lemma error_bound {b d l : ℝ} (h : |l - b| < |d - b| / 2)
    (ho : ortho v) (hx : 0 ≤ x ∧ x < N) {D R S : ℝ}
    (he : ∀ k, a k * coord (v k) x = D * coord (v k) x +
      R * coord (v k) (x + 1) + S * coord (v k) (x - 1)) :
    |share a v x l - (if d < b then 1 else 0)| ≤
      3 * ((D - d)^2 + R^2 + S^2) / (|d - b| / 2)^2 := by
  have pos := (abs_nonneg _).trans_lt h
  apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
  let f (k : Fin N) := (if a k ≤ l then coord (v k) x ^ 2 else 0) -
    (if d < b then 1 else 0) * coord (v k) x ^ 2
  have diff : share a v x l - (if d < b then 1 else 0) = ∑ k, f k := by
    unfold f
    rw [sum_sub_distrib, ← mul_sum, total ho hx, mul_one]
    rfl
  rw [diff]
  calc
    _ ≤ (∑ k, |f k|) * (|d - b| / 2)^2 :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs f univ) (sq_nonneg _)
    _ ≤ ∑ k, ((a k - d) * coord (v k) x)^2 := by
      rw [sum_mul]
      exact sum_le_sum fun k _ => separated h (a k) (coord (v k) x)
    _ ≤ _ := second ho d he

/-- At a boundary with both off-diagonal entries tending to zero, the mass
concentrates at d. Only the central site must be in range. -/
theorem limit {I : Type} {L : Filter I} [L.NeBot] {M : I → ℕ}
    {a : (i : I) → Fin (M i) → ℝ} {v : (i : I) → Fin (M i) → Fin (M i) → ℝ}
    {x : I → ℤ} {D R S : I → ℝ} {d : ℝ}
    (ho : ∀ᶠ i in L, Spectral.ortho (v i))
    (hx : ∀ᶠ i in L, 0 ≤ x i ∧ x i < M i)
    (hd : Tendsto D L (𝓝 d)) (hr : Tendsto R L (𝓝 0)) (hs : Tendsto S L (𝓝 0))
    (he : ∀ᶠ i in L, ∀ k, a i k * coord (v i k) (x i) =
      D i * coord (v i k) (x i) + R i * coord (v i k) (x i + 1) +
        S i * coord (v i k) (x i - 1))
    {lev : I → ℝ} {b : ℝ} (hl : Tendsto lev L (𝓝 b)) (hne : d ≠ b) :
    Tendsto (fun i => Spectral.share (a i) (v i) (x i) (lev i)) L
      (𝓝 (if d < b then 1 else 0)) := by
  have gap : 0 < |d - b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have small : Tendsto (fun i => 3 * ((D i - d)^2 + R i ^ 2 + S i ^ 2) / (|d - b| / 2)^2)
      L (𝓝 0) := by
    simpa using (((((hd.sub_const d).pow 2).add (hr.pow 2)).add (hs.pow 2)).const_mul 3).div_const
      ((|d - b| / 2)^2)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ small
  filter_upwards [ho, hx, he, Metric.tendsto_nhds.mp hl _ gap] with i oi xi ei li
  rw [Real.dist_eq] at li ⊢
  exact error_bound li oi xi ei

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Edge
