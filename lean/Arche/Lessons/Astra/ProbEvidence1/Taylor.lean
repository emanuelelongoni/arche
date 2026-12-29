import Mathlib

open Set Filter
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ProbEvidence1.Taylor

variable {S : Type*} {ℓ : ℝ → S → ℝ} {K : S → ℝ} {X : ℕ → S} {θ₀ δ I k t : ℝ} {n : ℕ}

def score (ℓ : ℝ → S → ℝ) (X : ℕ → S) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, deriv (fun s => ℓ s (X i)) t

def average (g : S → ℝ) (X : ℕ → S) (n : ℕ) := (∑ i ∈ Finset.range n, g (X i)) / n

private lemma single (f : ℝ → ℝ) (M : ℝ)
    (smooth : ∀ s ∈ Icc (θ₀-δ) (θ₀+δ), ContDiffAt ℝ 3 f s)
    (hK : ∀ s ∈ Icc (θ₀-δ) (θ₀+δ), |iteratedDeriv 3 f s| ≤ M)
    (ht : |t - θ₀| ≤ δ) :
    |deriv f t - deriv f θ₀ - (t - θ₀) * iteratedDeriv 2 f θ₀| ≤ (t - θ₀)^2 / 2 * M := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have h₀ : θ₀ ∈ Icc (θ₀-δ) (θ₀+δ) := ⟨by linarith, by linarith⟩
  have sub : uIcc θ₀ t ⊆ Icc (θ₀-δ) (θ₀+δ) := uIcc_subset_Icc h₀ ⟨by linarith, by linarith⟩
  by_cases he : θ₀ = t
  · simp [he]
  have h (s) (hs : s ∈ Icc (θ₀-δ) (θ₀+δ)) : ContDiffAt ℝ 2 (deriv f) s :=
    (smooth s hs).derivWithin (by norm_num)
  obtain ⟨z,hz,hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (f := deriv f) he (fun s hs => (h s (sub hs)).contDiffWithinAt)
  have hw := ((h θ₀ h₀).differentiableAt (by norm_num)).derivWithin
    (uniqueDiffOn_uIcc he _ left_mem_uIcc)
  rw [show (1 : ℕ) = 0+1 from rfl, taylorWithinEval_succ] at hrem
  norm_num [Nat.factorial, iteratedDerivWithin_one, hw, iteratedDeriv_succ, smul_eq_mul] at hrem
  have bound := hK z (sub (Ioo_subset_Icc_self hz))
  rw [show deriv f t - deriv f θ₀ - (t - θ₀) * iteratedDeriv 2 f θ₀ =
      (t - θ₀)^2 / 2 * iteratedDeriv 3 f z by
    norm_num [iteratedDeriv_succ]
    linarith, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t - θ₀)^2 / 2)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

variable (smooth : ∀ i, ∀ t ∈ Icc (θ₀-δ) (θ₀+δ), ContDiffAt ℝ 3 (fun s => ℓ s (X i)) t)
  (hK : ∀ i, ∀ t ∈ Icc (θ₀-δ) (θ₀+δ), |iteratedDeriv 3 (fun s => ℓ s (X i)) t| ≤ K (X i))
include smooth hK

theorem taylor (hn : 0 < n) (ht : |t - θ₀| ≤ δ) :
    |score ℓ X n t / n - average (fun x => deriv (fun s => ℓ s x) θ₀) X n -
      (t - θ₀) * average (fun x => iteratedDeriv 2 (fun s => ℓ s x) θ₀) X n| ≤
      (t - θ₀)^2 / 2 * average K X n := by
  unfold score average
  rw [← mul_div_assoc, ← sub_div, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    single _ _ (smooth i) (hK i) ht)

theorem roots (hδ : 0 < δ) (hI : 0 < I)
    (hA : Tendsto (average (fun x => deriv (fun s => ℓ s x) θ₀) X) atTop (𝓝 0))
    (hB : Tendsto (average (fun x => iteratedDeriv 2 (fun s => ℓ s x) θ₀) X) atTop (𝓝 (-I)))
    (hC : Tendsto (average K X) atTop (𝓝 k)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ t ∈ Icc (θ₀-δ) (θ₀+δ), |t-θ₀| < η ∧ score ℓ X n t = 0 := by
  obtain ⟨r,hr,hu⟩ := exists_between (show 0 < min δ (min η (I / (|k| + 1))) by positivity)
  obtain ⟨hrδ,hrη,hk⟩ := (show r < δ ∧ r < η ∧ r < I / (|k|+1) by
    simpa only [lt_min_iff] using hu)
  have hrk : r * k < I :=
    (mul_le_mul_of_nonneg_left (show k ≤ |k|+1 by linarith [le_abs_self k]) hr.le).trans_lt
      ((lt_div_iff₀ (by positivity)).mp hk)
  have hpos : 0 < 0 - r*(-I) - r^2/2*k := by
    nlinarith [mul_lt_mul_of_pos_left hrk hr]
  have hneg : 0 + r*(-I) + r^2/2*k < 0 := by linarith
  have hp := ((hA.sub (hB.const_mul r)).sub (hC.const_mul (r^2/2))).eventually
    (lt_mem_nhds hpos)
  have hm := ((hA.add (hB.const_mul r)).add (hC.const_mul (r^2/2))).eventually
    (gt_mem_nhds hneg)
  filter_upwards [hp,hm,eventually_gt_atTop 0] with n hn₁ hn₂ hn
  change 0 < _ - _ - _ at hn₁
  change _ + _ + _ < 0 at hn₂
  have left := (abs_le.mp (taylor smooth hK hn
    (t := θ₀-r) (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hr]; exact hrδ.le))).1
  have right := (abs_le.mp (taylor smooth hK hn
    (t := θ₀+r) (by rw [add_sub_cancel_left, abs_of_pos hr]; exact hrδ.le))).2
  rw [show θ₀-r-θ₀ = -r by ring] at left
  rw [add_sub_cancel_left] at right
  have hl : 0 ≤ score ℓ X n (θ₀-r) := by
    have e : 0 < score ℓ X n (θ₀-r) / n := by linarith
    rw [lt_div_iff₀ (by positivity), zero_mul] at e
    exact e.le
  have hu : score ℓ X n (θ₀+r) ≤ 0 := by
    have e : score ℓ X n (θ₀+r) / n < 0 := by linarith
    rw [div_lt_iff₀ (by positivity), zero_mul] at e
    exact e.le
  have sub : Icc (θ₀-r) (θ₀+r) ⊆ Icc (θ₀-δ) (θ₀+δ) := Icc_subset_Icc
    (by linarith) (by linarith)
  have cont : ContinuousOn (score ℓ X n) (Icc (θ₀-r) (θ₀+r)) := by
    unfold score
    refine continuousOn_finsetSum _ fun i _ s hs => ?_
    exact ((smooth i s (sub hs)).derivWithin (m := 2)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by linarith) cont (show 0 ∈ _ from ⟨hu,hl⟩)
  exact ⟨t,sub ht,abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩,he⟩

end Arche.Lessons.Astra.ProbEvidence1.Taylor
