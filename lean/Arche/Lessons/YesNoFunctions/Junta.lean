import Arche.Lessons.YesNoFunctions.SmallInfluences
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Friedgut's junta theorem: keep the coordinates with large influence. -/
namespace Arche.Lessons.YesNoFunctions.Junta
open Finset hiding inf
open Shared Expansion InfluenceCoefficients

variable {n : ℕ}

/-- The value of `g` at `x` depends only on the coordinates in `J`. -/
def OnlyOn (J : Finset (Fin n)) (g : Cube (Fin n) → ℝ) : Prop :=
  ∀ x y : Cube (Fin n), (∀ i ∈ J, x i = y i) → g x = g y

/-- If the total influence is `0`, the variance is `0` and `f` is constant. -/
lemma constant_of_totalInf {f : Cube (Fin n) → ℝ} (h : totalInf f = 0) (x : Cube (Fin n)) :
    f x = coeff f ∅ := by
  have h1 : ∑ S : Finset (Fin n) with S ≠ ∅, coeff f S ^ 2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    rw [← var_eq, ← h]
    exact var_le_totalInf f
  have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1
  rw [expansion f x, sum_eq_single ∅]
  · simp
  · intro S _ hS
    have := h2 S (mem_filter.2 ⟨mem_univ _, hS⟩)
    rw [pow_eq_zero_iff two_ne_zero] at this
    simp [this]
  · simp

/-! ### Step 1: the number of coordinates kept -/

/-- `d ≤ e^(2d/3)`, by the tangent of the exponential function at `1`. -/
lemma le_exp_two_thirds {d : ℝ} (hd : 0 < d) : d ≤ Real.exp (2 * d / 3) := by
  have h1 : 2 * d / 3 ≤ Real.exp (2 * d / 3 - 1) := by
    linarith [Real.add_one_le_exp (2 * d / 3 - 1)]
  have h2 : Real.exp (2 * d / 3) = Real.exp 1 * Real.exp (2 * d / 3 - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc d = 3 / 2 * (2 * d / 3) := by ring
    _ ≤ Real.exp 1 * Real.exp (2 * d / 3 - 1) := by gcongr
    _ = _ := h2.symm

/-- `d³ 9^d ≤ e^(2d) e^(3d) = e^(5d)`. -/
lemma cube_mul_le {d : ℝ} (hd : 0 < d) : d ^ 3 * 9 ^ d ≤ Real.exp (5 * d) := by
  have h1 : d ^ 3 ≤ Real.exp (2 * d) := by
    calc d ^ 3 ≤ Real.exp (2 * d / 3) ^ 3 := by
          gcongr
          exact le_exp_two_thirds hd
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    calc (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by
          gcongr
          linarith [Real.exp_one_gt_d9]
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  have h2 : (9 : ℝ) ^ d ≤ Real.exp (3 * d) := by
    rw [Real.exp_mul]
    gcongr
  calc d ^ 3 * 9 ^ d ≤ Real.exp (2 * d) * Real.exp (3 * d) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The bound `τ = 9^(-d) / d²`. -/
noncomputable def tau (d : ℝ) : ℝ := 9 ^ (-d) / d ^ 2

lemma tau_pos {d : ℝ} (hd : 0 < d) : 0 < tau d := by unfold tau; positivity

/-- The coordinates whose influence is at least `τ`. -/
noncomputable def kept (f : Cube (Fin n) → ℝ) (d : ℝ) : Finset (Fin n) := {i | tau d ≤ inf i f}

/-- Step 1. The sum of the influences is `I ≤ d`. -/
lemma card_kept {f : Cube (Fin n) → ℝ} {d : ℝ} (hd : 0 < d) (hI : totalInf f ≤ d) :
    (#(kept f d) : ℝ) ≤ Real.exp (5 * d) := by
  have h1 : (#(kept f d) : ℝ) * tau d ≤ totalInf f := by
    calc (#(kept f d) : ℝ) * tau d = ∑ _i ∈ kept f d, tau d := by simp
      _ ≤ ∑ i ∈ kept f d, inf i f := sum_le_sum fun i hi => (mem_filter.1 hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => inf_nonneg i f
  have h2 : d / tau d = d ^ 3 * 9 ^ d := by
    unfold tau
    rw [Real.rpow_neg (by norm_num)]
    field_simp
  calc (#(kept f d) : ℝ) ≤ d / tau d := (le_div_iff₀ (tau_pos hd)).2 (h1.trans hI)
    _ = d ^ 3 * 9 ^ d := h2
    _ ≤ _ := cube_mul_le hd

/-! ### Steps 2 and 3: the coefficients that are cut off -/

/-- Step 2: large sets. -/
lemma large_sets (f : Cube (Fin n) → ℝ) {d : ℝ} (hd : 0 < d) :
    ∑ S : Finset (Fin n) with d < #S, coeff f S ^ 2 ≤ totalInf f / d := by
  rw [le_div_iff₀ hd, sum_mul, totalInf_eq]
  calc ∑ S : Finset (Fin n) with d < #S, coeff f S ^ 2 * d
      ≤ ∑ S : Finset (Fin n) with d < #S, (#S : ℝ) * coeff f S ^ 2 := by
        refine sum_le_sum fun S hS => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (mem_filter.1 hS).2.le (sq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => by positivity

/-- `3^d √τ = 1/d`. -/
lemma three_mul_sqrt_tau {d : ℝ} (hd : 0 < d) : 3 ^ d * √(tau d) = 1 / d := by
  have h : tau d = (3 ^ (-d) / d) ^ 2 := by
    rw [tau, div_pow, show (9 : ℝ) = 3 * 3 by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), pow_two (3 ^ (-d) : ℝ)]
  rw [h, Real.sqrt_sq (by positivity), Real.rpow_neg (by norm_num)]
  field_simp

/-- Step 3: small sets that contain a coordinate outside `J`. -/
lemma small_sets {f : Cube (Fin n) → ℝ} (hf : YesNo f) {d : ℝ} (hd : 0 < d) :
    ∑ S : Finset (Fin n) with (#S : ℝ) ≤ d ∧ ¬ S ⊆ kept f d, coeff f S ^ 2
      ≤ totalInf f / d := by
  let J := kept f d
  have hterm : ∀ (S : Finset (Fin n)) (i : Fin n),
      0 ≤ if i ∈ S ∧ (#S : ℝ) ≤ d then coeff f S ^ 2 else 0 := fun S i => by
    split_ifs
    exacts [sq_nonneg _, le_rfl]
  calc ∑ S : Finset (Fin n) with (#S : ℝ) ≤ d ∧ ¬ S ⊆ J, coeff f S ^ 2
      ≤ ∑ i ∈ univ \ J, ∑ S with i ∈ S ∧ (#S : ℝ) ≤ d, coeff f S ^ 2 := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun S _ => ?_
        split_ifs with h
        · obtain ⟨i, hi, hiJ⟩ := not_subset.1 h.2
          have h1 := single_le_sum (fun i _ => hterm S i) (mem_sdiff.2 ⟨mem_univ i, hiJ⟩)
          simpa only [hi, h.1, and_self, ite_true] using h1
        · exact sum_nonneg fun i _ => hterm S i
    _ ≤ ∑ i ∈ univ \ J, 3 ^ d * inf i f ^ (3 / 2 : ℝ) :=
        sum_le_sum fun i _ => (SmallInfluences.smallInfluences n f hf i).2 d hd.le
    _ ≤ ∑ i ∈ univ \ J, 3 ^ d * √(tau d) * inf i f := by
        refine sum_le_sum fun i hi => ?_
        have h0 := inf_nonneg i f
        have h1 : inf i f ≤ tau d := by
          by_contra h
          exact (mem_sdiff.1 hi).2 (mem_filter.2 ⟨mem_univ i, (not_le.1 h).le⟩)
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.rpow_add_of_nonneg h0 (by norm_num) (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow, mul_assoc]
        gcongr
    _ ≤ 3 ^ d * √(tau d) * totalInf f := by
        rw [← mul_sum]
        gcongr
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => inf_nonneg i f
    _ = totalInf f / d := by rw [three_mul_sqrt_tau hd]; ring

/-! ### Step 4: rounding -/

/-- The part of the expansion with the sets inside `J`. -/
noncomputable def part (f : Cube (Fin n) → ℝ) (J : Finset (Fin n)) (x : Cube (Fin n)) : ℝ :=
  ∑ S with S ⊆ J, coeff f S * chi S x

/-- The sign of that part. -/
noncomputable def rounded (f : Cube (Fin n) → ℝ) (J : Finset (Fin n)) (x : Cube (Fin n)) : ℝ :=
  if 0 ≤ part f J x then 1 else -1

lemma rounded_onlyOn (f : Cube (Fin n) → ℝ) (J : Finset (Fin n)) : OnlyOn J (rounded f J) := by
  intro x y h
  have : part f J x = part f J y := by
    refine sum_congr rfl fun S hS => ?_
    congr 1
    exact prod_congr rfl fun i hi => by rw [h i ((mem_filter.1 hS).2 hi)]
  unfold rounded
  rw [this]

/-- The mean square of what is cut off. -/
lemma mean_sq_rest (f : Cube (Fin n) → ℝ) (J : Finset (Fin n)) :
    mean (fun x => (f x - part f J x) ^ 2) = ∑ S with ¬ S ⊆ J, coeff f S ^ 2 := by
  have h : ∀ x, f x - part f J x = ∑ S, (if ¬ S ⊆ J then coeff f S else 0) * chi S x := by
    intro x
    rw [expansion f x, part, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S ⊆ J <;> simp [hS]
  simp only [pow_two]
  rw [mean_mul_of_expansion h h, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

open Classical in
/-- Step 4: if `f(x) ≠ g(x)`, then `|f(x) - h(x)| ≥ 1`. -/
lemma prob_le {f : Cube (Fin n) → ℝ} (hf : YesNo f) (J : Finset (Fin n)) :
    prob (fun x => f x ≠ rounded f J x) ≤ ∑ S with ¬ S ⊆ J, coeff f S ^ 2 := by
  rw [prob_eq_mean, ← mean_sq_rest]
  refine mean_mono fun x => ?_
  split_ifs with h
  · have h1 : 1 ≤ |f x - part f J x| := by
      unfold rounded at h
      rcases hf x with hx | hx <;> rw [hx] at h ⊢ <;> split_ifs at h with h0
      · exact absurd rfl h
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
      · exact absurd rfl h
    rw [← sq_abs]
    nlinarith
  · exact sq_nonneg _

open Classical in
/-- Certifies `comb.boolean.junta.proof`: a yes-no function agrees, except with probability `ε`,
with a yes-no function of at most `e^(10 I(f)/ε)` coordinates. -/
theorem friedgut (n : ℕ) (f : Cube (Fin n) → ℝ) (hf : YesNo f) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε ≤ 1) :
    ∃ (J : Finset (Fin n)) (g : Cube (Fin n) → ℝ),
      (#J : ℝ) ≤ Real.exp (10 * totalInf f / ε) ∧ YesNo g ∧ OnlyOn J g ∧
      prob (fun x => f x ≠ g x) ≤ ε := by
  have hI0 : 0 ≤ totalInf f := sum_nonneg fun i _ => inf_nonneg i f
  rcases hI0.eq_or_lt with hI | hI
  · refine ⟨∅, f, by simp [Real.exp_nonneg], hf, fun x y _ => ?_, by simp [prob, h0.le]⟩
    rw [constant_of_totalInf hI.symm x, constant_of_totalInf hI.symm y]
  let d := 2 * totalInf f / ε
  have hd : 0 < d := by positivity
  have hId : totalInf f / d = ε / 2 := by
    simp only [d]
    field_simp
  have hle : totalInf f ≤ d := by
    rw [div_eq_iff hd.ne'] at hId
    nlinarith
  refine ⟨kept f d, rounded f (kept f d), ?_, fun x => ?_, rounded_onlyOn f _, ?_⟩
  · refine (card_kept hd hle).trans_eq ?_
    congr 1
    simp only [d]
    ring
  · unfold rounded
    split_ifs <;> simp
  · refine (prob_le hf _).trans ?_
    -- the sets outside `J` are large, or small and not contained in `J`
    have hsplit : ∑ S with ¬ S ⊆ kept f d, coeff f S ^ 2
        ≤ ∑ S : Finset (Fin n) with d < #S, coeff f S ^ 2
          + ∑ S : Finset (Fin n) with (#S : ℝ) ≤ d ∧ ¬ S ⊆ kept f d, coeff f S ^ 2 := by
      simp only [sum_filter]
      rw [← sum_add_distrib]
      refine sum_le_sum fun S _ => ?_
      have := sq_nonneg (coeff f S)
      rcases lt_or_ge d (#S : ℝ) with h | h
      · by_cases hS : S ⊆ kept f d <;> simp [h, hS, this, not_le.2 h]
      · by_cases hS : S ⊆ kept f d <;> simp [h, hS, not_lt.2 h]
    have h2 := large_sets f hd
    have h3 := small_sets hf hd
    rw [hId] at h2 h3
    linarith

end Arche.Lessons.YesNoFunctions.Junta
