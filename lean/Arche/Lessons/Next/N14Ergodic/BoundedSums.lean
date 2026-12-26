import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
The sums `s_n = x + Ux + ⋯ + U^{n-1}x` of a linear map that keeps lengths stay bounded exactly if
`x = y - Uy` for some `y`. The point `y` is the centre of the cloud of the `s_n`: the point where
`limsup ‖s_n - z‖²` is smallest.
-/

open Filter Topology

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.BoundedSums

/-- An upper limit of a bounded sequence of real numbers obeys an inequality that holds for all
its terms. -/
lemma limsup_mid {u v w : ℕ → ℝ} {C d : ℝ} (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, v n ≤ C)
    (hw : ∀ n, w n ≤ C) (h : ∀ n, u n ≤ (v n + w n) / 2 - d) :
    limsup u atTop ≤ (limsup v atTop + limsup w atTop) / 2 - d := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  have bv : IsBoundedUnder (· ≤ ·) atTop v := isBoundedUnder_of ⟨C, hv⟩
  have bw : IsBoundedUnder (· ≤ ·) atTop w := isBoundedUnder_of ⟨C, hw⟩
  have cu : IsCoboundedUnder (· ≤ ·) atTop u :=
    (isBoundedUnder_of ⟨0, hu⟩ : IsBoundedUnder (· ≥ ·) atTop u).isCoboundedUnder_le
  refine limsup_le_of_le cu ?_
  filter_upwards [eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he) bv,
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he) bw] with n h1 h2
  linarith [h n]

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The sum `s_n = x + Ux + ⋯ + U^{n-1}x`. -/
def s (U : H →ₗ[𝕜] H) (x : H) (n : ℕ) : H := ∑ i ∈ Finset.range n, (U ^ i) x

/-- The motion `Φ(z) = x + Uz`. -/
def Φ (U : H →ₗ[𝕜] H) (x z : H) : H := x + U z

/-- The function `r(z) = limsup ‖s_n - z‖²`. -/
def r (U : H →ₗ[𝕜] H) (x z : H) : ℝ := limsup (fun n => ‖s U x n - z‖ ^ 2) atTop

variable {U : H →ₗ[𝕜] H} {x : H}

lemma norm_pow (hU : ∀ z, ‖U z‖ = ‖z‖) (n : ℕ) (z : H) : ‖(U ^ n) z‖ = ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, hU, ih]

/-- Step 1: the sum of a difference is `y - U^n y`. -/
lemma telescope (y : H) (n : ℕ) : s U (y - U y) n = y - (U ^ n) y := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    rw [s, Finset.sum_range_succ, ← s, ih, map_sub, pow_succ, mul_apply_eq_comp]
    abel

/-- Step 1: (b) implies (a), with the bound `2‖y‖`. -/
lemma bounded (hU : ∀ z, ‖U z‖ = ‖z‖) (y : H) (n : ℕ) : ‖s U (y - U y) n‖ ≤ 2 * ‖y‖ := by
  rw [telescope]
  linarith [norm_sub_le y ((U ^ n) y), norm_pow hU n y]

/-- Step 2: `Φ` keeps distances. -/
lemma Φ_dist (hU : ∀ z, ‖U z‖ = ‖z‖) (z w : H) : ‖Φ U x z - Φ U x w‖ = ‖z - w‖ := by
  rw [Φ, Φ, add_sub_add_left_eq_sub, ← map_sub, hU]

/-- Step 2: `Φ(s_n) = s_{n+1}`. -/
lemma Φ_s (n : ℕ) : Φ U x (s U x n) = s U x (n + 1) := by
  rw [s, s, Finset.sum_range_succ', Φ, map_sum, add_comm]
  simp [pow_succ']

variable {B : ℝ}

lemma sq_le (hB : ∀ n, ‖s U x n‖ ≤ B) (z : H) (n : ℕ) : ‖s U x n - z‖ ^ 2 ≤ (B + ‖z‖) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hB n])) 2

lemma r_nonneg (hB : ∀ n, ‖s U x n‖ ≤ B) (z : H) : 0 ≤ r U x z :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => sq_nonneg _)
    (isBoundedUnder_of ⟨_, sq_le hB z⟩)

/-- Step 3: how much `r` changes from `z` to `w`. -/
lemma r_change (hB : ∀ n, ‖s U x n‖ ≤ B) (z w : H) :
    r U x w ≤ r U x z + ‖z - w‖ * (2 * (B + ‖z‖) + ‖z - w‖) := by
  have h := limsup_mid (d := -(‖z - w‖ * (2 * (B + ‖z‖) + ‖z - w‖)))
    (fun n => sq_nonneg ‖s U x n - w‖) (sq_le hB z) (sq_le hB z) fun n => by
      have h1 : ‖s U x n - w‖ ≤ ‖s U x n - z‖ + ‖z - w‖ := by
        linarith [abs_le.1 (abs_norm_sub_norm_le (s U x n - w) (s U x n - z)),
          (by rw [sub_sub_sub_cancel_left] : ‖s U x n - w - (s U x n - z)‖ = ‖z - w‖)]
      have h2 : ‖s U x n - z‖ ≤ B + ‖z‖ := (norm_sub_le _ _).trans (by linarith [hB n])
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, norm_nonneg (z - w),
        mul_le_mul_of_nonneg_left h2 (norm_nonneg (z - w))]
  unfold r
  linarith

/-- Step 3: `r` is continuous. -/
lemma r_cont (hB : ∀ n, ‖s U x n‖ ≤ B) : Continuous (r U x) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have lo : Tendsto (fun w => r U x z - ‖w - z‖ * (2 * (B + ‖w‖) + ‖w - z‖)) (𝓝 z) (𝓝 (r U x z)) := by
    have : Continuous fun w : H => r U x z - ‖w - z‖ * (2 * (B + ‖w‖) + ‖w - z‖) := by fun_prop
    simpa using this.tendsto z
  have hi : Tendsto (fun w => r U x z + ‖z - w‖ * (2 * (B + ‖z‖) + ‖z - w‖)) (𝓝 z) (𝓝 (r U x z)) := by
    have : Continuous fun w : H => r U x z + ‖z - w‖ * (2 * (B + ‖z‖) + ‖z - w‖) := by fun_prop
    simpa using this.tendsto z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun w => by linarith [r_change hB w z]) (fun w => r_change hB z w)

/-- Step 3: the parallelogram identity for `a - z` and `a - w`. -/
lemma parallelogram (a z w : H) : ‖a - (2 : 𝕜)⁻¹ • (z + w)‖ ^ 2
    = (‖a - z‖ ^ 2 + ‖a - w‖ ^ 2) / 2 - ‖z - w‖ ^ 2 / 4 := by
  have h := parallelogram_law_with_norm 𝕜 (a - z) (a - w)
  have e1 : a - z + (a - w) = (2 : 𝕜) • (a - (2 : 𝕜)⁻¹ • (z + w)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, two_smul]; abel
  have e2 : ‖a - z - (a - w)‖ = ‖z - w‖ := by rw [sub_sub_sub_cancel_left, norm_sub_rev]
  rw [e1, e2, norm_smul, RCLike.norm_two] at h
  nlinarith

/-- Step 3: `r((z+w)/2) ≤ (r(z)+r(w))/2 - ‖z-w‖²/4`. -/
lemma r_mid (hB : ∀ n, ‖s U x n‖ ≤ B) (z w : H) : r U x ((2 : 𝕜)⁻¹ • (z + w))
    ≤ (r U x z + r U x w) / 2 - ‖z - w‖ ^ 2 / 4 :=
  limsup_mid (C := max ((B + ‖z‖) ^ 2) ((B + ‖w‖) ^ 2)) (fun _ => sq_nonneg _)
    (fun n => (sq_le hB z n).trans (le_max_left _ _))
    (fun n => (sq_le hB w n).trans (le_max_right _ _))
    fun n => (parallelogram (𝕜 := 𝕜) (s U x n) z w).le

/-- Step 3: `r` has a smallest value and takes it at exactly one point. -/
lemma centre [CompleteSpace H] (hB : ∀ n, ‖s U x n‖ ≤ B) :
    ∃ c, (∀ z, r U x c ≤ r U x z) ∧ ∀ z, r U x z = r U x c → z = c := by
  let m := ⨅ z, r U x z
  have bdd : BddBelow (Set.range (r U x)) := ⟨0, by rintro _ ⟨z, rfl⟩; exact r_nonneg hB z⟩
  have hm : ∀ z, m ≤ r U x z := ciInf_le bdd
  have near : ∀ z w, ‖z - w‖ ^ 2 ≤ 2 * (r U x z - m) + 2 * (r U x w - m) := fun z w => by
    linarith [r_mid hB z w, hm ((2 : 𝕜)⁻¹ • (z + w))]
  choose z hz using fun k : ℕ => exists_lt_of_ciInf_lt
    (lt_add_of_pos_right m (Nat.one_div_pos_of_nat (α := ℝ) (n := k)))
  have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have cau : CauchySeq z := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => √(4 * (1 / ((N : ℝ) + 1)))) ?_ ?_
    · intro k l N hk hl
      rw [dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ?_
      have a := Nat.one_div_le_one_div (α := ℝ) hk
      have b := Nat.one_div_le_one_div (α := ℝ) hl
      linarith [near (z k) (z l), hz k, hz l]
    · simpa using (t0.const_mul 4).sqrt
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete cau
  have rc : r U x c = m := by
    refine le_antisymm ?_ (hm c)
    have up : Tendsto (fun k : ℕ => m + 1 / ((k : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using t0.const_add m
    exact le_of_tendsto_of_tendsto' (((r_cont hB).tendsto c).comp hc) up fun k => (hz k).le
  refine ⟨c, fun z => rc ▸ hm z, fun z h => ?_⟩
  have := near z c
  rw [h, rc, sub_self] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (z - c)]))

/-- Step 4: `r(Φ(z)) = r(z)`. -/
lemma r_Φ (hU : ∀ z, ‖U z‖ = ‖z‖) (z : H) : r U x (Φ U x z) = r U x z := by
  rw [r, ← limsup_nat_add _ 1]
  simp only [← Φ_s, Φ_dist hU]
  rfl

/-- `ana.orbit-means.bounded-sums.proof`. The sums `x + Ux + ⋯ + U^{n-1}x` stay bounded exactly if
`x = y - Uy` for some `y`. -/
theorem bounded_sums [CompleteSpace H] (U : H →ₗ[𝕜] H) (hU : ∀ z, ‖U z‖ = ‖z‖) (x : H) :
    (∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → ‖∑ i ∈ Finset.range n, (U ^ i) x‖ ≤ B) ↔ ∃ y, x = y - U y := by
  constructor
  · rintro ⟨B, h⟩
    have hB : ∀ n, ‖s U x n‖ ≤ B := by
      intro n
      rcases n.eq_zero_or_pos with rfl | hn
      · simpa [s] using (norm_nonneg _).trans (h 1 le_rfl)
      · exact h n hn
    obtain ⟨c, -, uniq⟩ := centre hB
    have fix : Φ U x c = c := uniq _ (r_Φ hU c)
    exact ⟨c, eq_sub_of_add_eq fix⟩
  · rintro ⟨y, rfl⟩
    exact ⟨2 * ‖y‖, fun n _ => bounded hU y n⟩

/-- The remark: if `U^m = 1` and the sums stay bounded, the average of `s_1, …, s_m` is a centre. -/
theorem finite_centre (hx : ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → ‖s U x n‖ ≤ B) {m : ℕ} (hm : 0 < m)
    (hp : U ^ m = 1) :
    let c := (m : 𝕜)⁻¹ • ∑ j ∈ Finset.range m, s U x (j + 1)
    x = c - U c := by
  obtain ⟨B, hB⟩ := hx
  have per (n : ℕ) : s U x (n + m) = s U x n + s U x m := by
    rw [s, add_comm n m, Finset.sum_range_add, add_comm, s, s]
    simp [pow_add, hp]
  have mul (k : ℕ) : s U x (k * m) = (k : 𝕜) • s U x m := by
    induction k with
    | zero => simp [s]
    | succ k ih => rw [Nat.succ_mul, per, ih]; push_cast; rw [add_smul, one_smul]
  have zero : s U x m = 0 := by
    by_contra h
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (B / ‖s U x m‖))
    have k0 : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
    have := hB (k * m) (Nat.mul_pos k0 hm)
    rw [mul, norm_smul, RCLike.norm_natCast] at this
    have h2 := (div_lt_iff₀ (norm_pos_iff.2 h)).1 ((le_max_right _ _).trans_lt hk)
    linarith
  intro c
  have shift : ∑ j ∈ Finset.range m, s U x (j + 1 + 1) = ∑ j ∈ Finset.range m, s U x (j + 1) := by
    have a := Finset.sum_range_succ (fun j => s U x (j + 1)) m
    have b := Finset.sum_range_succ' (fun j => s U x (j + 1)) m
    rw [add_comm m 1, per, zero, add_zero, add_comm 1 m] at a
    exact add_right_cancel (b.symm.trans a)
  have m0 : (m : 𝕜) ≠ 0 := by exact_mod_cast hm.ne'
  have e : Φ U x c = c := by
    have : (m : 𝕜) • Φ U x c = (m : 𝕜) • c := by
      simp only [Φ, c, map_smul, map_sum, smul_add, smul_smul, mul_inv_cancel₀ m0, one_smul]
      have k : (m : 𝕜) • x = ∑ _j ∈ Finset.range m, x := by
        rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
      rw [← shift, k, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Φ_s (j + 1)
    exact smul_right_injective H m0 this
  exact eq_sub_of_add_eq e

end Arche.Lessons.Next.N14Ergodic.BoundedSums
