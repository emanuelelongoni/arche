import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Arche.Lessons.Hypergeometric.SharedB

namespace Arche.Lessons.Hypergeometric.Gauss
open Finset SharedB Filter Topology Complex

noncomputable section

/-- The sequence whose limit is `1/Γ(z)`. -/
def recip (z : ℂ) (n : ℕ) : ℂ := (∏ j ∈ range (n+1), (z+j)) / (n.factorial * (n:ℂ)^z)

/-- `(z)_n / ((n-1)! n^z)`, written with `n/n!` for `1/(n-1)!`. -/
private def P (z : ℂ) (n : ℕ) : ℂ := rise z n * (n / n.factorial) / (n:ℂ)^z

/-- The term with the number `k` of the series. -/
def t (a b c : ℂ) (k : ℕ) : ℂ := rise a k * rise b k / (rise c k * k.factorial)

private lemma fact (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero

/-! ### Step 1 -/

/-- Step 1. The limit exists for all complex `z`; it is the reciprocal of the Gamma function,
which Mathlib puts equal to 0 at `0, -1, -2, …`. -/
private lemma limit (z : ℂ) : Tendsto (recip z) atTop (𝓝 (Gamma z)⁻¹) := by
  by_cases h : ∃ m : ℕ, z = -m
  · obtain ⟨m, rfl⟩ := h
    rw [Gamma_neg_nat_eq_zero, inv_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [recip, prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hn)) (by simp), zero_div]
  · push Not at h
    refine ((GammaSeq_tendsto_Gamma z).inv₀ (Gamma_ne_zero h)).congr fun n => ?_
    rw [GammaSeq, inv_div, recip, mul_comm ((n:ℂ)^z)]

private lemma vanishes (z : ℂ) : (Gamma z)⁻¹ = 0 ↔ ∃ m : ℕ, z = -m := by
  rw [inv_eq_zero, Gamma_eq_zero_iff]

private lemma large (z : ℂ) : Tendsto (fun n : ℕ => ‖z + n‖) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => z.re + n)
  · intro n
    simpa using re_le_norm (z+n)
  · exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

private lemma small (z : ℂ) : Tendsto (fun n : ℕ => (z + n)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (large z).inv_tendsto_atTop.congr fun n => (norm_inv _).symm

/-- Step 1, the last remark: `(z)_n / ((n-1)! n^z) → 1/Γ(z)`, because `(z+n)/n → 1`. -/
private lemma limitP (z : ℂ) : Tendsto (P z) atTop (𝓝 (Gamma z)⁻¹) := by
  have one : Tendsto (fun n : ℕ => 1 - z * (z+n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ))).sub ((small z).const_mul z)
  have := (limit z).mul one
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [(large z).eventually_gt_atTop 0] with n hn
  have hn : z + n ≠ 0 := norm_pos_iff.mp hn
  rw [recip, P, prod_range_succ, rise]
  field_simp
  ring

/-! ### Step 2 -/

section
variable {a b c : ℂ}

/-- The lower parameter is none of `0, -1, -2, …`. -/
def Good (c : ℂ) : Prop := ∀ m : ℕ, c ≠ -m

private lemma Good.ne (hc : Good c) (m : ℕ) : c + m ≠ 0 := fun h => hc m (eq_neg_of_add_eq_zero_left h)

private lemma Good.rise (hc : Good c) (k : ℕ) : rise c k ≠ 0 := rise_ne_zero.mpr fun i _ => hc i

private lemma Good.shift (hc : Good c) (m : ℕ) : Good (c+m) := by
  intro j h
  apply hc.ne (m+j)
  push_cast
  linear_combination h

private lemma form (hc : Good c) {k : ℕ} (hk : 0 < k) :
    t a b c k = P a k * P b k / P c k * ((k:ℂ)^(a+b-c) / k) := by
  have h0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ha : (k:ℂ)^a ≠ 0 := by simp [cpow_eq_zero_iff, h0]
  have hb : (k:ℂ)^b ≠ 0 := by simp [cpow_eq_zero_iff, h0]
  have hc' : (k:ℂ)^c ≠ 0 := by simp [cpow_eq_zero_iff, h0]
  have := fact k
  have := hc.rise k
  rw [t, P, P, P, cpow_sub _ _ h0, cpow_add _ _ h0]
  field_simp

/-- Step 2. The size of the terms. -/
private lemma size (hc : Good c) (a b : ℂ) :
    ∃ C : ℝ, ∀ k : ℕ, 0 < k → ‖t a b c k‖ ≤ C * (k:ℝ)^(-1-(c-a-b).re) := by
  have ne : (Gamma c)⁻¹ ≠ 0 := inv_ne_zero (Gamma_ne_zero hc)
  have conv := (((limitP a).mul (limitP b)).div (limitP c) ne).norm
  obtain ⟨C, hC⟩ := conv.bddAbove_range
  refine ⟨C, fun k hk => ?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have power : ‖(k:ℂ)^(a+b-c) / k‖ = (k:ℝ)^(-1-(c-a-b).re) := by
    rw [norm_div, norm_natCast_cpow_of_pos hk, norm_natCast,
      show -1-(c-a-b).re = (a+b-c).re - 1 by simp; ring, Real.rpow_sub_one hk'.ne']
  rw [form hc hk, norm_mul, power]
  exact mul_le_mul_of_nonneg_right (hC ⟨k, rfl⟩) (Real.rpow_nonneg hk'.le _)

/-- Step 2. Absolute convergence. -/
private lemma converges (hc : Good c) (h : 0 < (c-a-b).re) : Summable fun k => ‖t a b c k‖ := by
  obtain ⟨C, hC⟩ := size hc a b
  rw [← summable_nat_add_iff 1]
  have s : Summable fun k : ℕ => C * (k:ℝ)^(-1-(c-a-b).re) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hC (k+1) k.succ_pos)
    ((summable_nat_add_iff 1).mpr s)

/-- Step 2. `k t_k(c) → 0`. -/
private lemma boundary (hc : Good c) (h : 0 < (c-a-b).re) :
    Tendsto (fun k : ℕ => (k:ℂ) * t a b c k) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := size hc a b
  have lim : Tendsto (fun k : ℕ => C * (k:ℝ)^(-(c-a-b).re)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop h).comp tendsto_natCast_atTop_atTop).const_mul C
  apply squeeze_zero_norm' _ lim
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [norm_mul, norm_natCast]
  calc _ ≤ (k:ℝ) * (C * (k:ℝ)^(-1-(c-a-b).re)) := mul_le_mul_of_nonneg_left (hC k hk) hk'.le
    _ = _ := by
      rw [show -1-(c-a-b).re = -(c-a-b).re - 1 by ring, Real.rpow_sub_one hk'.ne']
      field_simp

/-! ### Step 3 -/

/-- The sum of the series. -/
private def S (a b c : ℂ) : ℂ := ∑' k, t a b c k

/-- Step 3, the claim for one `k`. -/
private lemma difference (hc : Good c) (a b : ℂ) (k : ℕ) :
    c*(c-a-b) * t a b c k - (c-a)*(c-b) * t a b (c+1) k =
      c * (k * t a b c k) - c * ((k+1:ℕ) * t a b c (k+1)) := by
  have h0 : c ≠ 0 := by simpa using hc.ne 0
  have hk := hc.ne k
  have hr := hc.rise k
  have hf := fact k
  have hs : (k:ℂ)+1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have raised : t a b (c+1) k = c/(c+k) * t a b c k := by
    have e : rise (c+1) k = rise c k * (c+k) / c := by
      rw [eq_div_iff h0, ← rise_succ, rise_succ', mul_comm]
    rw [t, t, e]
    field_simp
  have next : ((k+1:ℕ):ℂ) * t a b c (k+1) = (a+k)*(b+k)/(c+k) * t a b c k := by
    rw [t, t, rise_succ, rise_succ, rise_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have poly : (c-a-b)*(c+k) - (c-a)*(c-b) = k*(c+k) - (a+k)*(b+k) := by ring
  rw [raised, next]
  field_simp
  linear_combination t a b c k * poly

/-- Step 3. From `c` to `c+1`. -/
private lemma raise (hc : Good c) (h : 0 < (c-a-b).re) :
    c*(c-a-b) * S a b c = (c-a)*(c-b) * S a b (c+1) := by
  have hc1 : Good (c+1) := by simpa using hc.shift 1
  have h1 : 0 < (c+1-a-b).re := by
    have : (c+1-a-b).re = (c-a-b).re + 1 := by simp; ring
    linarith
  have s0 := (converges hc h).of_norm.hasSum.tendsto_sum_nat.const_mul (c*(c-a-b))
  have s1 := (converges hc1 h1).of_norm.hasSum.tendsto_sum_nat.const_mul ((c-a)*(c-b))
  have left := s0.sub s1
  have right : Tendsto (fun N : ℕ => -(c * (N * t a b c N))) atTop (𝓝 0) := by
    simpa using ((boundary hc h).const_mul c).neg
  have same (N : ℕ) : -(c * (N * t a b c N)) = c*(c-a-b) * ∑ k ∈ range N, t a b c k -
      (c-a)*(c-b) * ∑ k ∈ range N, t a b (c+1) k := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_congr rfl fun k _ => difference hc a b k,
      sum_range_sub' (fun k : ℕ => c * (k * t a b c k))]
    simp
  exact sub_eq_zero.mp (tendsto_nhds_unique left (right.congr same))

/-! ### Step 4 -/

/-- A number in the right half plane gets larger if a number `r ≥ 0` is added. -/
private lemma farther {w : ℂ} (hw : 0 < w.re) {r : ℝ} (hr : 0 ≤ r) : ‖w‖ ≤ ‖w + r‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

/-- Step 4. `S(c+m) → 1`. -/
private lemma tail (hc : Good c) (h : 0 < (c-a-b).re) :
    Tendsto (fun m : ℕ => S a b (c+m)) atTop (𝓝 1) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (-c.re)
  have h₀ : 0 < (c+m₀-a-b).re := by
    have e : (c+m₀-a-b).re = (c-a-b).re + m₀ := by simp; ring
    have := (Nat.cast_nonneg m₀ : (0:ℝ) ≤ m₀)
    linarith
  -- for each fixed k the terms converge
  have each (k : ℕ) : Tendsto (fun m : ℕ => t a b (c+m) k) atTop (𝓝 (if k = 0 then 1 else 0)) := by
    rcases k with _ | k
    · simp [t]
    · have inv : Tendsto (fun m : ℕ => ∏ i ∈ range (k+1), (c+m+i)⁻¹) atTop (𝓝 0) := by
        have := tendsto_finsetProd (range (k+1)) fun i _ => small (c+(i:ℕ))
        rw [prod_const, card_range, zero_pow k.succ_ne_zero] at this
        exact this.congr fun m => prod_congr rfl fun i _ => by rw [add_right_comm]
      have := inv.const_mul (rise a (k+1) * rise b (k+1) / (k+1).factorial)
      rw [mul_zero] at this
      rw [ite_eq_right k.succ_ne_zero]
      refine this.congr fun m => ?_
      rw [t, prod_inv_distrib, rise.eq_1 (c+(m:ℂ))]
      ring
  -- a common bound
  have bound : ∀ᶠ m : ℕ in atTop, ∀ k, ‖t a b (c+m) k‖ ≤ ‖t a b (c+m₀) k‖ := by
    filter_upwards [eventually_ge_atTop m₀] with m hm k
    have low : ‖rise (c+m₀) k‖ ≤ ‖rise (c+m) k‖ := by
      rw [rise, rise, norm_prod, norm_prod]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      have pos : 0 < (c+m₀+j).re := by
        have := (Nat.cast_nonneg j : (0:ℝ) ≤ j)
        simp; linarith
      have e : c+m+j = c+m₀+j + (((m-m₀ : ℕ) : ℝ) : ℂ) := by
        push_cast [Nat.cast_sub hm]; ring
      rw [e]
      exact farther pos (Nat.cast_nonneg _)
    rw [t, t, norm_div, norm_div, norm_mul (rise _ _) (_ : ℂ), norm_mul (rise _ _) (_ : ℂ)]
    apply div_le_div_of_nonneg_left (by positivity)
    · exact norm_pos_iff.mpr (mul_ne_zero ((hc.shift m₀).rise k) (fact k))
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right low (norm_nonneg _)
  have := tendsto_tsum_of_dominated_convergence (converges (hc.shift m₀) h₀) each bound
  rwa [tsum_ite_eq] at this

/-! ### Step 5 -/

/-- Step 3 used `m` times. -/
private lemma iterate (hc : Good c) (h : 0 < (c-a-b).re) (m : ℕ) :
    rise c m * rise (c-a-b) m * S a b c = rise (c-a) m * rise (c-b) m * S a b (c+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 < (c+m-a-b).re := by
      have e : (c+m-a-b).re = (c-a-b).re + m := by simp; ring
      have := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      linarith
    have step := raise (hc.shift m) hm
    rw [show c+(m:ℂ)+1 = c+(m+1:ℕ) by push_cast; ring] at step
    rw [rise_succ, rise_succ, rise_succ, rise_succ]
    linear_combination (c+m)*(c-a-b+m) * ih + rise (c-a) m * rise (c-b) m * step

/-- Step 5. The value. -/
private lemma value (hc : Good c) (h : 0 < (c-a-b).re) :
    S a b c = Gamma c * Gamma (c-a-b) / (Gamma (c-a) * Gamma (c-b)) := by
  have hd : ∀ m : ℕ, c-a-b ≠ -m := by
    intro m e
    rw [e] at h
    have := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    simp at h
    linarith
  have left := ((limitP c).mul (limitP (c-a-b))).mul (tendsto_const_nhds (x := S a b c))
  have right := ((limitP (c-a)).mul (limitP (c-b))).mul (tail hc h)
  have same : ∀ᶠ m : ℕ in atTop, P c m * P (c-a-b) m * S a b c =
      P (c-a) m * P (c-b) m * S a b (c+m) := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have cancel : (m:ℂ)^c * (m:ℂ)^(c-a-b) = (m:ℂ)^(c-a) * (m:ℂ)^(c-b) := by
      rw [← cpow_add _ _ h0, ← cpow_add _ _ h0]; congr 1; ring
    have it := iterate hc h m
    simp only [P]
    calc _ = (m/m.factorial)^2 / ((m:ℂ)^c * (m:ℂ)^(c-a-b)) *
          (rise c m * rise (c-a-b) m * S a b c) := by ring
      _ = _ := by rw [it, cancel]; ring
  have eq := tendsto_nhds_unique (left.congr' same) right
  have g1 := Gamma_ne_zero hc
  have g2 := Gamma_ne_zero hd
  calc S a b c = Gamma c * Gamma (c-a-b) *
        ((Gamma c)⁻¹ * (Gamma (c-a-b))⁻¹ * S a b c) := by field_simp
    _ = _ := by rw [eq]; ring

end

/-- comb.hypergeometric.gauss.proof. The limit that defines `1/Γ(z)` exists for all complex `z`
and is 0 exactly at `0, -1, -2, …`; the series converges absolutely; its value; and the value 0
if `c-a` or `c-b` is one of the numbers `0, -1, -2, …`. -/
theorem gauss :
    (∀ z : ℂ, Tendsto (recip z) atTop (𝓝 (Gamma z)⁻¹) ∧
      ((Gamma z)⁻¹ = 0 ↔ ∃ m : ℕ, z = -m)) ∧
    ∀ a b c : ℂ, (∀ m : ℕ, c ≠ -m) → 0 < (c-a-b).re →
      (∀ k : ℕ, rise c k * k.factorial ≠ 0) ∧
      Summable (fun k : ℕ => ‖rise a k * rise b k / (rise c k * k.factorial)‖) ∧
      ∑' k : ℕ, rise a k * rise b k / (rise c k * k.factorial) =
        Gamma c * Gamma (c-a-b) / (Gamma (c-a) * Gamma (c-b)) ∧
      ((∃ m : ℕ, c-a = -m ∨ c-b = -m) →
        ∑' k : ℕ, rise a k * rise b k / (rise c k * k.factorial) = 0) := by
  refine ⟨fun z => ⟨limit z, vanishes z⟩, fun a b c hc h =>
    ⟨fun k => mul_ne_zero (Good.rise hc k) (fact k), converges hc h, value hc h, ?_⟩⟩
  rintro ⟨m, e | e⟩
  · refine (value hc h).trans ?_
    rw [e, Gamma_neg_nat_eq_zero]; simp
  · refine (value hc h).trans ?_
    rw [e, Gamma_neg_nat_eq_zero]; simp

end

end Arche.Lessons.Hypergeometric.Gauss
