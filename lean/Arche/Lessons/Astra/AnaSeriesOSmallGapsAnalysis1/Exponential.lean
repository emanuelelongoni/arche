import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Order.IsLUB

open Finset Filter Topology

namespace Arche.Lessons.Astra.AnaSeriesOSmallGapsAnalysis1.Exponential

noncomputable def term (x : ℝ) (n : ℕ) : ℝ := x ^ n / n.factorial

noncomputable def E (x : ℝ) : ℝ := ∑' n, term x n

private lemma abs_summable (x : ℝ) : Summable (fun n => ‖term x n‖) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) + 1 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hratio : |x| / ((n : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_iff₀ hn').2 (by linarith)
  simp only [term, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, pow_succ, abs_mul, abs_abs, abs_of_pos hn']
  calc
    |x| ^ n * |x| / (((n : ℝ) + 1) * (n.factorial : ℝ)) =
        (|x| / ((n : ℝ) + 1)) * (|x| ^ n / n.factorial) := by
      field_simp [hn'.ne', hfac]
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

private lemma summable_term (x : ℝ) : Summable (term x) := (abs_summable x).of_norm

private lemma add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (abs_summable x) (abs_summable y)]
  congr 1
  funext n
  unfold term
  rw [add_pow, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnk : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn, hk', hnk]
  linear_combination x ^ k * y ^ (n - k) * hc

private lemma zero : E 0 = 1 := by
  rw [E, tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term, zero_pow hn]

private lemma tail_summable (x : ℝ) : Summable (fun n => term x (n + 1)) :=
  (summable_nat_add_iff 1).2 (summable_term x)

private lemma one_lt (x : ℝ) (hx : 0 < x) : 1 < E x := by
  rw [E, (summable_term x).tsum_eq_zero_add]
  have hs := (tail_summable x).tsum_pos (fun n => by unfold term; positivity) 0
    (by unfold term; positivity)
  simpa [term] using (lt_add_of_pos_right (term x 0) hs)

private lemma pos (x : ℝ) : 0 < E x := by
  have hn (t : ℝ) : E t ≠ 0 := by
    intro ht
    have h := add t (-t)
    rw [add_neg_cancel, zero, ht, zero_mul] at h
    norm_num at h
  have h := add (x / 2) (x / 2)
  rw [show x / 2 + x / 2 = x by ring, ← pow_two] at h
  exact h ▸ sq_pos_of_ne_zero (hn (x / 2))

private lemma strictMono : StrictMono E := by
  intro x y hxy
  have h := add x (y - x)
  rw [show x + (y - x) = y by ring] at h
  rw [h]
  nlinarith [mul_pos (pos x) (sub_pos.mpr (one_lt (y - x) (sub_pos.mpr hxy)))]

private lemma small_bound {x : ℝ} (hx : |x| ≤ 1) : |E x - 1| ≤ E 1 * |x| := by
  have he : E x - 1 = ∑' n, term x (n + 1) := by
    rw [E, (summable_term x).tsum_eq_zero_add]
    simp [term]
  have habs : Summable (fun n => ‖term x (n + 1)‖) :=
    (summable_nat_add_iff 1).2 (abs_summable x)
  rw [he, ← Real.norm_eq_abs]
  calc
    ‖∑' n, term x (n + 1)‖ ≤ ∑' n, ‖term x (n + 1)‖ :=
      norm_tsum_le_tsum_norm habs
    _ ≤ ∑' n, |x| * term 1 n := by
      refine Summable.tsum_le_tsum (fun n => ?_) habs ((summable_term 1).mul_left _)
      simp only [term, Real.norm_eq_abs, abs_div, Nat.abs_cast, one_pow, pow_succ, abs_mul, abs_pow]
      have hp : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have hf : 0 < (n.factorial : ℝ) := by positivity
      have hfs : 0 < ((n + 1).factorial : ℝ) := by positivity
      have hle : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      calc
        |x| ^ n * |x| / ((n + 1).factorial : ℝ)
            ≤ |x| / ((n + 1).factorial : ℝ) := by
              exact div_le_div_of_nonneg_right
                (mul_le_of_le_one_left (abs_nonneg x) hp) hfs.le
        _ ≤ |x| / (n.factorial : ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) hf hle
        _ = |x| * (1 / (n.factorial : ℝ)) := by ring
    _ = E 1 * |x| := by rw [tsum_mul_left, E, mul_comm]

private lemma continuousE : Continuous E := by
  have hp := pos 1
  have h0 : ContinuousAt E 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / E 1), lt_min zero_lt_one (div_pos hε hp), fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero, lt_min_iff] at hx
    rw [Real.dist_eq, zero]
    exact (small_bound hx.1.le).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ hp).mp hx.2)
  rw [continuous_iff_continuousAt]
  intro x
  have ht : ContinuousAt (fun y => E (y - x)) x := by
    have hsub : ContinuousAt (fun y : ℝ => y - x) x := continuousAt_id.sub continuousAt_const
    change ContinuousAt (E ∘ (fun y : ℝ => y - x)) x
    exact ContinuousAt.comp (by simpa using h0) hsub
  have hm := (continuousAt_const (y := E x)).mul ht
  have he : (fun y => E x * E (y - x)) = E := by
    funext y
    rw [← add, show x + (y - x) = y by ring]
  change ContinuousAt (fun y => E x * E (y - x)) x at hm
  rwa [he] at hm

private lemma nat_mul (n : ℕ) (x : ℝ) : E ((n : ℝ) * x) = E x ^ n := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add, ih, pow_succ]

private lemma int_cast (p : ℤ) : E (p : ℝ) = E 1 ^ p := by
  cases p with
  | ofNat n => simpa using nat_mul n 1
  | negSucc n =>
    have hn (x : ℝ) : E (-x) = (E x)⁻¹ := by
      have h := add (-x) x
      rw [neg_add_cancel, zero] at h
      field_simp [(pos x).ne']
      exact h.symm
    rw [Int.cast_negSucc, hn, zpow_negSucc]
    congr 1
    simpa [Nat.cast_succ] using nat_mul (n + 1) 1

private lemma rat_root (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (E ((p : ℝ) / q)) ^ q = E 1 ^ p := by
  rw [← nat_mul, mul_comm, div_mul_cancel₀ _ (by positivity), int_cast]

private lemma rat_value (p : ℤ) (q : ℕ) (hq : 0 < q) :
    E ((p : ℝ) / q) = E 1 ^ ((p : ℝ) / q) := by
  apply (pow_left_inj₀ (pos _).le (Real.rpow_nonneg (pos 1).le _) hq.ne').mp
  rw [rat_root p q hq, ← Real.rpow_mul_natCast (pos 1).le,
    div_mul_cancel₀ _ (by positivity), Real.rpow_intCast]

private lemma rat_agreement (r : ℚ) : E (r : ℝ) = E 1 ^ (r : ℝ) := by
  rw [Rat.cast_def]
  exact rat_value r.num r.den r.den_pos

private lemma continuous_unique (f : ℝ → ℝ) (hf : Continuous f)
    (hr : ∀ r : ℚ, f r = E 1 ^ (r : ℝ)) : f = E := by
  apply Rat.denseRange_cast.equalizer hf continuousE
  funext r
  exact (hr r).trans (rat_agreement r).symm

private lemma monotone_unique (f : ℝ → ℝ) (hf : Monotone f)
    (hr : ∀ r : ℚ, f r = E 1 ^ (r : ℝ)) : f = E := by
  funext x
  obtain ⟨r, _, hrx, hr_lim⟩ :=
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_mono x
  obtain ⟨s, _, hsx, hs_lim⟩ :=
    Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono x
  have hlo : E x ≤ f x := le_of_tendsto (continuousE.continuousAt.tendsto.comp hr_lim)
    (Eventually.of_forall fun n => by
      change E (r n : ℝ) ≤ f x
      rw [rat_agreement, ← hr (r n)]
      exact hf (le_of_lt (hrx n)))
  have hhi : f x ≤ E x := ge_of_tendsto (continuousE.continuousAt.tendsto.comp hs_lim)
    (Eventually.of_forall fun n => by
      change f x ≤ E (s n : ℝ)
      rw [rat_agreement, ← hr (s n)]
      exact hf (le_of_lt (hsx n)))
  exact le_antisymm hhi hlo

/-- All three parts of the exponential series statement. -/
theorem exponentialPower :
    (∀ x, Summable (fun n => |term x n|)) ∧ Continuous E ∧ StrictMono E ∧
    (∀ x, 0 < E x) ∧ (∀ x y, E (x + y) = E x * E y) ∧
    (∀ (p : ℤ) (q : ℕ), 0 < q →
      (0 < E ((p : ℝ) / q) ∧ E ((p : ℝ) / q) ^ q = E 1 ^ p ∧
        ∀ a : ℝ, 0 < a → a ^ q = E 1 ^ p → a = E ((p : ℝ) / q)) ∧
      E ((p : ℝ) / q) = E 1 ^ ((p : ℝ) / q)) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∀ r : ℚ, f r = E 1 ^ (r : ℝ)) → f = E) ∧
    (∀ f : ℝ → ℝ, Monotone f → (∀ r : ℚ, f r = E 1 ^ (r : ℝ)) → f = E) ∧
    ∀ x : ℝ, E x = E 1 ^ x := by
  refine ⟨fun x => by simpa [Real.norm_eq_abs] using abs_summable x,
    continuousE, strictMono, pos, add, ?_, continuous_unique, monotone_unique, ?_⟩
  · intro p q hq
    refine ⟨⟨pos _, rat_root p q hq, ?_⟩, rat_value p q hq⟩
    intro a ha he
    exact (pow_left_inj₀ ha.le (pos _).le hq.ne').mp (he.trans (rat_root p q hq).symm)
  · intro x
    have hc := continuous_unique (fun t : ℝ => E 1 ^ t)
      (Real.continuous_const_rpow (pos 1).ne') (fun _ => rfl)
    exact (congrFun hc x).symm

end Arche.Lessons.Astra.AnaSeriesOSmallGapsAnalysis1.Exponential
