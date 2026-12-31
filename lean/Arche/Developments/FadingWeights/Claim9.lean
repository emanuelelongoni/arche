import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FadingWeights.Claim9

open Filter Finset Topology

/-!
Certificate for the claim `m9` of `dev.ana.series.abel.fading-weights`, stated in the problem
"A sum that grows like a root". As in the text, the theorem of Stolz and Cesàro is derived from the theorem on
fading weights. The numbers `a n` are real or complex.
-/

variable {K : Type*} [RCLike K]

/-- The weight `(b k - b (k-1)) / b n` for `1 ≤ k ≤ n`, and 0 otherwise. -/
noncomputable def weight (b : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then (b k - b (k - 1)) / b n else 0

/-- `1 + 1/√2 + ... + 1/√n`. -/
noncomputable def roots (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, 1 / √k

/-- The theorem on fading weights (the claim `m3`). -/
lemma fading (w : ℕ → ℕ → ℝ) (nonneg : ∀ n k, 0 ≤ w n k) (one : ∀ n, HasSum (w n) 1)
    (fade : ∀ k, Tendsto (fun n => w n k) atTop (𝓝 0))
    (u : ℕ → K) (l : K) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => ∑' k, (w n k : K) * u k) atTop (𝓝 l) := by
  have hd : Tendsto (fun k => ‖u k - l‖) atTop (𝓝 0) := by
    simpa using (h.sub_const l).norm
  obtain ⟨C, hC⟩ := hd.bddAbove_range
  have bound (k : ℕ) : ‖u k - l‖ ≤ C := hC ⟨k, rfl⟩
  have summable (n : ℕ) : Summable (fun k => (w n k : K) * (u k - l)) := by
    refine Summable.of_norm_bounded ((one n).summable.mul_right C) (fun k => ?_)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (nonneg n k)]
    exact mul_le_mul_of_nonneg_left (bound k) (nonneg n k)
  have split (n : ℕ) : ∑' k, (w n k : K) * u k = ∑' k, (w n k : K) * (u k - l) + l := by
    have o : HasSum (fun k => (w n k : K) * l) l := by
      simpa using ((one n).map (RCLike.ofRealCLM (K := K)) RCLike.ofRealCLM.continuous).mul_right l
    rw [← ((summable n).hasSum.add o).tsum_eq]
    exact tsum_congr (fun k => by ring)
  refine Metric.tendsto_nhds.2 (fun ε he => ?_)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds (half_pos he)))
  have head : Tendsto (fun n => ∑ k ∈ range M, w n k * C) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range M) (fun k _ => (fade k).mul_const C)
  filter_upwards [head.eventually (gt_mem_nhds (half_pos he))] with n hn
  have maj : HasSum (fun k => (if k ∈ range M then w n k * C else 0) + w n k * (ε / 2))
      (∑ k ∈ range M, w n k * C + 1 * (ε / 2)) := by
    refine HasSum.add ?_ ((one n).mul_right _)
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range M)
      (f := fun k => if k ∈ range M then w n k * C else 0) (fun k hk => ite_eq_right hk)
    rwa [sum_congr rfl (fun k hk => ite_eq_left hk)] at this
  rw [dist_eq_norm, split, add_sub_cancel_right]
  refine (tsum_of_norm_bounded maj (fun k => ?_)).trans_lt (by linarith)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (nonneg n k)]
  have c0 : 0 ≤ C := (norm_nonneg _).trans (bound 0)
  have p := nonneg n k
  split_ifs with hk
  · have := mul_le_mul_of_nonneg_left (bound k) p
    have : 0 ≤ w n k * (ε / 2) := by positivity
    linarith
  · rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hM k (by simpa using hk)).le p

/-- What cancels in the sum of the differences. -/
lemma telescope {E : Type*} [AddCommGroup E] (c : ℕ → E) (h : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (c k - c (k - 1)) = c n := by
  induction n with
  | zero => simp [h]
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, add_sub_cancel]

section weights

variable {b : ℕ → ℝ} (zero : b 0 = 0) (mono : StrictMono b)

include zero mono in
lemma pos {n : ℕ} (hn : 1 ≤ n) : 0 < b n := zero ▸ mono (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)

include zero mono in
lemma nonneg {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ weight b n k := by
  unfold weight
  split_ifs
  · exact div_nonneg (sub_nonneg.2 (mono.monotone (Nat.sub_le k 1))) (pos zero mono hn).le
  · exact le_rfl

include zero mono in
lemma one {n : ℕ} (hn : 1 ≤ n) : HasSum (weight b n) 1 := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Icc 1 n) (f := weight b n)
    (fun k hk => ite_eq_right (by simpa using hk))
  have e : ∑ k ∈ Icc 1 n, weight b n k = ∑ k ∈ Icc 1 n, (b k - b (k - 1)) / b n :=
    sum_congr rfl fun k hk => ite_eq_left (mem_Icc.1 hk)
  rwa [e, ← sum_div, telescope b zero,
    div_self (pos zero mono hn).ne'] at h

lemma fade (up : Tendsto b atTop atTop) (k : ℕ) :
    Tendsto (fun n => weight b n k) atTop (𝓝 0) := by
  by_cases hk : 1 ≤ k
  · refine ((tendsto_const_nhds (x := b k - b (k - 1))).div_atTop up).congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (ite_eq_left ⟨hk, hn⟩).symm
  · exact tendsto_const_nhds.congr fun n => (ite_eq_right fun h => hk h.1).symm

include mono in
/-- The weighted average of the quotients is `a n / b n`. This is an average for `n ≥ 1`. (For `n = 0` all
weights are `0`, and in Lean `0 / 0 = 0`.) -/
lemma quotient (a : ℕ → K) (ha : a 0 = 0) (n : ℕ) :
    ∑' k, (weight b n k : K) * ((a k - a (k - 1)) / ((b k - b (k - 1) : ℝ) : K)) =
      a n / (b n : K) := by
  rw [tsum_eq_sum (s := Icc 1 n) (fun k hk => by
    rw [weight, ite_eq_right (by simpa using hk), RCLike.ofReal_zero, zero_mul])]
  rw [← telescope a ha n, sum_div]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hk
  have d : ((b k - b (k - 1) : ℝ) : K) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (sub_pos.2 (mono (by omega))).ne'
  rw [weight, ite_eq_left ⟨h1, h2⟩, RCLike.ofReal_div]
  field_simp

include zero mono in
lemma stolz (up : Tendsto b atTop atTop) (a : ℕ → K) (L : K) (ha : a 0 = 0)
    (h : Tendsto (fun k => (a k - a (k - 1)) / ((b k - b (k - 1) : ℝ) : K)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / (b n : K)) atTop (𝓝 L) := by
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  refine (fading (fun n => weight b (n + 1)) (fun n => nonneg zero mono (Nat.le_add_left 1 n))
    (fun n => one zero mono (Nat.le_add_left 1 n))
    (fun k => (tendsto_add_atTop_iff_nat 1).2 (fade up k)) _ L h).congr fun n => ?_
  exact quotient mono a ha (n + 1)

end weights

lemma rootMono : StrictMono (fun n : ℕ => √(n : ℝ)) := fun m n h =>
  Real.sqrt_lt_sqrt (Nat.cast_nonneg m) (by exact_mod_cast h)

lemma rootUp : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- The quotient of the differences for the sum of the numbers `1/√k`. -/
lemma step {k : ℕ} (hk : 1 ≤ k) :
    (roots k - roots (k - 1)) / (√(k : ℝ) - √((k - 1 : ℕ) : ℝ)) = 1 + √(1 - 1 / k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, roots, sum_Icc_succ_top (by omega), ← roots, add_sub_cancel_left]
  have p : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have lt : √(m : ℝ) < √((m + 1 : ℕ) : ℝ) := rootMono (Nat.lt_succ_self m)
  have s1 : √((m + 1 : ℕ) : ℝ) ^ 2 = m + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have s0 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt (by positivity)
  have e : √(1 - 1 / ((m + 1 : ℕ) : ℝ)) = √(m : ℝ) / √((m + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  rw [e, div_eq_iff (sub_pos.2 lt).ne']
  field_simp
  nlinarith

lemma rootLimit : Tendsto (fun n : ℕ => roots n / √n) atTop (𝓝 2) := by
  refine stolz (K := ℝ) (b := fun n : ℕ => √(n : ℝ)) (by simp) rootMono rootUp roots 2
    (by simp [roots]) ?_
  have h : Tendsto (fun k : ℕ => 1 + √(1 - 1 / (k : ℝ))) atTop (𝓝 2) := by
    have := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).sqrt.const_add 1
    rwa [sub_zero, Real.sqrt_one, one_add_one_eq_two] at this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (step hk).symm

/-- `2 √(n+1) - 2 ≤ 1 + 1/√2 + ... + 1/√n ≤ 2 √n - 1` for `n ≥ 1`. -/
lemma bounds (n : ℕ) (hn : 1 ≤ n) :
    2 * √((n : ℝ) + 1) - 2 ≤ roots n ∧ roots n ≤ 2 * √n - 1 := by
  have one : √(1 : ℝ) = 1 := Real.sqrt_one
  have diff (x : ℝ) (hx : 0 < x) : 2 * √(x + 1) - 2 * √x ≤ 1 / √x ∧
      1 / √(x + 1) ≤ 2 * √(x + 1) - 2 * √x := by
    have p := Real.sqrt_pos.2 hx
    have q : 0 < √(x + 1) := Real.sqrt_pos.2 (by linarith)
    have s := Real.sq_sqrt hx.le
    have t := Real.sq_sqrt (show 0 ≤ x + 1 by linarith)
    constructor
    · rw [le_div_iff₀ p]
      nlinarith [sq_nonneg (√(x + 1) - √x)]
    · rw [div_le_iff₀ q]
      nlinarith [sq_nonneg (√(x + 1) - √x)]
  induction n, hn using Nat.le_induction with
  | base =>
    have r : roots 1 = 1 := by simp [roots]
    have h := (diff 1 one_pos).1
    rw [one] at h
    rw [r, Nat.cast_one, one]
    norm_num at h ⊢
    exact h
  | succ n hn ih =>
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    have r : roots (n + 1) = roots n + 1 / √((n : ℝ) + 1) := by
      rw [roots, sum_Icc_succ_top (by omega), ← roots]
      push_cast
      rfl
    have h := (diff (n + 1) (by linarith)).1
    have h' := (diff n p).2
    rw [r]
    push_cast
    constructor <;> linarith [ih.1, ih.2]

/-- The claim `m9`. -/
theorem certificate :
    -- let `0 = b 0 < b 1 < ...` pass every bound
    (∀ b : ℕ → ℝ, b 0 = 0 → StrictMono b → (∀ B, ∃ n, B < b n) →
      -- the weights are not negative, add up to 1 and fade
      (∀ n, 1 ≤ n → ∀ k, 0 ≤ weight b n k) ∧ (∀ n, 1 ≤ n → HasSum (weight b n) 1) ∧
      (∀ k, Tendsto (fun n => weight b n k) atTop (𝓝 0)) ∧
      -- for `a 0 = 0` the weighted average of the quotients is `a n / b n`, and it goes to `L`
      ∀ (a : ℕ → K) (L : K), a 0 = 0 →
        (∀ n, ∑' k, (weight b n k : K) * ((a k - a (k - 1)) / ((b k - b (k - 1) : ℝ) : K)) =
          a n / (b n : K)) ∧
        (Tendsto (fun k => (a k - a (k - 1)) / ((b k - b (k - 1) : ℝ) : K)) atTop (𝓝 L) →
          Tendsto (fun n => a n / (b n : K)) atTop (𝓝 L))) ∧
    -- the quotients for the sum of the numbers `1/√k`
    (∀ k : ℕ, 1 ≤ k →
      (roots k - roots (k - 1)) / (√(k : ℝ) - √((k - 1 : ℕ) : ℝ)) = 1 + √(1 - 1 / k)) ∧
    -- the sum `1 + 1/√2 + ... + 1/√n`, divided by `√n`, goes to 2
    Tendsto (fun n : ℕ => roots n / √n) atTop (𝓝 2) ∧
    -- the sum for `n = 10000`
    198 < roots 10000 ∧ roots 10000 < 200 := by
  refine ⟨fun b zero mono big => ?_, fun k => step, rootLimit, ?_⟩
  · have up : Tendsto b atTop atTop := tendsto_atTop_atTop_of_monotone mono.monotone fun B =>
      (big B).imp fun n h => h.le
    exact ⟨fun n => nonneg zero mono, fun n => one zero mono, fade up, fun a L ha =>
      ⟨quotient mono a ha, stolz zero mono up a L ha⟩⟩
  · have key (n : ℕ) (hn : (n : ℝ) = 100 ^ 2) (pos : 1 ≤ n) : 198 < roots n ∧ roots n < 200 := by
      obtain ⟨h1, h2⟩ := bounds n pos
      have t : 100 < √((n : ℝ) + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
      rw [hn, Real.sqrt_sq (by norm_num)] at h2
      constructor <;> linarith
    exact key _ (by norm_num) (by norm_num)

end Arche.Developments.FadingWeights.Claim9
