import Arche.Lessons.Next.N14Fixed.Shared
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The multiplier of a fixed point of a real function: the quotient of the distances is near the
derivative. Then the multiplier of a cycle, by the chain rule round the cycle. -/

namespace Arche.Lessons.Next.N14Fixed.Multiplier

open Filter Topology Arche.Lessons.Next.N14Fixed.Shared

variable {f : ℝ → ℝ} {p lam s : ℝ}

/-- The quotient `q(x) = (f(x) - p) / (x - p)` of the proof. -/
noncomputable def q (f : ℝ → ℝ) (p x : ℝ) : ℝ := (f x - p) / (x - p)

/-- By the definition of the derivative `q(x) → λ` for `x → p`, `x ≠ p`. -/
theorem q_tendsto (hp : f p = p) (hf : HasDerivAt f lam p) :
    Tendsto (q f p) (𝓝[≠] p) (𝓝 lam) := by
  have h := hasDerivAt_iff_tendsto_slope.1 hf
  refine h.congr fun x => ?_
  rw [slope_def_field, hp, q]

/-- What holds for `q(x)` near `λ` holds on a punctured interval round `p`. -/
theorem punctured {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝[≠] p, P x) :
    ∃ r > 0, ∀ x, x ≠ p → |x - p| < r → P x := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  exact ⟨r, hr, fun x hx hd => h (by rwa [Real.dist_eq]) hx⟩

/-- Step 1, one step: near `p` the distance is multiplied by at most `s`. -/
theorem one_step_le (hp : f p = p) (hf : HasDerivAt f lam p) (hs : |lam| < s) :
    ∃ r > 0, ∀ x, |x - p| < r → |f x - p| ≤ s * |x - p| := by
  obtain ⟨r, hr, h⟩ := punctured ((q_tendsto hp hf).abs.eventually (gt_mem_nhds hs))
  refine ⟨r, hr, fun x hx => ?_⟩
  rcases eq_or_ne x p with rfl | hne
  · simp [hp]
  · have h1 := (h x hne hx).le
    rwa [q, abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))] at h1

/-- Step 1: repeat the estimate `n` times. -/
theorem steps_le (hp : f p = p) (hf : HasDerivAt f lam p) (hs : |lam| < s) (hs1 : s < 1) :
    ∃ r > 0, ∀ x, |x - p| < r → ∀ n : ℕ, |f^[n] x - p| ≤ s ^ n * |x - p| := by
  obtain ⟨r, hr, h⟩ := one_step_le hp hf hs
  have hs0 : 0 ≤ s := (abs_nonneg lam).trans hs.le
  refine ⟨r, hr, fun x hx n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : |f^[n] x - p| < r :=
      (ih.trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1.le))).trans_lt hx
    rw [Function.iterate_succ_apply']
    calc |f (f^[n] x) - p| ≤ s * |f^[n] x - p| := h _ hn
      _ ≤ s * (s ^ n * |x - p|) := mul_le_mul_of_nonneg_left ih hs0
      _ = s ^ (n + 1) * |x - p| := by ring

/-- End of Step 1: `s ^ n ≤ 1` gives stability and `s ^ n → 0` gives attraction. -/
theorem stable_attracting (hs0 : 0 ≤ s) (hs1 : s < 1)
    (h : ∃ r > 0, ∀ x, |x - p| < r → ∀ n : ℕ, |f^[n] x - p| ≤ s ^ n * |x - p|) :
    Stable f p ∧ Attracting f p := by
  obtain ⟨r, hr, h⟩ := h
  constructor
  · intro ε hε
    refine ⟨min ε r, lt_min hε hr, fun x hx n => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    exact ((h x (hx.trans_le (min_le_right _ _)) n).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs0 hs1.le))).trans_lt
      (hx.trans_le (min_le_left _ _))
  · refine ⟨r, hr, fun x hx => ?_⟩
    rw [Real.dist_eq] at hx
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => s ^ n * |x - p|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const |x - p|
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact h x hx n) h0

/-- Step 2, one step: near `p` the distance is multiplied by at least `s`. -/
theorem one_step_ge (hp : f p = p) (hf : HasDerivAt f lam p) (hs : s < |lam|) :
    ∃ r > 0, ∀ x, |x - p| < r → s * |x - p| ≤ |f x - p| := by
  obtain ⟨r, hr, h⟩ := punctured ((q_tendsto hp hf).abs.eventually (lt_mem_nhds hs))
  refine ⟨r, hr, fun x hx => ?_⟩
  rcases eq_or_ne x p with rfl | hne
  · simp
  · have h1 := (h x hne hx).le
    rwa [q, abs_div, le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))] at h1

/-- Step 2: an orbit that starts near `p`, and not at `p`, has a point at distance at least `r`. -/
theorem leaves (hs1 : 1 < s) {r : ℝ} (h : ∀ x, |x - p| < r → s * |x - p| ≤ |f x - p|)
    {x : ℝ} (hne : x ≠ p) (hx : |x - p| < r) : ∃ n : ℕ, 1 ≤ n ∧ r ≤ |f^[n] x - p| := by
  by_contra hcon
  push Not at hcon
  have hin : ∀ n : ℕ, |f^[n] x - p| < r := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hx
    · exact hcon n hn
  -- as long as the orbit is near, the distance grows like `s ^ n`
  have hgrow : ∀ n : ℕ, s ^ n * |x - p| ≤ |f^[n] x - p| := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc s ^ (n + 1) * |x - p| = s * (s ^ n * |x - p|) := by ring
        _ ≤ s * |f^[n] x - p| := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := h _ (hin n)
  have hpos : 0 < |x - p| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / |x - p|) hs1
  rw [div_lt_iff₀ hpos] at hn
  exact absurd (hn.trans_le (hgrow n)) (hin n).le.not_gt

/-- End of Step 2: `p` is repelling, and not stable, since `x` can be as near to `p` as one likes. -/
theorem repelling_not_stable (hs1 : 1 < s)
    (h : ∃ r > 0, ∀ x, |x - p| < r → s * |x - p| ≤ |f x - p|) :
    Repelling f p ∧ ¬ Stable f p := by
  obtain ⟨r, hr, h⟩ := h
  constructor
  · refine ⟨r, hr, fun x hne hx => ?_⟩
    simp only [Real.dist_eq] at hx ⊢
    exact leaves hs1 h hne hx
  · intro hst
    obtain ⟨δ, hδ, hst⟩ := hst r hr
    have hm : 0 < min δ r := lt_min hδ hr
    have hd : |p + min δ r / 2 - p| = min δ r / 2 := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hm)]
    obtain ⟨n, -, hn⟩ := leaves hs1 h (x := p + min δ r / 2) (by linarith)
      (by rw [hd]; linarith [min_le_right δ r])
    have := hst (p + min δ r / 2) (by rw [Real.dist_eq, hd]; linarith [min_le_left δ r]) n
    rw [Real.dist_eq] at this
    exact absurd this hn.not_gt

/-- Step 3: the quotients of successive errors are the numbers `q(f^n(x))`. -/
theorem rate (hp : f p = p) (hf : HasDerivAt f lam p) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p)) (hne : ∀ n : ℕ, f^[n] x ≠ p) :
    Tendsto (fun n : ℕ => (f^[n + 1] x - p) / (f^[n] x - p)) atTop (𝓝 lam) := by
  have h : Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝[≠] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hne⟩
  refine ((q_tendsto hp hf).comp h).congr fun n => ?_
  rw [Function.comp_apply, q, Function.iterate_succ_apply']

/-- **top.fixed.multiplier.proof**. Parts (a), (b) and (c) for a real function with the fixed
point `p` and the derivative `lam` at `p`; nothing is asked of `f` at other points. -/
theorem multiplier (hp : f p = p) (hf : HasDerivAt f lam p) :
    ((∀ s, |lam| < s → s < 1 →
        ∃ r > 0, ∀ x, |x - p| < r → ∀ n : ℕ, |f^[n] x - p| ≤ s ^ n * |x - p|) ∧
      (|lam| < 1 → Stable f p ∧ Attracting f p)) ∧
    ((∀ s, s < |lam| → 1 < s → ∃ r > 0, ∀ x, |x - p| < r → s * |x - p| ≤ |f x - p|) ∧
      (1 < |lam| → Repelling f p ∧ ¬ Stable f p)) ∧
    (|lam| < 1 → ∀ x, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p) → (∀ n : ℕ, f^[n] x ≠ p) →
      Tendsto (fun n : ℕ => (f^[n + 1] x - p) / (f^[n] x - p)) atTop (𝓝 lam)) := by
  refine ⟨⟨fun s hs hs1 => steps_le hp hf hs hs1, fun h => ?_⟩,
    ⟨fun s hs _ => one_step_ge hp hf hs, fun h => ?_⟩, fun _ x hx hne => rate hp hf hx hne⟩
  · obtain ⟨s, hs, hs1⟩ := exists_between h
    exact stable_attracting ((abs_nonneg lam).trans hs.le) hs1 (steps_le hp hf hs hs1)
  · obtain ⟨s, hs1, hs⟩ := exists_between h
    exact repelling_not_stable hs1 (one_step_ge hp hf hs)

/-! ### Cycles -/

section Cycle

variable {m : ℕ} [NeZero m] {x : ZMod m → ℝ}

omit [NeZero m] in
/-- `f^j` leads from `x_i` to `x_{i+j}`. -/
theorem iterate_cycle (hx : ∀ i, f (x i) = x (i + 1)) (i : ZMod m) (j : ℕ) :
    f^[j] (x i) = x (i + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, hx]; push_cast; rw [add_assoc]

omit [NeZero m] in
/-- Step 1: the chain rule and induction give the derivative of `f^j` at `x_i`. -/
theorem hasDerivAt_iterate (hx : ∀ i, f (x i) = x (i + 1))
    (hf : ∀ i, DifferentiableAt ℝ f (x i)) (i : ZMod m) (j : ℕ) :
    HasDerivAt f^[j] (∏ k ∈ Finset.range j, deriv f (x (i + k))) (x i) := by
  induction j with
  | zero => simpa using hasDerivAt_id (x i)
  | succ j ih =>
    have h : HasDerivAt f (deriv f (x (i + j))) (f^[j] (x i)) := by
      rw [iterate_cycle hx]; exact (hf _).hasDerivAt
    rw [Finset.prod_range_succ, mul_comm, Function.iterate_succ']
    exact h.comp (x i) ih

/-- Step 1: in a whole round each index occurs exactly once. -/
theorem prod_round (g : ZMod m → ℝ) (i : ZMod m) :
    ∏ k ∈ Finset.range m, g (i + k) = ∏ k, g k := by
  refine Finset.prod_bij (fun k _ => i + (k : ZMod m)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro a ha b hb h
    have h1 := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_cast_of_lt (Finset.mem_range.1 ha),
      ZMod.val_cast_of_lt (Finset.mem_range.1 hb)] at h1
  · intro b _
    exact ⟨(b - i).val, Finset.mem_range.2 (ZMod.val_lt _), by simp⟩

/-- Step 1: `f^m` has the derivative `λ` at each point of the cycle. -/
theorem hasDerivAt_round (hx : ∀ i, f (x i) = x (i + 1))
    (hf : ∀ i, DifferentiableAt ℝ f (x i)) (i : ZMod m) :
    HasDerivAt f^[m] (∏ k, deriv f (x k)) (x i) := by
  rw [← prod_round (fun k => deriv f (x k)) i]
  exact hasDerivAt_iterate hx hf i m

omit [NeZero m] in
theorem fixed_round (hx : ∀ i, f (x i) = x (i + 1)) (i : ZMod m) : f^[m] (x i) = x i := by
  rw [iterate_cycle hx]; simp

/-- Step 3: at the times `k m + j` the orbit tends to `x_{i+j}`, for each `j < m`, so its distance
from the moving point `x_{i+n}` tends to zero. -/
theorem steps_between (hx : ∀ i, f (x i) = x (i + 1))
    (hf : ∀ i, DifferentiableAt ℝ f (x i)) (i : ZMod m) {y : ℝ}
    (hy : Tendsto (fun k : ℕ => (f^[m])^[k] y) atTop (𝓝 (x i))) :
    Tendsto (fun n : ℕ => |f^[n] y - x (i + n)|) atTop (𝓝 0) := by
  have hj : ∀ j : ℕ, Tendsto (fun k : ℕ => f^[m * k + j] y) atTop (𝓝 (x (i + j))) := fun j => by
    have hc : Tendsto f^[j] (𝓝 (x i)) (𝓝 (x (i + j))) := by
      have := (hasDerivAt_iterate hx hf i j).continuousAt
      rwa [ContinuousAt, iterate_cycle hx] at this
    refine (hc.comp hy).congr fun k => ?_
    rw [Function.comp_apply, ← Function.iterate_mul, ← Function.iterate_add_apply, add_comm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  choose N hN using fun j : ℕ => Metric.tendsto_atTop.1 (hj j) ε hε
  refine ⟨m * (Finset.range m).sup N, fun n hn => ?_⟩
  have hm : 0 < m := Nat.pos_of_neZero m
  have hr := Nat.mod_lt n hm
  have hk : N (n % m) ≤ n / m := (Finset.le_sup (Finset.mem_range.2 hr)).trans
    ((Nat.le_div_iff_mul_le hm).2 (by rwa [mul_comm]))
  have h := hN (n % m) (n / m) hk
  rw [Nat.div_add_mod, Real.dist_eq, ZMod.natCast_mod] at h
  rwa [Real.dist_eq, sub_zero, abs_abs]

/-- **top.fixed.cycle-multiplier.proof**. The cycle is an injective family `x` indexed by the
integers modulo `m` with `f (x i) = x (i + 1)`. Parts (a), (b) and (c), with `λ` the product of the
derivatives. -/
theorem cycle_multiplier (f : ℝ → ℝ) (x : ZMod m → ℝ) (_hinj : Function.Injective x)
    (hx : ∀ i, f (x i) = x (i + 1)) (hf : ∀ i, DifferentiableAt ℝ f (x i)) :
    (∀ i, HasDerivAt f^[m] (∏ k, deriv f (x k)) (x i)) ∧
    (|∏ k, deriv f (x k)| < 1 → ∃ r > 0, ∀ i, ∀ y, |y - x i| < r →
      Tendsto (fun n : ℕ => |f^[n] y - x (i + n)|) atTop (𝓝 0)) ∧
    (1 < |∏ k, deriv f (x k)| → ∀ i, Repelling f^[m] (x i)) := by
  have hd := hasDerivAt_round hx hf
  refine ⟨hd, fun h => ?_, fun h i => ((multiplier (fixed_round hx i) (hd i)).2.1.2 h).1⟩
  -- Step 2: the theorem on the multiplier for the fixed point `x_i` of `f^m`
  choose r hr hatt using fun i => ((multiplier (fixed_round hx i) (hd i)).1.2 h).2
  -- the least of the numbers `r_i`
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ r ⟨0, Finset.mem_univ _⟩
  refine ⟨r i₀, hr i₀, fun i y hy => steps_between hx hf i (hatt i y ?_)⟩
  rw [Real.dist_eq]
  exact hy.trans_le (hmin i (Finset.mem_univ _))

end Cycle

end Arche.Lessons.Next.N14Fixed.Multiplier
