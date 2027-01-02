import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! How slowly an orbit arrives if the multiplier is one: count in the unit `x ^ (-q)`. -/

namespace Arche.Lessons.Next.N14Fixed.Slow

open Filter Topology Set

/-- Step 1, the choice of `δ`: near zero the quotient is larger than `c / 2`, so `f x < x`. -/
theorem below {c q r : ℝ} (hc : 0 < c) (hr : 0 < r) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ Ioc 0 r, 0 < f x)
    (hf : Tendsto (fun x => (x - f x) / x ^ (q + 1)) (𝓝[>] 0) (𝓝 c)) :
    ∃ δ, 0 < δ ∧ δ ≤ r ∧ ∀ x ∈ Ioc 0 δ, 0 < f x ∧ f x < x := by
  have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), c / 2 < (x - f x) / x ^ (q + 1) :=
    hf.eventually (lt_mem_nhds (by linarith))
  obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  refine ⟨min d r, lt_min hd hr, min_le_right _ _, fun x hx => ?_⟩
  have hxd : x ∈ Ioc 0 d := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  refine ⟨hpos x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩, ?_⟩
  have h2 : c / 2 < (x - f x) / x ^ (q + 1) := hsub hxd
  have h3 : 0 < (x - f x) / x ^ (q + 1) := by linarith
  have h4 := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx.1 (q + 1))).1 h3
  linarith

/-- Step 1, the orbit: it decreases, and its limit cannot be a positive number. -/
theorem falls {δ : ℝ} {f : ℝ → ℝ} (h : ∀ x ∈ Ioc 0 δ, 0 < f x ∧ f x < x)
    (hcont : ContinuousOn f (Ioc 0 δ)) {x : ℕ → ℝ} (h0 : x 0 ∈ Ioc 0 δ)
    (hx : ∀ n, x (n + 1) = f (x n)) : (∀ n, x n ∈ Ioc 0 δ) ∧ Tendsto x atTop (𝓝 0) := by
  have hmem : ∀ n, x n ∈ Ioc 0 δ := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hx]
      exact ⟨(h _ ih).1, (h _ ih).2.le.trans ih.2⟩
  refine ⟨hmem, ?_⟩
  have hanti : Antitone x := antitone_nat_of_succ_le fun n => by
    rw [hx]; exact (h _ (hmem n)).2.le
  have hbdd : BddBelow (range x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hmem n).1.le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set l := ⨅ n, x n
  have hl0 : 0 ≤ l := ge_of_tendsto' hlim fun n => (hmem n).1.le
  have hlδ : l ≤ δ := le_of_tendsto' hlim fun n => (hmem n).2
  rcases hl0.eq_or_lt with hl | hl
  · rwa [← hl] at hlim
  · exfalso
    have hlm : l ∈ Ioc 0 δ := ⟨hl, hlδ⟩
    have h1 : Tendsto (fun n => f (x n)) atTop (𝓝 (f l)) :=
      (hcont l hlm).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hmem⟩)
    have h2 : Tendsto (fun n => x (n + 1)) atTop (𝓝 l) := hlim.comp (tendsto_add_atTop_nat 1)
    simp only [hx] at h2
    exact (h l hlm).2.ne (tendsto_nhds_unique h1 h2)

/-- The derivative of `(1 - t) ^ (-q)` at `0` is `q`, as a limit of quotients. -/
theorem quotient (q : ℝ) :
    Tendsto (fun t : ℝ => ((1 - t) ^ (-q) - 1) / t) (𝓝[≠] 0) (𝓝 q) := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have h2 := h1.rpow_const (p := -q) (Or.inl (by norm_num))
  have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h2
  simp only [zero_add, sub_zero, Real.one_rpow, smul_eq_mul, mul_one, neg_mul_neg, one_mul] at h3
  exact h3.congr fun t => by rw [div_eq_inv_mul]

/-- Step 2. In the unit `u = x ^ (-q)` one step adds nearly `q c`. -/
theorem one_step {c q r : ℝ} (hc : 0 < c) (hq : 0 < q) {f : ℝ → ℝ}
    (hf : Tendsto (fun x => (x - f x) / x ^ (q + 1)) (𝓝[>] 0) (𝓝 c))
    {x : ℕ → ℝ} (hmem : ∀ n, x n ∈ Ioc 0 r) (hx : ∀ n, x (n + 1) = f (x n))
    (hlim : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => x (n + 1) ^ (-q) - x n ^ (-q)) atTop (𝓝 (q * c)) := by
  have hp : ∀ n, 0 < x n := fun n => (hmem n).1
  set t : ℕ → ℝ := fun n => (x n - f (x n)) / x n with ht
  -- `t u → c`
  have htu : Tendsto (fun n => t n * x n ^ (-q)) atTop (𝓝 c) := by
    refine (hf.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hp⟩)).congr fun n => ?_
    simp only [Function.comp, ht]
    rw [Real.rpow_add (hp n), Real.rpow_one, Real.rpow_neg (hp n).le]
    have := (Real.rpow_pos_of_pos (hp n) q).ne'
    have := (hp n).ne'
    field_simp
  -- so `t → 0`, because `1 / u = x ^ q → 0`
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => x n ^ q) atTop (𝓝 0) := by
      have := hlim.rpow_const (p := q) (Or.inr hq.le)
      rwa [Real.zero_rpow hq.ne'] at this
    have h2 := htu.mul h1
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    rw [mul_assoc, ← Real.rpow_add (hp n)]
    simp
  -- and `t > 0` in the end
  have htpos : ∀ᶠ n in atTop, t n ≠ 0 := by
    filter_upwards [htu.eventually (lt_mem_nhds hc)] with n hn h0
    rw [h0, zero_mul] at hn
    exact lt_irrefl _ hn
  have hquot := (quotient q).comp (tendsto_nhdsWithin_iff.2 ⟨ht0, htpos⟩)
  have hprod := htu.mul hquot
  rw [mul_comm c q] at hprod
  refine hprod.congr' ?_
  filter_upwards [htpos] with n hn
  have h1 : x (n + 1) = x n * (1 - t n) := by
    rw [hx]; simp only [ht]; have := (hp n).ne'; field_simp; ring
  have h2 : 0 < 1 - t n := by
    have := hp (n + 1)
    rw [h1] at this
    exact pos_of_mul_pos_right this (hp n).le
  simp only [Function.comp]
  rw [h1, Real.mul_rpow (hp n).le h2.le]
  field_simp

/-- Step 3, first half, by the lemma of Stolz for the sequences `u n` and `n`. -/
theorem many_steps {u : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 l) := by
  have h1 := h.cesaro
  simp only [Finset.sum_range_sub] at h1
  have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * u 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (u 0)
  have h3 := h1.add h2
  rw [add_zero] at h3
  exact h3.congr fun n => by rw [div_eq_inv_mul]; ring

/-- Part (b). -/
theorem rate {c q r : ℝ} (hc : 0 < c) (hq : 0 < q) {f : ℝ → ℝ}
    (hf : Tendsto (fun x => (x - f x) / x ^ (q + 1)) (𝓝[>] 0) (𝓝 c))
    {x : ℕ → ℝ} (hmem : ∀ n, x n ∈ Ioc 0 r) (hx : ∀ n, x (n + 1) = f (x n))
    (hlim : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / q) * x n) atTop (𝓝 (1 / (q * c) ^ (1 / q))) := by
  have hp : ∀ n, 0 < x n := fun n => (hmem n).1
  have hqc : 0 < q * c := mul_pos hq hc
  have h1 := many_steps (u := fun n => x n ^ (-q)) (one_step hc hq hf hmem hx hlim)
  have h2 := h1.rpow_const (p := -(1 / q)) (Or.inl hqc.ne')
  rw [Real.rpow_neg hqc.le, ← one_div] at h2
  refine h2.congr fun n => ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Real.div_rpow (Real.rpow_nonneg (hp n).le _) hn, ← Real.rpow_mul (hp n).le,
    Real.rpow_neg hn, div_inv_eq_mul, mul_comm]
  congr 1
  have : -q * -(1 / q) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- `top.fixed.slow.proof`. The function `f` is given on `(0, r]`; its values elsewhere play no
part. -/
theorem slow {c q r : ℝ} (hc : 0 < c) (hq : 0 < q) (hr : 0 < r) {f : ℝ → ℝ}
    (hpos : ∀ x ∈ Ioc 0 r, 0 < f x)
    (hf : Tendsto (fun x => (x - f x) / x ^ (q + 1)) (𝓝[Ioc 0 r] 0) (𝓝 c)) :
    (∃ δ, 0 < δ ∧ δ ≤ r ∧ (∀ x ∈ Ioc 0 δ, 0 < f x ∧ f x < x) ∧
      (ContinuousOn f (Ioc 0 δ) → ∀ x : ℕ → ℝ, x 0 ∈ Ioc 0 δ → (∀ n, x (n + 1) = f (x n)) →
        Tendsto x atTop (𝓝 0))) ∧
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ Ioc 0 r) → (∀ n, x (n + 1) = f (x n)) → Tendsto x atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / q) * x n) atTop (𝓝 (1 / (q * c) ^ (1 / q)))) := by
  rw [nhdsWithin_Ioc_eq_nhdsGT hr] at hf
  refine ⟨?_, fun x hmem hx hlim => rate hc hq hf hmem hx hlim⟩
  obtain ⟨δ, h0, hδ, h⟩ := below hc hr hpos hf
  exact ⟨δ, h0, hδ, h, fun hcont x h0 hx => (falls h hcont h0 hx).2⟩

/-- The first remark: `n x_n → 1` for `f x = x - x ^ 2` and every start in `(0, 1/2]`. -/
theorem remark_square {x : ℕ → ℝ} (h0 : x 0 ∈ Ioc (0 : ℝ) (1 / 2))
    (hx : ∀ n, x (n + 1) = x n - x n ^ 2) : Tendsto (fun n : ℕ => n * x n) atTop (𝓝 1) := by
  obtain ⟨hmem, hlim⟩ := falls (f := fun y => y - y ^ 2) (δ := 1 / 2)
    (fun y hy => ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1]⟩) (by fun_prop) h0 hx
  have hf : Tendsto (fun y : ℝ => (y - (y - y ^ 2)) / y ^ ((1 : ℝ) + 1)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : (0 : ℝ) < y := hy
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp; ring
  simpa using rate one_pos one_pos hf hmem hx hlim

/-- The second remark: `√n x_n → 1 / √2` for `f x = x - x ^ 3` and every start in `(0, 1/2]`. -/
theorem remark_cube {x : ℕ → ℝ} (h0 : x 0 ∈ Ioc (0 : ℝ) (1 / 2))
    (hx : ∀ n, x (n + 1) = x n - x n ^ 3) :
    Tendsto (fun n : ℕ => √n * x n) atTop (𝓝 (1 / √2)) := by
  obtain ⟨hmem, hlim⟩ := falls (f := fun y => y - y ^ 3) (δ := 1 / 2)
    (fun y hy => ⟨by
      have h1 := hy.1
      have h2 : y ^ 2 < 1 := by nlinarith [hy.2]
      nlinarith [mul_pos h1 (sub_pos.2 h2)], by have := pow_pos hy.1 3; linarith⟩)
    (by fun_prop) h0 hx
  have hf : Tendsto (fun y : ℝ => (y - (y - y ^ 3)) / y ^ ((2 : ℝ) + 1)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : (0 : ℝ) < y := hy
    rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp; ring
  simpa [Real.sqrt_eq_rpow] using rate one_pos two_pos hf hmem hx hlim

end Arche.Lessons.Next.N14Fixed.Slow
