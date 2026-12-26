import Arche.Lessons.Next.N3Radicals.Star

/-! # Once round all points (`x.fld.parameter.large-circle`) -/

namespace Arche.Lessons.Next.N3Radicals.LargeCircle

open Polynomial Set Topology unitInterval Arche.Lessons.Next.N3Radicals.Star

variable {n : ℕ}

/-- The circle `t = R e^{iθ}` with `θ` from `0` to `2π`. -/
noncomputable def big (R : ℝ) : Path (R : ℂ) (R : ℂ) where
  toFun s := R * Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-! ### Step 1. A large circle -/

/-- `n` different roots of `f_t` are all its roots, and then `t ∈ B`. -/
theorem full (hn : 2 ≤ n) [NeZero n] {t : ℂ} {r : ZMod n → ℂ} (hr : Function.Injective r)
    (h : ∀ k, (fam n t).IsRoot (r k)) :
    t ∈ B n ∧ ∀ x, (fam n t).IsRoot x ↔ ∃ k, r k = x := by
  classical
  have hset : {x | (fam n t).IsRoot x} = ((fam n t).roots.toFinset : Set ℂ) := by
    ext x; simp [(fam_monic hn t).ne_zero]
  have hfin : {x | (fam n t).IsRoot x}.Finite := by rw [hset]; exact Finset.finite_toSet _
  have hle : {x | (fam n t).IsRoot x}.ncard ≤ n := by
    rw [hset, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fam_natDegree hn t).le)
  have hcard : (range r).ncard = n := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hr, Set.ncard_univ, Nat.card_zmod]
  have heq : range r = {x | (fam n t).IsRoot x} :=
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨k, rfl⟩; exact h k) (by rw [hcard]; exact hle) hfin
  exact ⟨(ncard_iff hn).1 (by rw [← heq, hcard]), fun x => (Set.ext_iff.1 heq x).symm⟩

/-- The `n`-th roots `y_k` of `-1`, at equal distances on the unit circle. -/
noncomputable def place (n : ℕ) (k : ZMod n) : ℂ :=
  Complex.exp (Real.pi * Complex.I / n) * Complex.exp (2 * Real.pi * Complex.I / n) ^ k.val

theorem place_pow [NeZero n] (k : ZMod n) : place n k ^ n = -1 := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [place, mul_pow, ← pow_mul, mul_comm k.val, pow_mul,
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one, one_pow, mul_one,
    ← Complex.exp_natCast_mul, mul_div_cancel₀ _ h0, Complex.exp_pi_mul_I]

theorem place_succ [NeZero n] (k : ZMod n) :
    place n (k + 1) = Complex.exp (2 * Real.pi * Complex.I / n) * place n k := by
  have h := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one
  have : Complex.exp (2 * Real.pi * Complex.I / n) ^ (k + 1).val =
      Complex.exp (2 * Real.pi * Complex.I / n) ^ (k.val + 1) := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add, ZMod.val_one_eq_one_mod,
      ← pow_eq_pow_mod _ h, ← pow_add]
  rw [place, place, this, pow_succ]; ring

theorem place_injective [NeZero n] : Function.Injective (place n) := fun j k h =>
  ZMod.val_injective n ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).pow_inj
    (ZMod.val_lt j) (ZMod.val_lt k) (mul_left_cancel₀ (Complex.exp_ne_zero _) h))

/-- For small `ε` the equation `yⁿ - εy + 1 = 0` has a root near each `y_k`, continuous in `ε`. -/
theorem small [NeZero n] {κ : ℝ} (hκ : 0 < κ) : ∃ e > 0, ∃ Y : ZMod n → ℂ → ℂ, ∀ k,
    ContinuousOn (Y k) (Metric.ball 0 e) ∧ ∀ ε ∈ Metric.ball (0 : ℂ) e,
      Y k ε ∈ Metric.ball (place n k) κ ∧ Y k ε ^ n - ε * Y k ε + 1 = 0 := by
  let G : ℂ × ℂ → ℂ := fun p => p.2 ^ n - p.1 * p.2 + 1
  have hG : ContDiff ℝ 1 G := by fun_prop
  have key (k : ZMod n) := by
    have h0 : place n k ≠ 0 := fun h => by
      have := place_pow k; rw [h, zero_pow (NeZero.ne n)] at this; norm_num at this
    have hd : HasDerivAt (fun y => G (0, y)) (n * place n k ^ (n - 1)) (place n k) := by
      have : (fun y => G (0, y)) = fun y => y ^ n + 1 := by ext y; simp [G]
      rw [this]; exact (hasDerivAt_pow n _).add_const 1
    exact implicit hG (by simp [G, place_pow]) hd
      (mul_ne_zero (by exact_mod_cast NeZero.ne n) (pow_ne_zero _ h0))
      (Metric.ball_mem_nhds (place n k) hκ)
  choose r hr ρ hρ Y hY hY' using key
  have hN : (⋂ k, Metric.ball (0 : ℂ) (r k)) ∈ 𝓝 0 :=
    Filter.iInter_mem.2 fun k => Metric.ball_mem_nhds _ (hr k)
  obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.1 hN
  have hs (k) {ε} (h : ε ∈ Metric.ball (0 : ℂ) e) : ε ∈ Metric.ball (0 : ℂ) (r k) :=
    mem_iInter.1 (hsub h) k
  exact ⟨e, he, Y, fun k => ⟨(hY k).mono fun ε h => hs k h, fun ε h =>
    ⟨(hY' k ε (hs k h)).1, ((hY' k ε (hs k h)).2.2 _ (hY' k ε (hs k h)).2.1).2 rfl⟩⟩⟩

/-- With `mⁿ = t` and `x = m y` the equation `f_t(x) = 0` becomes `yⁿ - εy + 1 = 0`. -/
theorem change (hn : 2 ≤ n) {m y : ℂ} (hm : m ≠ 0)
    (h : y ^ n - n / m ^ (n - 1) * y + 1 = 0) : (fam n (m ^ n)).IsRoot (m * y) := by
  have h2 : m ^ n = m ^ (n - 1) * m := by rw [← pow_succ]; congr 1; omega
  have h3 : m ^ n * (n / m ^ (n - 1)) = n * m := by
    rw [h2]; field_simp
  rw [root_iff, mul_pow]
  linear_combination m ^ n * h + y * h3

theorem cycle (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) : ∃ R₀ > 0, ∀ R : ℝ, R₀ < R →
    (∀ s, big R s ∈ B n) ∧ ∃ r : ZMod n → ℂ, Function.Injective r ∧
      (∀ x, (fam n R).IsRoot x ↔ ∃ k, r k = x) ∧
      (∀ k, ‖r k / (R ^ ((n : ℝ)⁻¹) : ℝ) - place n k‖ < κ) ∧
      ∀ k, Moves n (big R) (r k) (r (k + 1)) := by
  have : NeZero n := ⟨by omega⟩
  -- a radius for which the discs round the `y_k` are disjoint
  obtain ⟨μ, ⟨hμ, hμκ⟩, hμ0⟩ : ∃ μ : ℝ, ((∀ p : ZMod n × ZMod n, p.1 ≠ p.2 →
      2 * μ < dist (place n p.1) (place n p.2)) ∧ μ < κ) ∧ 0 < μ := by
    refine ((Filter.Eventually.and (Filter.eventually_all.2 fun p => ?_) ?_).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    · by_cases hp : p.1 = p.2
      · exact Filter.Eventually.of_forall fun _ h => absurd hp h
      · have hpos := dist_pos.2 fun h => hp (place_injective h)
        have : Filter.Tendsto (fun μ : ℝ => 2 * μ) (𝓝[>] 0) (𝓝 (2 * 0)) :=
          ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [mul_zero] at this
        exact (this.eventually_lt_const hpos).mono fun _ h _ => h
    · exact nhdsWithin_le_nhds (Iio_mem_nhds hκ)
  have hsep {j k : ZMod n} {w : ℂ} (h : w ∈ Metric.ball (place n j) μ)
      (h' : w ∈ Metric.ball (place n k) μ) : j = k := by
    by_contra hjk
    have h1 := hμ (j, k) hjk
    have h2 := dist_triangle_left (place n j) (place n k) w
    rw [Metric.mem_ball] at h h'
    simp only at h1; linarith
  obtain ⟨e, he, Y, hY⟩ := small (n := n) hμ0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨(max 1 (n / e)) ^ n, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := lt_trans (by positivity) hR
  -- `P = ⁿ√R`
  let P : ℝ := R ^ ((n : ℝ)⁻¹)
  have hP0 : 0 < P := Real.rpow_pos_of_pos hR0 _
  have hPn : P ^ n = R := Real.rpow_inv_natCast_pow hR0.le (by omega)
  have hP : max 1 (n / e) < P :=
    lt_of_pow_lt_pow_left₀ n hP0.le (by rw [hPn]; exact hR)
  change _ ∧ ∃ r : ZMod n → ℂ, _ ∧ _ ∧ (∀ k, ‖r k / (P : ℂ) - _‖ < κ) ∧ _
  clear_value P
  have hP1 : 1 < P := (le_max_left _ _).trans_lt hP
  have hPe : n / P ^ (n - 1) < e := by
    have h1 : P ≤ P ^ (n - 1) := le_self_pow₀ hP1.le (by omega)
    have h2 := (le_max_right 1 (n / e)).trans_lt hP
    rw [div_lt_iff₀ he] at h2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  -- the factor `m = ⁿ√R e^{iθ/n}`
  let q : I → ℂ := fun s => Complex.exp (((2 * Real.pi * (s : ℝ) / n : ℝ) : ℂ) * Complex.I)
  have hqc : Continuous q := by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    fun_prop
  have hqn (s : I) : ‖q s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let m : I → ℂ := fun s => P * q s
  have hmc : Continuous m := continuous_const.mul hqc
  have hmn (s : I) : ‖m s‖ = P := by
    simp only [m]; rw [norm_mul, hqn, mul_one, Complex.norm_real, Real.norm_of_nonneg hP0.le]
  have hm0 (s : I) : m s ≠ 0 := norm_ne_zero_iff.1 (by rw [hmn]; exact hP0.ne')
  have hmt (s : I) : m s ^ n = big R s := by
    have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    change (P * Complex.exp _) ^ n = (R : ℂ) * Complex.exp _
    rw [mul_pow, ← Complex.exp_natCast_mul, ← hPn]
    push_cast
    congr 2; field_simp
  let ε : I → ℂ := fun s => n / m s ^ (n - 1)
  have hεc : Continuous ε := continuous_const.div (hmc.pow _) fun s => pow_ne_zero _ (hm0 s)
  have hε (s : I) : ε s ∈ Metric.ball (0 : ℂ) e := by
    rw [mem_ball_zero_iff, norm_div, norm_pow, hmn, Complex.norm_natCast]; exact hPe
  -- the roots along the circle
  have hroot (k : ZMod n) (s : I) : (fam n (big R s)).IsRoot (m s * Y k (ε s)) := by
    rw [← hmt]; exact change hn (hm0 s) ((hY k).2 _ (hε s)).2
  have hinj (s : I) : Function.Injective fun k => m s * Y k (ε s) := fun j k h =>
    hsep ((hY j).2 _ (hε s)).1 (mul_left_cancel₀ (hm0 s) h ▸ ((hY k).2 _ (hε s)).1)
  have q0 : m 0 = P := by simp [m, q]
  have q1 : m 1 = P * Complex.exp (2 * Real.pi * Complex.I / n) := by
    simp only [m, q]; congr 2; push_cast; simp; ring
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hall := (full hn (hinj 0) fun k => hroot k 0).2
  refine ⟨fun s => (full hn (hinj s) fun k => hroot k s).1, fun k => m 0 * Y k (ε 0), hinj 0,
    by simpa using hall, fun k => ?_, fun k => ?_⟩
  · have := ((hY k).2 _ (hε 0)).1
    rw [Metric.mem_ball, Complex.dist_eq] at this
    simp only [q0]
    rw [mul_div_cancel_left₀ _ hPC]; exact this.trans hμκ
  · refine ⟨⟨fun s => m s * Y k (ε s), hmc.mul ((hY k).1.comp_continuous hεc hε)⟩, rfl, ?_,
      hroot k⟩
    -- the end is a root for `θ = 0`, and it lies near the next place
    change m 1 * Y k (ε 1) = _
    have h1 := hroot k 1
    rw [show big R 1 = big R 0 by simp] at h1
    obtain ⟨j, hj⟩ := (hall _).1 h1
    have hj : m 0 * Y j (ε 0) = m 1 * Y k (ε 1) := hj
    have h2 : Y j (ε 0) = Complex.exp (2 * Real.pi * Complex.I / n) * Y k (ε 1) := by
      rw [q0, q1, mul_assoc] at hj; exact mul_left_cancel₀ hPC hj
    have h3 : Y j (ε 0) ∈ Metric.ball (place n (k + 1)) μ := by
      have h4 := ((hY k).2 _ (hε 1)).1
      have h5 : ‖Complex.exp (2 * Real.pi * Complex.I / n)‖ = 1 :=
        (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).norm'_eq_one (NeZero.ne n)
      rw [Metric.mem_ball, Complex.dist_eq] at h4 ⊢
      rwa [h2, place_succ, ← mul_sub, norm_mul, h5, one_mul]
    rw [← hj, hsep ((hY j).2 _ (hε 0)).1 h3]

/-! ### Step 2. Two loops one after the other -/

theorem rad_three : rad 3 = √3 := by
  rw [rad, Real.sqrt_eq_rpow]; norm_num

theorem unit_three {ω : ℂ} : ω ^ (3 - 1) = 1 ↔ ω = 1 ∨ ω = -1 := by
  change ω ^ 2 = 1 ↔ _
  rw [← sub_eq_zero, show ω ^ 2 - 1 = (ω - 1) * (ω + 1) by ring, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

theorem two_loops : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    (∀ s, (loop 3 1 ε).trans (loop 3 (-1) ε) s ∈ B 3) ∧
      Moves 3 ((loop 3 1 ε).trans (loop 3 (-1) ε)) √3 (-√3) ∧
      Moves 3 ((loop 3 1 ε).trans (loop 3 (-1) ε)) (-√3) 0 ∧
      Moves 3 ((loop 3 1 ε).trans (loop 3 (-1) ε)) 0 √3 := by
  obtain ⟨-, ⟨-, ε₀, h0, h⟩, -⟩ := star (n := 3) (by norm_num)
  refine ⟨ε₀, h0, fun ε hε hε' => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h ε hε hε' 1 (by norm_num)
  obtain ⟨b1, b2, b3, b4⟩ := h ε hε hε' (-1) (by norm_num)
  have hs : (√3 : ℂ) ≠ 0 := by simp
  have hs' : (√3 : ℂ) ≠ -√3 := fun h => hs (self_eq_neg.1 h)
  simp only [rad_three, one_mul, neg_mul] at a2 a3 a4 b2 b3 b4
  have hr (ω : ℂ) (h : ω ^ (3 - 1) = 1) : (fam 3 0).IsRoot (ω * √3) :=
    (roots_zero (by norm_num)).2 (Or.inr ⟨ω, h, by rw [rad_three]⟩)
  exact ⟨trans_mem a1 b1, moves_trans id a3 b2,
    moves_trans id (a4 _ (by simpa using hr (-1) (by norm_num)) (neg_ne_zero.2 hs) hs'.symm) b3,
    moves_trans id a2 (b4 _ (by simpa using hr 1 (by norm_num)) hs hs')⟩

/-- `x.fld.parameter.large-circle.solution`. (a) For large `R` the circle `t = R e^{iθ}` lies in
`B`, and the `n` roots `r_k` of `f_R`, `k` modulo `n`, move in one cycle `r_k ↦ r_{k+1}`; here
`r_k / ⁿ√R` is as near as one likes to the `k`-th of the roots of `yⁿ = -1`, in their order on the
unit circle. (b) For `n = 3` the excluded points are `2` and `-2`, and the roots of `f_0` are `0`,
`√3` and `-√3`. The loop first round `2` and then round `-2` moves `√3 ↦ -√3 ↦ 0 ↦ √3`. -/
theorem large_circle :
    (∀ n : ℕ, 2 ≤ n → ∀ κ > 0, ∃ R₀ > 0, ∀ R : ℝ, R₀ < R →
      (∀ s, big R s ∈ B n) ∧ ∃ r : ZMod n → ℂ, Function.Injective r ∧
        (∀ x, (fam n R).IsRoot x ↔ ∃ k, r k = x) ∧
        (∀ k, ‖r k / (R ^ ((n : ℝ)⁻¹) : ℝ) - place n k‖ < κ) ∧
        ∀ k, Moves n (big R) (r k) (r (k + 1))) ∧
    (∀ t, t ∉ B 3 ↔ t = 2 ∨ t = -2) ∧
    (∀ x, (fam 3 0).IsRoot x ↔ x = 0 ∨ x = √3 ∨ x = -√3) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ s, (loop 3 1 ε).trans (loop 3 (-1) ε) s ∈ B 3) ∧
        Moves 3 ((loop 3 1 ε).trans (loop 3 (-1) ε)) √3 (-√3) ∧
        Moves 3 ((loop 3 1 ε).trans (loop 3 (-1) ε)) (-√3) 0 ∧
        Moves 3 ((loop 3 1 ε).trans (loop 3 (-1) ε)) 0 √3 := by
  refine ⟨fun n hn κ hκ => cycle hn hκ, fun t => ?_, fun x => ?_, two_loops⟩
  · rw [compl_B (by norm_num)]
    simp only [unit_three]
    norm_num [or_and_right, exists_or]
  · rw [roots_zero (by norm_num), rad_three]
    simp only [unit_three]
    simp [or_and_right, exists_or]

end Arche.Lessons.Next.N3Radicals.LargeCircle
