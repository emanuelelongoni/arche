import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
Banach algebras: the geometric series, the invertible elements, the radius `r(a)`.

A Banach algebra is a complete normed `ℂ`-algebra with `‖1‖ = 1`; so `1 ≠ 0`.
`spectrum ℂ a` is by definition the set of `l` for which `l - a` is not a unit.
-/

namespace Arche.Lessons.BanachAlgebras.Algebra

open Filter Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- `r(a)`, the infimum of the numbers `‖a ^ n‖ ^ (1 / n)` for `n ≥ 1`. -/
noncomputable def radius (a : A) : ℝ :=
  sInf ((fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) '' Set.Ici 1)

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] in
/-- The idea and the limit in step 1: a convergent geometric series inverts `1 - x`. -/
theorem inverse_of_summable {x : A} (hx : Summable fun n : ℕ => x ^ n) :
    (1 - x) * ∑' n : ℕ, x ^ n = 1 ∧ (∑' n : ℕ, x ^ n) * (1 - x) = 1 := by
  have h0 : Tendsto (fun n : ℕ => 1 - x ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hx.tendsto_atTop_zero
  have hs := hx.hasSum.tendsto_sum_nat
  constructor
  · refine tendsto_nhds_unique ((hs.const_mul (1 - x)).congr fun n => ?_) h0
    exact mul_neg_geom_sum x n
  · refine tendsto_nhds_unique ((hs.mul_const (1 - x)).congr fun n => ?_) h0
    exact geom_sum_mul_neg x n

omit [NormedAlgebra ℂ A] in
/-- Step 1. The series converges for `‖x‖ < 1`, since `‖x ^ n‖ ≤ ‖x‖ ^ n`. -/
theorem near_one {x : A} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => x ^ n) ∧
      (1 - x) * ∑' n : ℕ, x ^ n = 1 ∧ (∑' n : ℕ, x ^ n) * (1 - x) = 1 := by
  have hs : Summable (fun n : ℕ => x ^ n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx)
      fun n => norm_pow_le x n
  exact ⟨hs, inverse_of_summable hs⟩

omit [NormedAlgebra ℂ A] in
/-- Step 2, the estimate: `a - h` is invertible for `‖h‖ ≤ 1 / (2 ‖a⁻¹‖)`, with
the inverse `∑ (a⁻¹ h) ^ n a⁻¹`, and the inverses differ by at most `2 ‖a⁻¹‖ ² ‖h‖`. -/
theorem near_unit (a : Aˣ) (h : A) (hh : ‖h‖ ≤ 1 / (2 * ‖(↑a⁻¹ : A)‖)) :
    ∃ v : Aˣ, (v : A) = a - h ∧ (↑v⁻¹ : A) = (∑' n : ℕ, (↑a⁻¹ * h) ^ n) * ↑a⁻¹ ∧
      ‖(↑v⁻¹ : A) - ↑a⁻¹‖ ≤ 2 * ‖(↑a⁻¹ : A)‖ ^ 2 * ‖h‖ := by
  have : Nontrivial A := NormOneClass.nontrivial
  have hpos : 0 < ‖(↑a⁻¹ : A)‖ := norm_pos_iff.2 a⁻¹.ne_zero
  set y : A := ↑a⁻¹ * h with hy
  have hy1 : ‖y‖ ≤ ‖(↑a⁻¹ : A)‖ * ‖h‖ := norm_mul_le _ _
  have hy2 : ‖y‖ ≤ 1 / 2 := by
    refine hy1.trans ((mul_le_mul_of_nonneg_left hh hpos.le).trans (le_of_eq ?_))
    field_simp
  obtain ⟨hs, h1, h2⟩ := near_one (x := y) (by linarith)
  have hay : (a : A) - h = a * (1 - y) := by
    rw [hy, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨⟨a - h, (∑' n : ℕ, y ^ n) * ↑a⁻¹, ?_, ?_⟩, rfl, rfl, ?_⟩
  · rw [hay, mul_assoc, ← mul_assoc (1 - y), h1, one_mul, Units.mul_inv]
  · rw [hay, mul_assoc, ← mul_assoc (↑a⁻¹ : A), Units.inv_mul, one_mul, h2]
  change ‖(∑' n : ℕ, y ^ n) * ↑a⁻¹ - ↑a⁻¹‖ ≤ _
  have hsplit : (∑' n : ℕ, y ^ n) * ↑a⁻¹ - ↑a⁻¹ = (∑' n : ℕ, y ^ (n + 1)) * ↑a⁻¹ := by
    rw [hs.tsum_eq_zero_add, pow_zero, add_mul, one_mul, add_sub_cancel_left]
  have hg : HasSum (fun n : ℕ => ‖y‖ ^ (n + 1)) ((1 - ‖y‖)⁻¹ * ‖y‖) := by
    simpa [pow_succ] using
      (hasSum_geometric_of_lt_one (norm_nonneg y) (by linarith)).mul_right ‖y‖
  have htail : ‖∑' n : ℕ, y ^ (n + 1)‖ ≤ (1 - ‖y‖)⁻¹ * ‖y‖ :=
    tsum_of_norm_bounded hg fun n => norm_pow_le y (n + 1)
  have hinv : (1 - ‖y‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [hsplit]
  calc ‖(∑' n : ℕ, y ^ (n + 1)) * ↑a⁻¹‖ ≤ ((1 - ‖y‖)⁻¹ * ‖y‖) * ‖(↑a⁻¹ : A)‖ :=
        (norm_mul_le _ _).trans (by gcongr)
    _ ≤ (2 * (‖(↑a⁻¹ : A)‖ * ‖h‖)) * ‖(↑a⁻¹ : A)‖ := by gcongr
    _ = _ := by ring

omit [NormedAlgebra ℂ A] in
/-- Step 2. Part (b): the invertible elements form an open set, on which taking
the inverse is continuous. -/
theorem units_open_continuous :
    IsOpen {a : A | IsUnit a} ∧ ContinuousOn (Ring.inverse : A → A) {a : A | IsUnit a} := by
  have : Nontrivial A := NormOneClass.nontrivial
  constructor
  · rw [Metric.isOpen_iff]
    rintro _ ⟨a, rfl⟩
    have hpos : 0 < ‖(↑a⁻¹ : A)‖ := norm_pos_iff.2 a⁻¹.ne_zero
    refine ⟨1 / (2 * ‖(↑a⁻¹ : A)‖), by positivity, fun b hb => ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hb
    obtain ⟨v, hv, -⟩ := near_unit a (a - b) hb.le
    exact ⟨v, by rw [hv]; abel⟩
  · rintro _ ⟨a, rfl⟩
    have hpos : 0 < ‖(↑a⁻¹ : A)‖ := norm_pos_iff.2 a⁻¹.ne_zero
    refine ContinuousAt.continuousWithinAt ?_
    have h0 : Tendsto (fun b : A => ‖(a : A) - b‖) (𝓝 (a : A)) (𝓝 0) := by
      simpa using ((continuous_const.sub continuous_id).norm.tendsto (a : A) :
        Tendsto (fun b : A => ‖(a : A) - b‖) _ _)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using h0.const_mul (2 * ‖(↑a⁻¹ : A)‖ ^ 2))
    filter_upwards [h0.eventually_lt_const (show 0 < 1 / (2 * ‖(↑a⁻¹ : A)‖) by positivity)]
      with b hb
    obtain ⟨v, hv, -, hle⟩ := near_unit a (a - b) hb.le
    have hvb : (v : A) = b := by rw [hv]; abel
    rw [← hvb, Ring.inverse_unit, Ring.inverse_unit, hvb]
    exact hle

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] in
theorem radius_le (a : A) {n : ℕ} (hn : 1 ≤ n) : radius a ≤ ‖a ^ n‖ ^ (1 / (n : ℝ)) :=
  csInf_le ⟨0, by rintro _ ⟨n, -, rfl⟩; positivity⟩ ⟨n, hn, rfl⟩

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] in
theorem radius_nonneg (a : A) : 0 ≤ radius a :=
  Real.sInf_nonneg (by rintro _ ⟨n, -, rfl⟩; positivity)

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] in
theorem radius_le_norm (a : A) : radius a ≤ ‖a‖ := by
  simpa using radius_le a (le_refl 1)

theorem root_le_iff {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    x ^ (1 / (n : ℝ)) ≤ t ↔ x ≤ t ^ n := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos hx ht (by exact_mod_cast hn), Real.rpow_natCast]

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] in
/-- Since `r(a)` is the infimum, `r(a) ^ n ≤ ‖a ^ n‖`. -/
theorem radius_pow_le (a : A) {n : ℕ} (hn : 1 ≤ n) : radius a ^ n ≤ ‖a ^ n‖ := by
  have h := pow_le_pow_left₀ (radius_nonneg a) (radius_le a hn) n
  rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)] at h

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- Step 3, the division `n = q m + s`: for `t > r(a)` the powers are at most `C t ^ n`. -/
theorem growth (a : A) {t : ℝ} (ht : radius a < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a ^ n‖ ≤ C * t ^ n := by
  have ht0 : 0 < t := (radius_nonneg a).trans_lt ht
  obtain ⟨_, ⟨m, hm, rfl⟩, hmt⟩ := exists_lt_of_csInf_lt
    (Set.Nonempty.image _ ⟨1, Set.mem_Ici.2 le_rfl⟩) ht
  have hm1 : 1 ≤ m := hm
  have ham : ‖a ^ m‖ ≤ t ^ m := (root_le_iff (norm_nonneg _) ht0.le hm1).1 hmt.le
  refine ⟨max (‖a‖ / t) 1 ^ m, by positivity, fun n => ?_⟩
  set q := n / m
  set s := n % m
  have hs : s < m := Nat.mod_lt _ hm1
  have hn : n = m * q + s := (Nat.div_add_mod n m).symm
  have has : ‖a‖ ^ s ≤ max (‖a‖ / t) 1 ^ m * t ^ s := by
    have h1 : (‖a‖ / t) ^ s ≤ max (‖a‖ / t) 1 ^ m :=
      (pow_le_pow_left₀ (by positivity) (le_max_left _ _) s).trans
        (pow_le_pow_right₀ (le_max_right _ _) hs.le)
    calc ‖a‖ ^ s = (‖a‖ / t) ^ s * t ^ s := by rw [← mul_pow, div_mul_cancel₀ _ ht0.ne']
      _ ≤ _ := by gcongr
  calc ‖a ^ n‖ = ‖(a ^ m) ^ q * a ^ s‖ := by rw [← pow_mul, ← pow_add, ← hn]
    _ ≤ ‖a ^ m‖ ^ q * ‖a‖ ^ s :=
        (norm_mul_le _ _).trans (by gcongr <;> exact norm_pow_le _ _)
    _ ≤ (t ^ m) ^ q * (max (‖a‖ / t) 1 ^ m * t ^ s) := by gcongr
    _ = max (‖a‖ / t) 1 ^ m * t ^ (m * q + s) := by rw [pow_add, pow_mul]; ring
    _ = _ := by rw [← hn]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- Step 3. The limit in (c) exists and is the infimum. -/
theorem radius_limit (a : A) :
    Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (radius a)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn using hl.trans_le (radius_le a hn)
  · obtain ⟨t, hrt, htu⟩ := exists_between hu
    have ht0 : 0 < t := (radius_nonneg a).trans_lt hrt
    obtain ⟨C, hC, hbound⟩ := growth a hrt
    have hroot : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ)) * t) atTop (𝓝 t) := by
      have h := (tendsto_const_nhds (x := C) (f := atTop (α := ℕ))).rpow
        tendsto_one_div_atTop_nhds_zero_nat (Or.inl hC.ne')
      simpa using h.mul_const t
    filter_upwards [hroot.eventually_lt_const htu, eventually_ge_atTop 1] with n hn hn1
    refine lt_of_le_of_lt ?_ hn
    rw [root_le_iff (norm_nonneg _) (by positivity) hn1, mul_pow, one_div,
      Real.rpow_inv_natCast_pow hC.le (by omega)]
    exact hbound n

/-- Step 4. For `|l| > r(a)` the series `∑ l ^ (-n-1) a ^ n` converges to the
inverse of `l - a`. -/
theorem large_numbers (a : A) {l : ℂ} (hl : radius a < ‖l‖) :
    Summable (fun n : ℕ => l⁻¹ ^ (n + 1) • a ^ n) ∧
      (algebraMap ℂ A l - a) * ∑' n : ℕ, l⁻¹ ^ (n + 1) • a ^ n = 1 ∧
      (∑' n : ℕ, l⁻¹ ^ (n + 1) • a ^ n) * (algebraMap ℂ A l - a) = 1 := by
  have hl0 : l ≠ 0 := norm_pos_iff.1 ((radius_nonneg a).trans_lt hl)
  obtain ⟨p, hrp, hpl⟩ := exists_between hl
  have hp0 : 0 < p := (radius_nonneg a).trans_lt hrp
  have hev : ∀ᶠ n : ℕ in atTop, ‖a ^ n‖ ≤ p ^ n := by
    filter_upwards [(radius_limit a).eventually_lt_const hrp, eventually_ge_atTop 1]
      with n hn hn1 using (root_le_iff (norm_nonneg _) hp0.le hn1).1 hn.le
  have hs : Summable fun n : ℕ => (l⁻¹ • a) ^ n := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (r := p / ‖l‖) (by positivity)
        ((div_lt_one (by linarith)).2 hpl)) ?_
    filter_upwards [hev] with n hn
    rw [smul_pow, norm_smul, norm_pow, norm_inv, div_pow, div_eq_inv_mul, ← inv_pow]
    gcongr
  have hterm : (fun n : ℕ => l⁻¹ ^ (n + 1) • a ^ n) = fun n => l⁻¹ • (l⁻¹ • a) ^ n := by
    funext n; rw [smul_pow, smul_smul, pow_succ']
  have hfac : algebraMap ℂ A l - a = l • (1 - l⁻¹ • a) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hl0, one_smul, Algebra.algebraMap_eq_smul_one]
  obtain ⟨h1, h2⟩ := inverse_of_summable hs
  rw [hterm]
  refine ⟨hs.const_smul _, ?_, ?_⟩
  · rw [hs.tsum_const_smul, hfac, smul_mul_smul_comm, h1, mul_inv_cancel₀ hl0, one_smul]
  · rw [hs.tsum_const_smul, hfac, smul_mul_smul_comm, h2, inv_mul_cancel₀ hl0, one_smul]

theorem unit_of_radius_lt (a : A) {l : ℂ} (hl : radius a < ‖l‖) :
    IsUnit (algebraMap ℂ A l - a) :=
  ⟨⟨_, _, (large_numbers a hl).2.1, (large_numbers a hl).2.2⟩, rfl⟩

theorem spectrum_bound (a : A) {l : ℂ} (hl : l ∈ spectrum ℂ a) : ‖l‖ ≤ radius a :=
  not_lt.1 fun h => hl (unit_of_radius_lt a h)

theorem spectrum_closed (a : A) : IsClosed (spectrum ℂ a) := by
  have h : spectrum ℂ a = ((fun l : ℂ => algebraMap ℂ A l - a) ⁻¹' {b : A | IsUnit b})ᶜ := rfl
  rw [h]
  exact (units_open_continuous.1.preimage
    ((algebraMapCLM ℂ A).continuous.sub continuous_const)).isClosed_compl

theorem spectrum_compact (a : A) : IsCompact (spectrum ℂ a) :=
  Metric.isCompact_of_isClosed_isBounded (spectrum_closed a)
    (Metric.isBounded_closedBall.subset fun _ hl =>
      mem_closedBall_zero_iff.2 (spectrum_bound a hl))

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- An invertible element has a
positive radius, since `1 ≤ ‖a ^ n‖ ‖a⁻¹‖ ^ n`. -/
theorem radius_pos_of_unit (a : Aˣ) : 0 < radius (a : A) := by
  have : Nontrivial A := NormOneClass.nontrivial
  have hpos : 0 < ‖(↑a⁻¹ : A)‖ := norm_pos_iff.2 a⁻¹.ne_zero
  refine lt_of_lt_of_le (inv_pos.2 hpos) (ge_of_tendsto (radius_limit (a : A)) ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : 1 ≤ ‖(a : A) ^ n‖ * ‖(↑a⁻¹ : A)‖ ^ n := by
    calc (1 : ℝ) = ‖(a : A) ^ n * (↑a⁻¹ : A) ^ n‖ := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow,
            Units.mul_inv, norm_one]
      _ ≤ _ := (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le _ _)
  have h2 : ‖(↑a⁻¹ : A)‖⁻¹ ^ n ≤ ‖(a : A) ^ n‖ := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]; exact h1
  calc ‖(↑a⁻¹ : A)‖⁻¹ = (‖(↑a⁻¹ : A)‖⁻¹ ^ n) ^ (1 / (n : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by positivity)

omit [CompleteSpace A] in
/-- The last step of both proofs about the spectrum. If `r(a) = 0`, then `0` is a spectral value. -/
theorem radius_zero (a : A) (hr : radius a = 0) : (0 : ℂ) ∈ spectrum ℂ a := by
  intro h
  change IsUnit (algebraMap ℂ A 0 - a) at h
  rw [map_zero, zero_sub, IsUnit.neg_iff] at h
  obtain ⟨u, rfl⟩ := h
  exact (radius_pos_of_unit u).ne' hr

/-- What a spectral value of size `r(a)` says: the spectrum is not empty, and the largest
absolute value in it is the limit of `‖a ^ n‖ ^ (1 / n)`. -/
theorem largest_of_exists (a : A) (h : ∃ l ∈ spectrum ℂ a, ‖l‖ = radius a) :
    (spectrum ℂ a).Nonempty ∧ ∃ r : ℝ, IsGreatest ((fun l : ℂ => ‖l‖) '' spectrum ℂ a) r ∧
      Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 r) := by
  obtain ⟨l, hl, hr⟩ := h
  refine ⟨⟨l, hl⟩, radius a, ⟨⟨l, hl, hr⟩, ?_⟩, radius_limit a⟩
  rintro _ ⟨m, hm, rfl⟩
  exact spectrum_bound a hm

variable (A) in
/-- ana.banach-algebras.algebra.proof. Parts (a), (b), (c), and the remark that the
spectrum is closed and lies in the disc of radius `r(a) ≤ ‖a‖`. -/
theorem algebra :
    (∀ x : A, ‖x‖ < 1 → Summable (fun n : ℕ => x ^ n) ∧
      (1 - x) * ∑' n : ℕ, x ^ n = 1 ∧ (∑' n : ℕ, x ^ n) * (1 - x) = 1) ∧
    (IsOpen {a : A | IsUnit a} ∧
      ContinuousOn (Ring.inverse : A → A) {a : A | IsUnit a}) ∧
    (∀ a : A, Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop
        (𝓝 (sInf ((fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) '' Set.Ici 1))) ∧
      ∀ l : ℂ, radius a < ‖l‖ → IsUnit (algebraMap ℂ A l - a)) ∧
    ∀ a : A, IsClosed (spectrum ℂ a) ∧ (∀ l ∈ spectrum ℂ a, ‖l‖ ≤ radius a) ∧
      radius a ≤ ‖a‖ :=
  ⟨fun _ hx => near_one hx, units_open_continuous,
    fun a => ⟨radius_limit a, fun _ hl => unit_of_radius_lt a hl⟩,
    fun a => ⟨spectrum_closed a, fun _ hl => spectrum_bound a hl, radius_le_norm a⟩⟩

end Arche.Lessons.BanachAlgebras.Algebra
