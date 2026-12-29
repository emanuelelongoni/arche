import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# The integral of the absolute value as a norm on `C([0,1])`

Certificates for `ana.near.eg-missing-function` and `ana.near.false-one-nearness.witness`.
-/

namespace Arche.Lessons.First.W5Near.MissingFunction

open Filter Topology MeasureTheory Set intervalIntegral

/-- The interval `[0,1]`. -/
abbrev I : Type := Icc (0 : ℝ) 1

/-- The function `f` on the whole line, constant to the left of `0` and to the right of `1`. -/
noncomputable def ext (f : C(I, ℝ)) : ℝ → ℝ := IccExtend zero_le_one f

theorem ext_continuous (f : C(I, ℝ)) : Continuous (ext f) := f.continuous.Icc_extend'

theorem ext_of_mem (f : C(I, ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ext f x = f ⟨x, hx⟩ :=
  IccExtend_of_mem _ _ hx

theorem ext_sub (f g : C(I, ℝ)) (x : ℝ) : ext (f - g) x = ext f x - ext g x := rfl

/-- The number `∫₀¹ |f(x)| dx`. -/
noncomputable def intNorm (f : C(I, ℝ)) : ℝ := ∫ x in (0 : ℝ)..1, |ext f x|

theorem intble (f : C(I, ℝ)) (a b : ℝ) : IntervalIntegrable (fun x => |ext f x|) volume a b :=
  (ext_continuous f).abs.intervalIntegrable a b

/-- The conditions for a norm on a real vector space. -/
structure IsNorm {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ N v
  eq_zero : ∀ v, N v = 0 → v = 0
  smul : ∀ (t : ℝ) v, N (t • v) = |t| * N v
  add_le : ∀ v w, N (v + w) ≤ N v + N w

/-- Let `a < b`. A continuous function whose absolute value has the integral `0` over `[a,b]` is `0`
there. -/
theorem zero_of_integral {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b)
    (h : ∫ x in a..b, |g x| ≤ 0) : ∀ x ∈ Icc a b, g x = 0 := by
  intro x hx
  by_contra hne
  exact absurd h (not_le.2 (integral_pos hab hg.abs.continuousOn (fun _ _ => abs_nonneg _)
    ⟨x, hx, abs_pos.2 hne⟩))

/-- The integral of the absolute value is a norm. -/
theorem intNorm_isNorm : IsNorm intNorm where
  nonneg f := integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  eq_zero f h := by
    ext ⟨x, hx⟩
    have := zero_of_integral (ext_continuous f) one_pos (le_of_eq h) x hx
    rwa [ext_of_mem f hx] at this
  smul t f := by
    have : ∀ x, |ext (t • f) x| = |t| * |ext f x| := fun x => abs_mul t _
    simp only [intNorm, this, intervalIntegral.integral_const_mul]
  add_le f g := by
    rw [intNorm, intNorm, intNorm, ← integral_add (intble f 0 1) (intble g 0 1)]
    exact integral_mono_on zero_le_one (intble _ 0 1) ((intble f 0 1).add (intble g 0 1))
      fun x _ => abs_add_le (ext f x) (ext g x)

theorem intNorm_zero : intNorm 0 = 0 := by
  have h := intNorm_isNorm.smul 0 0
  rwa [zero_smul, abs_zero, zero_mul] at h

theorem intNorm_neg (f : C(I, ℝ)) : intNorm (-f) = intNorm f := by
  have h := intNorm_isNorm.smul (-1) f
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- The norm of Mathlib on `C([0,1])` is a norm in this sense. -/
theorem maxNorm_isNorm : IsNorm fun f : C(I, ℝ) => ‖f‖ where
  nonneg := norm_nonneg
  eq_zero _ := norm_eq_zero.1
  smul t f := by rw [norm_smul, Real.norm_eq_abs]
  add_le := norm_add_le

/-- The norm of Mathlib is the maximum of `|f|`. -/
theorem maxNorm_isGreatest (f : C(I, ℝ)) : IsGreatest (range fun x => |f x|) ‖f‖ := by
  have : Nonempty I := ⟨⟨0, by simp⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (f.continuous.abs.continuousOn (s := univ))
    refine ⟨x, le_antisymm (f.norm_coe_le_norm x) ?_⟩
    exact (ContinuousMap.norm_le _ (abs_nonneg _)).2 fun y => hx (mem_univ y)
  · rintro _ ⟨x, rfl⟩
    exact f.norm_coe_le_norm x

/-! ## `ana.near.eg-missing-function`: the ramps -/

/-- The ramp `f_n` on the line. -/
noncomputable def rampFun (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (n * (x - 1 / 2)))

/-- The ramp `f_n` as a member of `C([0,1])`. -/
noncomputable def ramp (n : ℕ) : C(I, ℝ) where
  toFun x := rampFun n x
  continuous_toFun := by unfold rampFun; fun_prop

theorem ramp_left (n : ℕ) {x : ℝ} (hx : x ≤ 1 / 2) : rampFun n x = 0 := by
  have : (n : ℝ) * (x - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

theorem ramp_middle {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 1 / 2 + 1 / n) :
    rampFun n x = n * (x - 1 / 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h0 : 0 ≤ (n : ℝ) * (x - 1 / 2) := mul_nonneg hn'.le (by linarith)
  have h1 : (n : ℝ) * (x - 1 / 2) ≤ 1 := by
    calc (n : ℝ) * (x - 1 / 2) ≤ n * (1 / n) := by gcongr; linarith
      _ = 1 := by field_simp
  rw [rampFun, min_eq_right h1, max_eq_right h0]

theorem ramp_right {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 1 / 2 + 1 / n ≤ x) : rampFun n x = 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : 1 ≤ (n : ℝ) * (x - 1 / 2) := by
    calc (1 : ℝ) = n * (1 / n) := by field_simp
      _ ≤ n * (x - 1 / 2) := by gcongr; linarith
  rw [rampFun, min_eq_left h1, max_eq_right zero_le_one]

theorem ramp_mem (n : ℕ) (x : ℝ) : rampFun n x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ext_ramp (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ext (ramp n) x = rampFun n x :=
  ext_of_mem _ hx

/-- Let `n ≥ 2`, and let `g` be integrable on every bounded interval. If on `[0,1]` it is `0` outside the
open interval from `1/2` to `1/2 + 1/n`, and `|g| ≤ 1` inside it, then its integral over `[0,1]` is at most
`1/n`. -/
theorem small {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b) {n : ℕ} (hn : 2 ≤ n)
    (hl : ∀ x ∈ Icc (0 : ℝ) (1 / 2), g x = 0) (hr : ∀ x ∈ Icc (1 / 2 + 1 / (n : ℝ)) 1, g x = 0)
    (hm : ∀ x ∈ Icc (1 / 2 : ℝ) (1 / 2 + 1 / n), |g x| ≤ 1) : ∫ x in (0 : ℝ)..1, g x ≤ 1 / n := by
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have hle : (1 : ℝ) / n ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le two_pos this
  rw [← integral_add_adjacent_intervals (hg 0 (1 / 2)) (hg (1 / 2) 1),
    ← integral_add_adjacent_intervals (hg (1 / 2) (1 / 2 + 1 / n)) (hg (1 / 2 + 1 / n) 1)]
  have h1 : ∫ x in (0 : ℝ)..(1 / 2), g x = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ)) (by
      rw [uIcc_of_le (by norm_num)]; exact hl), intervalIntegral.integral_zero]
  have h3 : ∫ x in (1 / 2 + 1 / (n : ℝ))..1, g x = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ)) (by
      rw [uIcc_of_le (by linarith)]; exact hr), intervalIntegral.integral_zero]
  have h2 : ‖∫ x in (1 / 2 : ℝ)..(1 / 2 + 1 / n), g x‖ ≤ 1 * |1 / 2 + 1 / (n : ℝ) - 1 / 2| := by
    refine norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    exact hm x (Ioc_subset_Icc_self hx)
  rw [add_sub_cancel_left, abs_of_pos hpos, one_mul] at h2
  rw [h1, h3, zero_add, add_zero]
  exact (Real.le_norm_self _).trans h2

/-- For `m ≥ n ≥ 2` the ramps `f_m` and `f_n` have a distance of at most `1/n`. -/
theorem ramp_dist {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) : intNorm (ramp m - ramp n) ≤ 1 / n := by
  have hn0 : 0 < n := by omega
  have hinv : (1 : ℝ) / m ≤ 1 / n :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 hn0) (Nat.cast_le.2 hm)
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have hle : (1 : ℝ) / n ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast hn)
  have hval : ∀ x ∈ Icc (0 : ℝ) 1,
      |ext (ramp m - ramp n) x| = |rampFun m x - rampFun n x| := fun x hx => by
    rw [ext_sub, ext_ramp m hx, ext_ramp n hx]
  refine small (intble _) hn (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · rw [hval x ⟨hx.1, by linarith [hx.2]⟩, ramp_left m hx.2, ramp_left n hx.2, sub_zero, abs_zero]
  · rw [hval x ⟨by linarith [hx.1], hx.2⟩, ramp_right hn0 hx.1,
      ramp_right (hn0.trans_le hm) (by linarith [hx.1]), sub_self, abs_zero]
  · rw [hval x ⟨by linarith [hx.1], by linarith [hx.2]⟩, abs_abs, abs_le]
    have h1 := ramp_mem m x
    have h2 := ramp_mem n x
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-! ### No limit -/

/-- The integral of `|f|` over a part of `[0,1]` is at most the integral of `|f|` over `[0,1]`. -/
theorem part_le (f : C(I, ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in a..b, |ext f x| ≤ intNorm f :=
  integral_mono_interval ha hab hb (Eventually.of_forall fun _ => abs_nonneg _) (intble f 0 1)

/-- Let `[a,b]` lie in `[0,1]`, with `a < b`. If the ramps `f_n` converge to the continuous `f` for the
integral and `f_n = c` on `[a,b]` for all large `n`, then `f = c` there. -/
theorem limit_const {f : C(I, ℝ)} (hf : Tendsto (fun n => intNorm (ramp n - f)) atTop (𝓝 0))
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : ∀ᶠ n in atTop, ∀ x ∈ Icc a b, rampFun n x = c) : ∀ x ∈ Icc a b, ext f x = c := by
  have hle : ∫ x in a..b, |c - ext f x| ≤ 0 := by
    refine ge_of_tendsto hf ?_
    filter_upwards [hc] with n hn
    refine le_trans (le_of_eq ?_) (part_le (ramp n - f) ha hab.le hb)
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le hab.le] at hx
    rw [ext_sub, ext_ramp n ⟨ha.trans hx.1, hx.2.trans hb⟩, hn x hx]
  intro x hx
  have h : c - ext f x = 0 :=
    zero_of_integral (g := fun x => c - ext f x) (continuous_const.sub (ext_continuous f))
      hab hle x hx
  linarith

/-- No continuous function is the limit of the ramps. -/
theorem no_limit (f : C(I, ℝ)) : ¬ Tendsto (fun n => intNorm (ramp n - f)) atTop (𝓝 0) := by
  intro hf
  -- `f` is `0` up to `1/2`
  have hleft : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ext f x = 0 :=
    limit_const hf le_rfl (by norm_num) (by norm_num)
      (Eventually.of_forall fun n x hx => ramp_left n hx.2)
  -- `f` is `1` on `[a,1]` for each `a > 1/2`
  have hright : ∀ a : ℝ, 1 / 2 < a → a < 1 → ∀ x ∈ Icc a 1, ext f x = 1 := by
    intro a ha ha1
    refine limit_const hf (by linarith) ha1 le_rfl ?_
    have hsmall : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < a - 1 / 2 :=
      tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (by linarith)
    filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0 x hx
    exact ramp_right hn0 (by linarith [hx.1])
  -- so `f` is not continuous at `1/2`
  have h0 : Tendsto (ext f) (𝓝[>] (1 / 2)) (𝓝 0) := by
    have := ((ext_continuous f).tendsto (1 / 2)).mono_left (nhdsWithin_le_nhds (s := Ioi (1 / 2)))
    rwa [hleft _ ⟨by norm_num, le_rfl⟩] at this
  have h1 : Tendsto (ext f) (𝓝[>] (1 / 2)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with x hx
    exact (hright x hx.1 hx.2 x ⟨le_rfl, hx.2.le⟩).symm
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-! ### What is missing -/

/-- The function with the jump: `0` up to `1/2` and `1` beyond it. -/
noncomputable def jump (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else 1

/-- The ramps approach the function with the jump. -/
theorem ramp_jump {n : ℕ} (hn : 2 ≤ n) :
    ∫ x in (0 : ℝ)..1, |rampFun n x - jump x| ≤ 1 / n := by
  have hn0 : 0 < n := by omega
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have hj : ∀ x, jump x ∈ Icc (0 : ℝ) 1 := fun x => by
    unfold jump; split_ifs <;> simp
  have hb : ∀ x, |rampFun n x - jump x| ≤ 1 := fun x => by
    have h1 := ramp_mem n x
    have h2 := hj x
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hmeas : Measurable fun x => |rampFun n x - jump x| := by
    have h1 : Measurable (rampFun n) := by
      have : Continuous (rampFun n) := by unfold rampFun; fun_prop
      exact this.measurable
    have h2 : Measurable jump := Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact continuous_abs.measurable.comp (h1.sub h2)
  have hint : ∀ a b, IntervalIntegrable (fun x => |rampFun n x - jump x|) volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by simpa using hb x
  refine small hint hn (fun x hx => ?_) (fun x hx => ?_) fun x _ => by rw [abs_abs]; exact hb x
  · rw [ramp_left n hx.2, jump, ite_eq_left hx.2, sub_zero, abs_zero]
  · rw [ramp_right hn0 hx.1, jump, ite_eq_right (by linarith [hx.1]), sub_self, abs_zero]

/-! ### The normed space -/

/-- The space `C([0,1])`, to be used with the integral as its norm. -/
def V : Type := C(I, ℝ)

instance : AddCommGroup V := inferInstanceAs (AddCommGroup C(I, ℝ))
instance : Module ℝ V := inferInstanceAs (Module ℝ C(I, ℝ))

noncomputable instance : NormedAddCommGroup V :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := intNorm
      map_zero' := intNorm_zero
      add_le' := intNorm_isNorm.add_le
      neg' := intNorm_neg
      eq_zero_of_map_eq_zero' := intNorm_isNorm.eq_zero }

noncomputable instance : NormedSpace ℝ V where
  norm_smul_le t f := (intNorm_isNorm.smul t f).le

theorem norm_eq (f : V) : ‖f‖ = intNorm f := rfl

/-- The ramps in the normed space `V`. -/
noncomputable def rampV (n : ℕ) : V := ramp n

theorem ramp_cauchy : CauchySeq rampV := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN, hN2⟩ := ((tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hε).and
    (eventually_ge_atTop 2)).exists
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact (ramp_dist hN2 hm).trans_lt hN

/-- `ana.near.eg-missing-function`. In the space of the continuous functions on `[0,1]` with the norm
`∫₀¹ |f(x)| dx` the ramps form a Cauchy sequence without a limit, so the space is not complete. The
ramps approach a function with a jump. -/
theorem missing_function :
    (∀ f : V, ‖f‖ = ∫ x in (0 : ℝ)..1, |ext f x|) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, (x ≤ 1 / 2 → rampFun n x = 0) ∧
      (1 / 2 ≤ x → x ≤ 1 / 2 + 1 / n → rampFun n x = n * (x - 1 / 2)) ∧
      (1 / 2 + 1 / n ≤ x → rampFun n x = 1)) ∧
    (∀ n m, 2 ≤ n → n ≤ m → ‖rampV m - rampV n‖ ≤ 1 / n) ∧
    CauchySeq rampV ∧ (∀ f, ¬ Tendsto rampV atTop (𝓝 f)) ∧ ¬ CompleteSpace V ∧
    ∀ n : ℕ, 2 ≤ n → ∫ x in (0 : ℝ)..1, |rampFun n x - jump x| ≤ 1 / n := by
  have hno : ∀ f, ¬ Tendsto rampV atTop (𝓝 f) := fun f hf =>
    no_limit f (tendsto_iff_norm_sub_tendsto_zero.1 hf)
  refine ⟨fun _ => rfl, fun n hn x => ⟨ramp_left n, ramp_middle (by omega), ramp_right (by omega)⟩,
    fun n m hn hm => ramp_dist hn hm, ramp_cauchy, hno, fun _ => ?_, fun n hn => ramp_jump hn⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete ramp_cauchy
  exact hno f hf

/-! ## `ana.near.false-one-nearness.witness`: the powers -/

/-- The function `xⁿ`. -/
def power (n : ℕ) : C(I, ℝ) where
  toFun x := (x : ℝ) ^ n
  continuous_toFun := by fun_prop

/-- The maximum of `xⁿ` is `1`. -/
theorem power_max (n : ℕ) : ‖power n‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_) ?_
  · change |(x : ℝ) ^ n| ≤ 1
    rw [abs_of_nonneg (pow_nonneg x.2.1 n)]
    exact pow_le_one₀ x.2.1 x.2.2
  · have := (power n).norm_coe_le_norm ⟨1, by simp⟩
    simpa [power] using this

/-- The integral of `xⁿ` is `1/(n+1)`. -/
theorem power_int (n : ℕ) : intNorm (power n) = 1 / (n + 1) := by
  have : intNorm (power n) = ∫ x in (0 : ℝ)..1, x ^ n := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [ext_of_mem _ hx]
    exact abs_of_nonneg (pow_nonneg hx.1 n)
  rw [this, integral_pow]
  simp

/-- No number `C` works. -/
theorem no_constant : ¬ ∃ C : ℝ, ∀ f : C(I, ℝ), ‖f‖ ≤ C * intNorm f := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := hC (power n)
  rw [power_max, power_int, mul_one_div, le_div_iff₀ (by positivity)] at h
  linarith

/-- The limit of `xⁿ` at each point. -/
theorem power_pointwise (x : I) :
    Tendsto (fun n => power n x) atTop (𝓝 (if (x : ℝ) = 1 then 1 else 0)) := by
  change Tendsto (fun n => (x : ℝ) ^ n) atTop _
  split_ifs with h
  · simp [h]
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 (lt_of_le_of_ne x.2.2 h)

/-- The limit at each point is not a continuous function. -/
theorem limit_not_continuous : ¬ Continuous fun x : I => if (x : ℝ) = 1 then (1 : ℝ) else 0 := by
  intro hc
  have hE : Continuous (IccExtend zero_le_one fun x : I => if (x : ℝ) = 1 then (1 : ℝ) else 0) :=
    hc.Icc_extend'
  have h1 : Tendsto (IccExtend zero_le_one fun x : I => if (x : ℝ) = 1 then (1 : ℝ) else 0)
      (𝓝[<] 1) (𝓝 1) := by
    have := (hE.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [IccExtend_of_mem _ _ (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), ite_eq_left rfl] at this
  have h0 : Tendsto (IccExtend zero_le_one fun x : I => if (x : ℝ) = 1 then (1 : ℝ) else 0)
      (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [IccExtend_of_mem _ _ ⟨hx.1.le, hx.2.le⟩, ite_eq_right hx.2.ne]
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- Where the argument breaks: no subsequence of the powers converges for the maximum norm. -/
theorem no_subsequence {φ : ℕ → ℕ} (hφ : StrictMono φ) (g : C(I, ℝ)) :
    ¬ Tendsto (fun k => power (φ k)) atTop (𝓝 g) := by
  intro h
  have hg : ∀ x : I, g x = if (x : ℝ) = 1 then 1 else 0 := fun x =>
    tendsto_nhds_unique (((continuous_eval_const x).tendsto g).comp h)
      ((power_pointwise x).comp hφ.tendsto_atTop)
  exact limit_not_continuous (g.continuous.congr hg)

/-- What is true: the integral is at most the maximum. -/
theorem int_le_max (f : C(I, ℝ)) : intNorm f ≤ ‖f‖ := by
  have h : intNorm f ≤ ∫ _ in (0 : ℝ)..1, ‖f‖ :=
    integral_mono_on zero_le_one (intble f 0 1) intervalIntegrable_const fun x hx => by
      rw [ext_of_mem f hx]
      exact f.norm_coe_le_norm _
  simpa using h

/-- Convergence for the maximum norm implies convergence for the integral. -/
theorem converges_of_max {f : ℕ → C(I, ℝ)} {g : C(I, ℝ)}
    (h : Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0)) :
    Tendsto (fun n => intNorm (f n - g)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => intNorm_isNorm.nonneg _) (fun _ => int_le_max _) h

/-- The converse is false: the powers converge to `0` for the integral only. -/
theorem not_conversely : Tendsto (fun n => intNorm (power n - 0)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n => ‖power n - 0‖) atTop (𝓝 0) := by
  simp only [sub_zero, power_int, power_max]
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)⟩

/-- `ana.near.false-one-nearness.witness`. A norm on a real vector space need not be bounded by a
multiple of another one: the maximum on `C([0,1])` is not bounded by a multiple of the integral. No subsequence of the powers
converges for the maximum norm. The integral is at most the maximum, so convergence for the maximum
implies convergence for the integral, and not conversely. -/
theorem false_one_nearness :
    (¬ ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (N N' : W → ℝ), IsNorm N → IsNorm N' →
      ∃ C : ℝ, ∀ v, N v ≤ C * N' v) ∧
    (∀ n, ‖power n‖ = 1 ∧ intNorm (power n) = 1 / (n + 1)) ∧
    (∀ (φ : ℕ → ℕ) (g : C(I, ℝ)), StrictMono φ → ¬ Tendsto (fun k => power (φ k)) atTop (𝓝 g)) ∧
    (∀ f : C(I, ℝ), intNorm f ≤ ‖f‖) ∧
    (∀ (f : ℕ → C(I, ℝ)) (g : C(I, ℝ)), Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) →
      Tendsto (fun n => intNorm (f n - g)) atTop (𝓝 0)) ∧
    ¬ ∀ (f : ℕ → C(I, ℝ)) (g : C(I, ℝ)), Tendsto (fun n => intNorm (f n - g)) atTop (𝓝 0) →
      Tendsto (fun n => ‖f n - g‖) atTop (𝓝 0) :=
  ⟨fun h => no_constant (h C(I, ℝ) _ _ maxNorm_isNorm intNorm_isNorm),
    fun n => ⟨power_max n, power_int n⟩, fun _ g hφ => no_subsequence hφ g, int_le_max,
    fun _ _ h => converges_of_max h,
    fun h => not_conversely.2 (h _ _ not_conversely.1)⟩

end Arche.Lessons.First.W5Near.MissingFunction
