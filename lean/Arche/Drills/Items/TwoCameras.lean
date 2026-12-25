import Arche.Lessons.Derivatives.Rules
import Arche.Lessons.Derivatives.MeanValue
import Arche.Lessons.Derivatives.Sign
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.ana.deriv.mean-value.two-cameras`. That a function `f`
has the slope `c` at `x` is `HasDerivAt f c x`, and `HasDerivWithinAt f c I x` if only the points of
a set `I` count, as at the end of an interval. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TwoCameras

open Filter Topology Set

/-- The error `r(h)` is small compared with `h`: `r(h)/h → 0` if `h → 0`, `h ≠ 0`. -/
def Small (r : ℝ → ℝ) : Prop := Tendsto (fun h => r h / h) (𝓝[≠] 0) (𝓝 0)

theorem to_zero : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

theorem abs_to_zero : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by simpa using to_zero.abs

/-- `small-with-the-step`: the first, the third and the fourth error are small compared with `h`,
the second is not. The sizes of the quotients given in the explanation follow. -/
theorem small_with_the_step :
    Small (fun h => h ^ 2) ∧
    ¬ Small (fun h => h / 1000) ∧
    Small (fun h => h * √|h|) ∧
    Small (fun h => h ^ 2 * Real.sin (1 / h ^ 2)) ∧
    ∀ h : ℝ, h ≠ 0 →
      h ^ 2 / h = h ∧ h / 1000 / h = 1 / 1000 ∧ |h * √|h| / h| = √|h| ∧
        |h ^ 2 * Real.sin (1 / h ^ 2) / h| ≤ |h| := by
  have key : ∀ h : ℝ, h ≠ 0 →
      h ^ 2 / h = h ∧ h / 1000 / h = 1 / 1000 ∧ |h * √|h| / h| = √|h| ∧
        |h ^ 2 * Real.sin (1 / h ^ 2) / h| ≤ |h| := by
    intro h hh
    refine ⟨by field_simp, by field_simp, ?_, ?_⟩
    · rw [mul_div_cancel_left₀ _ hh, abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [show h ^ 2 * Real.sin (1 / h ^ 2) / h = h * Real.sin (1 / h ^ 2) by field_simp, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  refine ⟨?_, ?_, ?_, ?_, key⟩
  · exact to_zero.congr' (eventually_mem_nhdsWithin.mono fun h hh => (key h hh).1.symm)
  · intro H
    have := H.congr' (eventually_mem_nhdsWithin.mono fun h hh => (key h hh).2.1)
    have := tendsto_nhds_unique this tendsto_const_nhds
    norm_num at this
  · have lim : Tendsto (fun h : ℝ => √|h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp abs_to_zero
    exact squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun h hh => (key h hh).2.2.1.le) lim
  · exact squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun h hh => (key h hh).2.2.2)
      abs_to_zero

/-- A function that has slopes everywhere, takes no value twice and has `f 1 < f 2` rises. -/
theorem rises {f : ℝ → ℝ} (hf : Differentiable ℝ f) (inj : Function.Injective f)
    (h : f 1 < f 2) : StrictMono f := by
  rcases hf.continuous.strictMono_of_inj inj with m | m
  · exact m
  · exact absurd (m (by norm_num : (1 : ℝ) < 2)) h.not_gt

/-- The slope of an inverse, for a function that rises: `j` leads each value of `f` back. -/
theorem inverse_slope {f j : ℝ → ℝ} {x u : ℝ} (hf : Differentiable ℝ f) (m : StrictMono f)
    (hj : ∀ t, j (f t) = t) (hd : HasDerivAt f u x) (hu : u ≠ 0) :
    HasDerivAt j (1 / u) (f x) := by
  have H := Arche.Lessons.Derivatives.Rules.inverse (a := x - 1) (b := x + 1) (f := f)
    ⟨by linarith, by linarith⟩ hf.continuous.continuousOn m.injective.injOn hd hu
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (m (by linarith : x - 1 < x)) (m (by linarith : x < x + 1))]
    with y hy
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by linarith) hf.continuous.continuousOn
    (Ioo_subset_Icc_self hy)
  rw [hj, m.injective.injOn.leftInvOn_invFunOn hz]

/-- `which-slopes`, for the values `f(1) = -1` and `f'(1) = 2`; the other values are those of the
drill. The slopes are 1, 12 and 1/4, for all functions with these values, and `j` is any function
that leads each value of `f` back. In the last part such functions are given. -/
theorem which_slopes :
    (∀ f g j : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ g → Function.Injective f →
      (∀ t, j (f t) = t) →
      f 1 = -1 → deriv f 1 = 2 → f 2 = 5 → deriv f 2 = 4 → g 1 = 2 → deriv g 1 = 3 →
      HasDerivAt (fun x => f x * g x) 1 1 ∧
      HasDerivAt (fun x => f (g x)) 12 1 ∧
      HasDerivAt j (1 / 4) 5) ∧
    ∃ f g j : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧ Function.Injective f ∧
      (∀ t, j (f t) = t) ∧
      f 1 = -1 ∧ deriv f 1 = 2 ∧ f 2 = 5 ∧ deriv f 2 = 4 ∧ g 1 = 2 ∧ deriv g 1 = 3 := by
  constructor
  · intro f g j hf hg inj hj f1 d1 f2 d2 g1 e1
    have F1 : HasDerivAt f 2 1 := d1 ▸ (hf 1).hasDerivAt
    have F2 : HasDerivAt f 4 2 := d2 ▸ (hf 2).hasDerivAt
    have G1 : HasDerivAt g 3 1 := e1 ▸ (hg 1).hasDerivAt
    refine ⟨?_, ?_, ?_⟩
    · have := F1.mul G1
      rw [f1, g1] at this
      convert this using 1
      norm_num
    · have := HasDerivAt.comp (1 : ℝ) (g1.symm ▸ F2 : HasDerivAt f 4 (g 1)) G1
      rwa [show (4 : ℝ) * 3 = 12 by norm_num] at this
    · have := inverse_slope hf (rises hf inj (by rw [f1, f2]; norm_num)) hj F2 (by norm_num)
      rwa [f2] at this
  · let f : ℝ → ℝ := fun x => -1 + 2 * (x - 1) + 2 / 3 * (x - 1) ^ 3 +
      100 * ((x - 1) ^ 3 / 3 - (x - 1) ^ 4 / 2 + (x - 1) ^ 5 / 5)
    have df : ∀ x, HasDerivAt f (2 + 2 * (x - 1) ^ 2 + 100 * ((x - 1) * (2 - x)) ^ 2) x := by
      intro x
      have p := (hasDerivAt_id' x).sub_const 1
      convert (((p.const_mul 2).const_add (-1)).add ((p.pow 3).const_mul (2 / 3))).add
        ((((p.pow 3).div_const 3).sub ((p.pow 4).div_const 2)).add
          ((p.pow 5).div_const 5) |>.const_mul 100) using 1
      norm_num
      ring
    have dg : ∀ x, HasDerivAt (fun x : ℝ => 3 * x - 1) 3 x := by
      intro x
      simpa using ((hasDerivAt_id' x).const_mul 3).sub_const 1
    have inj : Function.Injective f := (strictMono_of_deriv_pos fun x => by
      rw [(df x).deriv]; positivity).injective
    refine ⟨f, fun x => 3 * x - 1, Function.invFun f, fun x => (df x).differentiableAt,
      fun x => (dg x).differentiableAt, inj, Function.leftInverse_invFun inj, ?_, ?_, ?_, ?_, ?_,
      (dg 1).deriv⟩
    · norm_num [f]
    · rw [(df 1).deriv]; norm_num
    · norm_num [f]
    · rw [(df 2).deriv]; norm_num
    · norm_num

/-- No function has all the values `f(1) = 1`, `f'(1) = -1`, `f(2) = 5` if it has slopes everywhere
and takes no value twice: from `f(1) < f(2)` it follows that `f` rises, so no slope is negative. -/
theorem which_slopes_no_falling (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (inj : Function.Injective f) (h : f 1 < f 2) (x : ℝ) : 0 ≤ deriv f x :=
  (rises hf inj h).monotone.deriv_nonneg

open Classical in
/-- `x²` if `x` is a fraction of whole numbers, and `0` if not. -/
noncomputable def onFractions (x : ℝ) : ℝ := if ∃ q : ℚ, (q : ℝ) = x then x ^ 2 else 0

theorem onFractions_abs (h : ℝ) (hh : h ≠ 0) : |onFractions h / h| ≤ |h| := by
  unfold onFractions
  split_ifs
  · rw [show h ^ 2 / h = h by field_simp]
  · simp

/-- `slope-at-zero`: the first and the last function have the slope 0 at 0, the second and the third
have none. The third is any function `c` with `c(x)³ = x` for all `x`, and there is one. The
quotients of the explanation follow, and that the last function is continuous only at 0. -/
theorem slope_at_zero :
    HasDerivAt (fun x : ℝ => x * |x|) 0 0 ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 ∧
    ((∃ c : ℝ → ℝ, ∀ x, c x ^ 3 = x) ∧
      ∀ c : ℝ → ℝ, (∀ x, c x ^ 3 = x) →
        ¬ DifferentiableAt ℝ c 0 ∧ Tendsto (fun h => (c h - c 0) / h) (𝓝[≠] 0) atTop ∧
          Tendsto (fun h => c h / h) (𝓝[≠] 0) atTop) ∧
    HasDerivAt onFractions 0 0 ∧
    (∀ h : ℝ, h ≠ 0 → h * |h| / h = |h|) ∧
    (∀ h : ℝ, (0 < h → |h| / h = 1) ∧ (h < 0 → |h| / h = -1)) ∧
    (∀ h : ℝ, h ≠ 0 → onFractions h / h = h ∨ onFractions h / h = 0) ∧
    ContinuousAt onFractions 0 ∧ ∀ x : ℝ, x ≠ 0 → ¬ ContinuousAt onFractions x := by
  have q0 : onFractions 0 = 0 := by simp [onFractions]
  have last : HasDerivAt onFractions 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun h hh => ?_) abs_to_zero
    rw [slope_def_field, q0, sub_zero, sub_zero]
    exact onFractions_abs h hh
  refine ⟨?_, not_differentiableAt_abs_zero, ⟨?_, ?_⟩, last, ?_, ?_, ?_, last.continuousAt, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope]
    refine abs_to_zero.congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
    have hh : h ≠ 0 := hh
    rw [slope_def_field]
    field_simp
    simp
  · have pos : ∀ x : ℝ, 0 ≤ x → ∃ y : ℝ, y ^ 3 = x := fun x hx =>
      ⟨x ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow hx (by norm_num)⟩
    have all : ∀ x : ℝ, ∃ y : ℝ, y ^ 3 = x := by
      intro x
      rcases le_total 0 x with h | h
      · exact pos x h
      · obtain ⟨y, hy⟩ := pos (-x) (neg_nonneg.2 h)
        exact ⟨-y, by linear_combination -hy⟩
    exact Classical.axiomOfChoice all
  · intro c hc
    have c0 : c 0 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.1 (hc 0)
    have big : Tendsto (fun h => c h / h) (𝓝[≠] 0) atTop := by
      refine tendsto_atTop.2 fun b => ?_
      let M := max b 1
      have pM : 0 < M := lt_max_of_lt_right one_pos
      have sq : Tendsto (fun h : ℝ => h ^ 2) (𝓝[≠] 0) (𝓝 0) := by simpa using to_zero.pow 2
      filter_upwards [sq.eventually (gt_mem_nhds (show 0 < (1 / M) ^ 3 by positivity)),
        self_mem_nhdsWithin] with h small hh
      have hh : h ≠ 0 := hh
      have cn : c h ≠ 0 := fun e => hh (by rw [← hc h, e]; norm_num)
      have lt : c h ^ 2 < 1 / M := by
        refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
        rwa [← pow_mul, mul_comm 2 3, pow_mul, hc]
      have e : c h / h = 1 / c h ^ 2 := by
        nth_rewrite 2 [← hc h]
        field_simp
      rw [e]
      exact (le_max_left b 1).trans ((lt_one_div (by positivity) pM).1 lt).le
    have big' : Tendsto (fun h => (c h - c 0) / h) (𝓝[≠] 0) atTop := by simpa [c0] using big
    refine ⟨fun d => ?_, big', big⟩
    have := hasDerivAt_iff_tendsto_slope.1 d.hasDerivAt
    refine not_tendsto_nhds_of_tendsto_atTop big' _ (this.congr fun h => ?_)
    rw [slope_def_field, sub_zero]
  · intro h hh
    field_simp
  · intro h
    refine ⟨fun p => ?_, fun n => ?_⟩
    · rw [abs_of_pos p, div_self p.ne']
    · rw [abs_of_neg n, neg_div, div_self n.ne]
  · intro h hh
    unfold onFractions
    split_ifs
    · left; field_simp
    · right; simp
  · intro x hx hc
    have A : (𝓝[range ((↑) : ℚ → ℝ)] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (Rat.isDenseEmbedding_coe_real.dense x)
    have B : (𝓝[{y | Irrational y}] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (dense_irrational x)
    have a : onFractions x = x ^ 2 := by
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds
        (s := range ((↑) : ℚ → ℝ)))) ?_
      refine ((continuous_pow 2).tendsto x |>.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun y hy => ?_)
      exact (ite_eq_left hy).symm
    have b : onFractions x = 0 := by
      refine tendsto_nhds_unique (hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {y | Irrational y}))) ?_
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy => ?_)
      exact (ite_eq_right hy).symm
    exact hx (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.1 (a.symm.trans b))

/-- `comes-back`: yes. The function may be defined on any set `I`, for example an interval that
begins at 0. If it comes back to its value at 0 as close to 0 as one likes, a slope there is 0. -/
theorem comes_back (I : Set ℝ) (g : ℝ → ℝ) (c : ℝ) (hg : HasDerivWithinAt g c I 0) :
    (c ≠ 0 →
      (∃ δ > 0, ∀ h ∈ I, h ≠ 0 → |h| < δ → g h ≠ g 0) ∧
      ∃ δ > 0, ∀ h ∈ I, h ≠ 0 → |h| < δ →
        |(g h - g 0) / h - c| < |0 - c| ∧ (g h - g 0) / h ≠ 0) ∧
    ((∀ δ > 0, ∃ h ∈ I, h ≠ 0 ∧ |h| < δ ∧ g h = g 0) → c = 0) := by
  have key : c ≠ 0 → ∃ δ > 0, ∀ h ∈ I, h ≠ 0 → |h| < δ →
      |(g h - g 0) / h - c| < |0 - c| ∧ (g h - g 0) / h ≠ 0 := by
    intro hc
    obtain ⟨δ, pos, H⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hasDerivWithinAt_iff_tendsto_slope.1 hg)
      |0 - c| (by simpa using hc)
    refine ⟨δ, pos, fun h hI hh hδ => ?_⟩
    have := H ⟨hI, hh⟩ (by simpa using hδ)
    rw [slope_def_field, sub_zero, Real.dist_eq] at this
    exact ⟨this, fun e => by rw [e] at this; exact lt_irrefl _ this⟩
  have first : c ≠ 0 → ∃ δ > 0, ∀ h ∈ I, h ≠ 0 → |h| < δ → g h ≠ g 0 := by
    intro hc
    obtain ⟨δ, pos, H⟩ := key hc
    exact ⟨δ, pos, fun h hI hh hδ e => (H h hI hh hδ).2 (by rw [e]; simp)⟩
  refine ⟨fun hc => ⟨first hc, key hc⟩, fun back => ?_⟩
  by_contra hc
  obtain ⟨δ, pos, H⟩ := first hc
  obtain ⟨h, hI, hh, hδ, e⟩ := back δ pos
  exact H h hI hh hδ e

/-- A function with a slope everywhere has at most one zero more than its slope. -/
theorem zeros_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    {x | f x = 0}.encard ≤ {x | deriv f x = 0}.encard + 1 := by
  by_cases fin : {x | deriv f x = 0}.Finite
  · by_contra! H
    obtain ⟨t, ht, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt H)
    have tf : t.Finite := finite_of_encard_eq_coe (k := fin.toFinset.card + 1 + 1) (by
      rw [e, fin.encard_eq_coe_toFinset_card]; push_cast; rfl)
    have := Finset.card_le_of_interleaved (s := tf.toFinset) (t := fin.toFinset)
      fun x hx y hy xy _ => by
        obtain ⟨z, hz, dz⟩ := Arche.Lessons.Derivatives.MeanValue.rolle xy
          hf.continuous.continuousOn (fun s _ => hf s)
          ((ht (tf.mem_toFinset.1 hx)).trans (ht (tf.mem_toFinset.1 hy)).symm)
        exact ⟨z, fin.mem_toFinset.2 dz, hz.1, hz.2⟩
    rw [fin.encard_eq_coe_toFinset_card, tf.encard_eq_coe_toFinset_card] at e
    have : tf.toFinset.card = fin.toFinset.card + 1 + 1 := by exact_mod_cast e
    omega
  · rw [Set.Infinite.encard_eq fin]
    simp

theorem cubic_slope (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3 - 3 * x) (3 * x ^ 2 - 3) x := by
  simpa using! (hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul 3)

theorem square_slope (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).sub_const 1

/-- `how-many-zeros`: the largest numbers of zeros are 3 and 2. The number of zeros is counted in
`ℕ∞`, so it is proved too that there cannot be infinitely many. Then the rule of the explanation,
and its two examples. -/
theorem how_many_zeros :
    IsGreatest {n : ℕ∞ | ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      {x | deriv f x = 0}.encard = 2 ∧ {x | f x = 0}.encard = n} 3 ∧
    IsGreatest {n : ℕ∞ | ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      (∀ x, deriv (deriv f) x ≠ 0) ∧ {x | f x = 0}.encard = n} 2 ∧
    (∀ f : ℝ → ℝ, Differentiable ℝ f →
      (∀ x y, x < y → f x = 0 → f y = 0 → ∃ z ∈ Ioo x y, deriv f z = 0) ∧
      {x | f x = 0}.encard ≤ {x | deriv f x = 0}.encard + 1) ∧
    (∀ f : ℝ → ℝ, Differentiable ℝ (deriv f) → (∀ x, deriv (deriv f) x ≠ 0) →
      {x | deriv f x = 0}.encard ≤ 1) ∧
    ({x : ℝ | x ^ 3 - 3 * x = 0} = {0, √3, -√3} ∧ {x : ℝ | x ^ 3 - 3 * x = 0}.encard = 3) ∧
    ({x : ℝ | x ^ 2 - 1 = 0} = {1, -1} ∧ {x : ℝ | x ^ 2 - 1 = 0}.encard = 2) := by
  have one : ∀ f : ℝ → ℝ, Differentiable ℝ (deriv f) → (∀ x, deriv (deriv f) x ≠ 0) →
      {x | deriv f x = 0}.encard ≤ 1 := by
    intro f hf h
    have := zeros_le hf
    rwa [show {x | deriv (deriv f) x = 0} = ∅ from eq_empty_of_forall_notMem h, encard_empty,
      zero_add] at this
  have pm : ({1, -1} : Set ℝ).encard = 2 := encard_pair (by norm_num)
  have r : 0 < √3 := by positivity
  have r2 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have cubic : {x : ℝ | x ^ 3 - 3 * x = 0} = {0, √3, -√3} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    rw [show x ^ 3 - 3 * x = x * ((x - √3) * (x + √3)) by linear_combination x * r2,
      mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  have three : {x : ℝ | x ^ 3 - 3 * x = 0}.encard = 3 := by
    rw [cubic, encard_insert_of_notMem, encard_pair]
    · norm_num
    · intro h; linarith
    · rintro (h | h)
      · exact r.ne h
      · exact r.ne (neg_eq_zero.1 (show -√3 = 0 from h.symm)).symm
  have squares : {x : ℝ | x ^ 2 - 1 = 0} = {1, -1} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    rw [sub_eq_zero, sq_eq_one_iff]
  have dc : deriv (fun x : ℝ => x ^ 3 - 3 * x) = fun x => 3 * x ^ 2 - 3 :=
    funext fun x => (cubic_slope x).deriv
  have ds : deriv (fun x : ℝ => x ^ 2 - 1) = fun x => 2 * x :=
    funext fun x => (square_slope x).deriv
  refine ⟨⟨⟨fun x => x ^ 3 - 3 * x, fun x => (cubic_slope x).differentiableAt, ?_, ?_, three⟩, ?_⟩,
    ⟨⟨fun x => x ^ 2 - 1, fun x => (square_slope x).differentiableAt, ?_, ?_, squares ▸ pm⟩, ?_⟩,
    fun f hf => ⟨fun x y xy hx hy => ?_, zeros_le hf⟩, one, ⟨cubic, three⟩,
    ⟨squares, squares ▸ pm⟩⟩
  · rw [dc]; fun_prop
  · rw [dc, ← pm, ← squares]
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · rintro n ⟨f, hf, -, two, rfl⟩
    have := zeros_le hf
    rw [two] at this
    exact this.trans (by norm_num)
  · rw [ds]; fun_prop
  · intro x
    rw [ds, ((hasDerivAt_id' x).const_mul 2).deriv]
    norm_num
  · rintro n ⟨f, hf, df, h, rfl⟩
    exact (zeros_le hf).trans ((add_le_add_left (one f df h) 1).trans (by norm_num))
  · exact Arche.Lessons.Derivatives.MeanValue.rolle xy hf.continuous.continuousOn
      (fun s _ => hf s) (hx.trans hy.symm)

/-- `two-runners`: yes. `p t` and `q t` are the places of the runners at the time `t`, from the start
at `a` to the finish at `b`, and `v t`, `w t` are their speeds. The lead `p - q` is 0 at both ends
and has the slope `v - w`. -/
theorem two_runners (a b : ℝ) (ab : a < b) (p q v w : ℝ → ℝ)
    (cp : ContinuousOn p (Icc a b)) (cq : ContinuousOn q (Icc a b))
    (hp : ∀ t ∈ Ioo a b, HasDerivAt p (v t) t) (hq : ∀ t ∈ Ioo a b, HasDerivAt q (w t) t)
    (start : p a = q a) (finish : p b = q b) :
    (∃ t ∈ Ioo a b, v t = w t) ∧
    p a - q a = 0 ∧ p b - q b = 0 ∧
    (∀ t ∈ Ioo a b, HasDerivAt (fun t => p t - q t) (v t - w t) t) ∧
    ∃ t ∈ Ioo a b, HasDerivAt (fun t => p t - q t) 0 t := by
  have d : ∀ t ∈ Ioo a b, HasDerivAt (fun t => p t - q t) (v t - w t) t :=
    fun t ht => (hp t ht).sub (hq t ht)
  obtain ⟨t, ht, e⟩ := Arche.Lessons.Derivatives.MeanValue.rolle ab (cp.sub cq)
    (fun t ht => (d t ht).differentiableAt) (by simp [start, finish])
  have e' : v t - w t = 0 := (d t ht).deriv.symm.trans e
  exact ⟨⟨t, ht, sub_eq_zero.1 e'⟩, sub_eq_zero.2 start, sub_eq_zero.2 finish, d, t, ht,
    e' ▸ d t ht⟩

/-- There is a point between `-1` and `1` at which `f` has the slope 0. -/
def Level (f : ℝ → ℝ) : Prop := ∃ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 t

/-- `f` has a slope at every point between `-1` and `1`. -/
def Inside (f : ℝ → ℝ) : Prop := ∀ t ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ f t

/-- `what-can-be-spared`: a point with the slope 0 is certain in the second and the fourth case, and
not in the first and the third. The counterexamples are those of the explanation. -/
theorem what_can_be_spared :
    (¬ ∀ f : ℝ → ℝ, f (-1) = f 1 → ContinuousOn f (Icc (-1) 1) →
      (∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → DifferentiableAt ℝ f t) → ¬ DifferentiableAt ℝ f 0 →
      Level f) ∧
    (∀ f : ℝ → ℝ, f (-1) = f 1 → ContinuousOn f (Icc (-1) 1) → Inside f →
      ¬ DifferentiableWithinAt ℝ f (Icc (-1) 1) (-1) →
      ¬ DifferentiableWithinAt ℝ f (Icc (-1) 1) 1 → Level f) ∧
    (¬ ∀ f : ℝ → ℝ, f (-1) = f 1 → Inside f → ¬ ContinuousWithinAt f (Icc (-1) 1) (-1) →
      ¬ ContinuousWithinAt f (Icc (-1) 1) 1 → Level f) ∧
    (∀ f : ℝ → ℝ, f (-1) = f 1 → (∀ t ∈ Icc (-1 : ℝ) 1, DifferentiableWithinAt ℝ f (Icc (-1) 1) t) →
      Level f) ∧
    -- continuous on the whole interval and a slope at every point inside are enough
    (∀ f : ℝ → ℝ, f (-1) = f 1 → ContinuousOn f (Icc (-1) 1) → Inside f → Level f) ∧
    -- the second case occurs: `√(1 - x²)` has no slope at the ends
    (∃ f : ℝ → ℝ, f (-1) = f 1 ∧ ContinuousOn f (Icc (-1) 1) ∧ Inside f ∧
      ¬ DifferentiableWithinAt ℝ f (Icc (-1) 1) (-1) ∧
      ¬ DifferentiableWithinAt ℝ f (Icc (-1) 1) 1) ∧
    -- in the fourth case the slope need not change continuously
    ∃ f : ℝ → ℝ, f (-1) = f 1 ∧ Differentiable ℝ f ∧ ¬ ContinuousAt (deriv f) 0 := by
  have rolle : ∀ f : ℝ → ℝ, f (-1) = f 1 → ContinuousOn f (Icc (-1) 1) → Inside f → Level f := by
    intro f e hc hd
    obtain ⟨t, ht, h⟩ := Arche.Lessons.Derivatives.MeanValue.rolle (by norm_num) hc hd e
    exact ⟨t, ht, h ▸ (hd t ht).hasDerivAt⟩
  refine ⟨?_, fun f e hc hd _ _ => rolle f e hc hd, ?_, fun f e hd => rolle f e
    (fun t ht => (hd t ht).continuousWithinAt) fun t ht =>
      (hd t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2), rolle, ?_, ?_⟩
  · intro H
    obtain ⟨t, -, ht⟩ := H (fun x => |x|) (by norm_num) continuous_abs.continuousOn
      (fun t _ h => differentiableAt_abs h) not_differentiableAt_abs_zero
    have h0 : t ≠ 0 := by
      rintro rfl
      exact not_differentiableAt_abs_zero ht.differentiableAt
    rcases h0.lt_or_gt with h | h
    · exact absurd (ht.unique (hasDerivAt_abs_neg h)) (by norm_num)
    · exact absurd (ht.unique (hasDerivAt_abs_pos h)) (by norm_num)
  · intro H
    let f : ℝ → ℝ := fun x => if x ∈ Ioo (-1 : ℝ) 1 then x else 0
    have d : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 1 t := fun t ht =>
      (hasDerivAt_id' t).congr_of_eventuallyEq
        ((isOpen_Ioo.mem_nhds ht |> eventually_mem_set.2).mono fun y hy => ite_eq_left hy)
    have jump : ∀ e : ℝ, e ≠ 0 → f e = 0 → e ∈ closure (Ioo (-1 : ℝ) 1) →
        ¬ ContinuousWithinAt f (Icc (-1) 1) e := by
      intro e h0 fe he hc
      have nb : (𝓝[Ioo (-1 : ℝ) 1] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1 he
      have a := hc.tendsto.mono_left (nhdsWithin_mono e Ioo_subset_Icc_self)
      have b : Tendsto f (𝓝[Ioo (-1 : ℝ) 1] e) (𝓝 e) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (eventually_mem_nhdsWithin.mono fun y hy => (ite_eq_left hy).symm)
      exact h0 ((tendsto_nhds_unique b a).trans fe)
    have cl : closure (Ioo (-1 : ℝ) 1) = Icc (-1) 1 := closure_Ioo (by norm_num)
    obtain ⟨t, ht, h⟩ := H f (by norm_num [f]) (fun t ht => (d t ht).differentiableAt)
      (jump _ (by norm_num) (by norm_num [f]) (by rw [cl]; norm_num))
      (jump _ (by norm_num) (by norm_num [f]) (by rw [cl]; norm_num))
    exact absurd (h.unique (d t ht)) (by norm_num)
  · let f : ℝ → ℝ := fun x => √(1 - x ^ 2)
    have none : ∀ e ∈ Icc (-1 : ℝ) 1, e ^ 2 = 1 → ¬ DifferentiableWithinAt ℝ f (Icc (-1) 1) e := by
      intro e he h1 hd
      have fe : f e = 0 := by simp [f, h1]
      have a := hd.hasDerivWithinAt.pow 2
      have b : HasDerivWithinAt (fun x : ℝ => 1 - x ^ 2) (-(2 * e)) (Icc (-1) 1) e := by
        simpa using ((hasDerivAt_pow 2 e).const_sub 1).hasDerivWithinAt
      have b' : HasDerivWithinAt (f ^ 2) (-(2 * e)) (Icc (-1) 1) e :=
        b.congr (fun x hx => Real.sq_sqrt (by nlinarith [hx.1, hx.2])) (by simp [fe, h1])
      have := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) e he).eq_deriv _ a b'
      rw [fe] at this
      have : e = 0 := by norm_num at this; exact this
      rw [this] at h1
      norm_num at h1
    refine ⟨f, by norm_num [f], by fun_prop, fun t ht => ?_, none _ (by norm_num) (by norm_num),
      none _ (by norm_num) (by norm_num)⟩
    exact DifferentiableAt.sqrt (by fun_prop) (by nlinarith [ht.1, ht.2])
  · open Arche.Lessons.Derivatives.Sign in
    obtain ⟨d, d0, dn, -⟩ := ripples
    let c := (ripple 1 - ripple (-1)) / 2
    have D : ∀ x, HasDerivAt (fun x => ripple x - c * x) (deriv ripple x - c) x := fun x => by
      simpa using! (d x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul c)
    refine ⟨fun x => ripple x - c * x, by simp only [c]; ring, fun x => (D x).differentiableAt,
      fun hc => ?_⟩
    have to0 : Tendsto (fun n : ℕ => 1 / (2 * Real.pi * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (2 * Real.pi))
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      push_cast
      rw [one_div_mul_one_div]
    have l := hc.tendsto.comp to0
    have l' : Tendsto (fun _ : ℕ => -1 - c) atTop (𝓝 (1 - c)) := by
      rw [(D 0).deriv, d0.deriv] at l
      refine l.congr fun n => ?_
      rw [Function.comp_apply, (D _).deriv, dn (n + 1) n.succ_pos]
    have := tendsto_nhds_unique tendsto_const_nhds l'
    linarith

/-- `how-far-in-five`: the smallest possible `f(5)` is -2, the largest is 13. The bounds hold
already if only the slopes between 0 and 5 are known. They are reached by the straight lines `3 - x`
and `3 + 2x`. -/
theorem how_far_in_five :
    IsLeast {y | ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, -1 ≤ deriv f x ∧ deriv f x ≤ 2) ∧
      f 0 = 3 ∧ f 5 = y} (-2) ∧
    IsGreatest {y | ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ (∀ x, -1 ≤ deriv f x ∧ deriv f x ≤ 2) ∧
      f 0 = 3 ∧ f 5 = y} 13 ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 5) → (∀ x ∈ Ioo (0 : ℝ) 5, DifferentiableAt ℝ f x) →
      (∀ x ∈ Ioo (0 : ℝ) 5, -1 ≤ deriv f x ∧ deriv f x ≤ 2) →
      (∃ x ∈ Ioo (0 : ℝ) 5, (f 5 - f 0) / 5 = deriv f x) ∧
        -5 ≤ f 5 - f 0 ∧ f 5 - f 0 ≤ 10) ∧
    (∀ x, HasDerivAt (fun x : ℝ => 3 - x) (-1) x) ∧ (3 : ℝ) - 0 = 3 ∧ (3 : ℝ) - 5 = -2 ∧
    (∀ x, HasDerivAt (fun x : ℝ => 3 + 2 * x) 2 x) ∧ (3 : ℝ) + 2 * 0 = 3 ∧
      (3 : ℝ) + 2 * 5 = 13 := by
  have bound : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 5) →
      (∀ x ∈ Ioo (0 : ℝ) 5, DifferentiableAt ℝ f x) →
      (∀ x ∈ Ioo (0 : ℝ) 5, -1 ≤ deriv f x ∧ deriv f x ≤ 2) →
      (∃ x ∈ Ioo (0 : ℝ) 5, (f 5 - f 0) / 5 = deriv f x) ∧
        -5 ≤ f 5 - f 0 ∧ f 5 - f 0 ≤ 10 := by
    intro f hc hd hb
    obtain ⟨x, hx, e⟩ := Arche.Lessons.Derivatives.MeanValue.one (by norm_num) hc hd
    have := hb x hx
    exact ⟨⟨x, hx, by linarith⟩, by linarith, by linarith⟩
  have down : ∀ x, HasDerivAt (fun x : ℝ => 3 - x) (-1) x := fun x => (hasDerivAt_id' x).const_sub 3
  have up : ∀ x, HasDerivAt (fun x : ℝ => 3 + 2 * x) 2 x := fun x => by
    simpa using ((hasDerivAt_id' x).const_mul 2).const_add 3
  refine ⟨⟨⟨fun x => 3 - x, fun x => (down x).differentiableAt, fun x => ?_, by norm_num,
      by norm_num⟩, ?_⟩,
    ⟨⟨fun x => 3 + 2 * x, fun x => (up x).differentiableAt, fun x => ?_, by norm_num,
      by norm_num⟩, ?_⟩, bound, down, by norm_num, by norm_num, up, by norm_num, by norm_num⟩
  · rw [(down x).deriv]; norm_num
  · rintro y ⟨f, hf, hb, h0, rfl⟩
    have := (bound f hf.continuous.continuousOn (fun x _ => hf x) fun x _ => hb x).2.1
    linarith
  · rw [(up x).deriv]; norm_num
  · rintro y ⟨f, hf, hb, h0, rfl⟩
    have := (bound f hf.continuous.continuousOn (fun x _ => hf x) fun x _ => hb x).2.2
    linarith

end Arche.Drills.Items.TwoCameras
