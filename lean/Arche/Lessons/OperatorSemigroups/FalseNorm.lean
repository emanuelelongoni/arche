import Arche.Lessons.OperatorSemigroups.Semigroup
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.PSeries

/-! `ana.semigroups.false-norm.witness`: rotations of unbounded speed on `ℓ²`. -/

open Filter Topology Set MeasureTheory
open scoped lp ENNReal
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.FalseNorm
open Basic Arche.Lessons.OperatorSemigroups.Semigroup

/-- The complex sequences `(x n)`, `n ≥ 1`, with `∑ |x n|² < ∞`. -/
abbrev L2 := lp (fun _ : ℕ+ => ℂ) 2

lemma mem_iff {f : ℕ+ → ℂ} : Memℓp f 2 ↔ Summable fun n => ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff (by simp)]; simp

lemma summable_sq (x : L2) : Summable fun n => ‖x n‖ ^ 2 := mem_iff.1 (lp.memℓp x)

lemma norm_sq (x : L2) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by simp) x
  simpa using this

/-- The factor `e^{int}`. -/
def fac (t : ℝ) (n : ℕ+) : ℂ := Complex.exp (Complex.I * ((n : ℝ) * t : ℝ))

lemma norm_fac (t : ℝ) (n : ℕ+) : ‖fac t n‖ = 1 := by
  rw [fac, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma fac_zero (n : ℕ+) : fac 0 n = 1 := by simp [fac]

lemma fac_add (s t : ℝ) (n : ℕ+) : fac (s + t) n = fac s n * fac t n := by
  rw [fac, fac, fac, ← Complex.exp_add]; congr 1; push_cast; ring

lemma fac_deriv (n : ℕ+) : HasDerivAt (fun t => fac t n) (Complex.I * n) 0 := by
  have h : HasDerivAt (fun t : ℝ => Complex.I * ((n : ℝ) * t : ℝ)) (Complex.I * n) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).ofReal_comp).const_mul Complex.I
    simpa using this
  simpa [fac] using h.cexp

/-- `(T t x) n = e^{int} x n`. -/
def rot (t : ℝ) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => fac t n * x n, mem_iff.2 (by simpa [norm_fac] using summable_sq x)⟩
      map_add' := fun x y => lp.ext (funext fun n => mul_add _ _ _)
      map_smul' := fun c x => lp.ext (funext fun n => mul_left_comm _ _ _) }
    1 fun x => by
      rw [one_mul]
      refine le_of_sq_le_sq (le_of_eq ?_) (norm_nonneg x)
      rw [norm_sq, norm_sq]
      exact tsum_congr fun n => by simp [norm_fac]

lemma rot_apply (t : ℝ) (x : L2) (n : ℕ+) : rot t x n = fac t n * x n := rfl

/-- The maps preserve lengths. -/
lemma norm_rot (t : ℝ) (x : L2) : ‖rot t x‖ = ‖x‖ := by
  have : ‖rot t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq, norm_sq]; exact tsum_congr fun n => by simp [rot_apply, norm_fac]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- `‖T t x - x‖² = ∑ |e^{int} - 1|² |x n|²`. -/
lemma norm_rot_sub (t : ℝ) (x : L2) :
    ‖rot t x - x‖ ^ 2 = ∑' n, ‖fac t n - 1‖ ^ 2 * ‖x n‖ ^ 2 := by
  rw [norm_sq]
  refine tsum_congr fun n => ?_
  change ‖fac t n * x n - x n‖ ^ 2 = _
  rw [← sub_one_mul, norm_mul, mul_pow]

lemma tendsto_of_sq {l : Filter ℝ} {f : ℝ → L2} {y : L2}
    (h : Tendsto (fun t => ‖f t - y‖ ^ 2) l (𝓝 0)) : Tendsto f l (𝓝 y) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

lemma rot_cont (x : L2) : Tendsto (fun t => rot t x) (𝓝[>] 0) (𝓝 x) := by
  refine tendsto_of_sq ?_
  simp only [norm_rot_sub]
  have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun t n => ‖fac t n - 1‖ ^ 2 * ‖x n‖ ^ 2) (g := fun _ => 0)
    (bound := fun n => 4 * ‖x n‖ ^ 2) ((summable_sq x).mul_left 4) (fun n => ?_)
    (Eventually.of_forall fun t n => ?_)
  · simpa using this
  · have h : Tendsto (fun t => fac t n) (𝓝[>] 0) (𝓝 1) := by
      have := (fac_deriv n).continuousAt.tendsto
      rw [fac_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (((h.sub_const 1).norm).pow 2).mul_const (‖x n‖ ^ 2)
  · have : ‖fac t n - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_fac, norm_one]; norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    nlinarith [norm_nonneg (fac t n - 1)]

/-- `T` is a contraction semigroup. -/
def T : ContractionSemigroup ℂ L2 where
  T := rot
  zero := ContinuousLinearMap.ext fun x => lp.ext (funext fun n => by
    rw [rot_apply, fac_zero, one_mul]; rfl)
  add := fun _ _ x => lp.ext (funext fun n => by simp only [rot_apply, fac_add, mul_assoc])
  contr := fun _ x => (norm_rot _ x).le
  cont := rot_cont

/-- The sequence `e m`. -/
def e (m : ℕ+) : L2 := ⟨Pi.single m 1, mem_iff.2 (summable_of_ne_finset_zero (s := {m})
  fun n hn => by rw [Pi.single_eq_of_ne (by simpa using hn)]; simp)⟩

lemma norm_e (m : ℕ+) : ‖e m‖ = 1 := by
  have : ‖e m‖ ^ 2 = 1 := by
    rw [norm_sq, tsum_eq_single m]
    · simp [e]
    · intro n hn; change ‖(Pi.single m 1 : ℕ+ → ℂ) n‖ ^ 2 = 0
      rw [Pi.single_eq_of_ne hn]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- For `t = π / n`: `T t (e n) = - e n`. -/
lemma rot_e (m : ℕ+) : rot (Real.pi / m) (e m) = -e m := by
  refine lp.ext (funext fun n => ?_)
  rw [rot_apply]
  change fac _ n * (Pi.single m 1 : ℕ+ → ℂ) n = -(Pi.single m 1 : ℕ+ → ℂ) n
  rcases eq_or_ne n m with rfl | hn
  · have : fac (Real.pi / n) n = -1 := by
      rw [fac, mul_div_cancel₀ _ (by exact_mod_cast n.ne_zero), mul_comm, Complex.exp_pi_mul_I]
    rw [this]; ring
  · rw [Pi.single_eq_of_ne hn]; simp

lemma norm_rot_e (m : ℕ+) : ‖rot (Real.pi / m) (e m) - e m‖ = 2 := by
  rw [rot_e, ← neg_add', norm_neg, ← two_smul ℂ, norm_smul, norm_e]; simp

/-- `sup {‖T t x - x‖ : ‖x‖ ≤ 1}`. -/
def supDist {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ContractionSemigroup 𝕜 X) (t : ℝ) : ℝ :=
  sSup ((fun x => ‖S.T t x - x‖) '' Metric.closedBall 0 1)

lemma supDist_eq {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : ContractionSemigroup 𝕜 X) (t : ℝ) : supDist S t = ‖S.T t - 1‖ := by
  rw [← ContinuousLinearMap.sSup_unitClosedBall_eq_norm]; rfl

lemma supDist_T (m : ℕ+) : supDist T (Real.pi / m) = 2 := by
  rw [supDist_eq]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    change ‖rot _ x - x‖ ≤ _
    exact (norm_sub_le _ _).trans (by rw [norm_rot]; linarith)
  · have := (T.T (Real.pi / m) - 1).le_opNorm (e m)
    rw [norm_e, mul_one] at this
    exact (norm_rot_e m).symm.le.trans this

/-- The supremum is `2` for arbitrarily small `t`. -/
lemma small_times (ε : ℝ) (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ t < ε ∧ supDist T t = 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / ε)
  refine ⟨Real.pi / (⟨n + 1, n.succ_pos⟩ : ℕ+), by have := Real.pi_pos; positivity, ?_,
    supDist_T _⟩
  rw [div_lt_iff₀ hε] at hn
  rw [div_lt_iff₀ (by positivity)]
  push_cast; nlinarith

/-- The generator is `(A x) n = i n x n` ... -/
lemma hasGen_iff (x y : L2) : HasGen T x y ↔ ∀ n : ℕ+, y n = Complex.I * n * x n := by
  have quot (n : ℕ+) : Tendsto (fun t : ℝ => t⁻¹ • (fac t n - 1)) (𝓝[>] 0) (𝓝 (Complex.I * n)) := by
    have := tendsto_quot ((fac_deriv n).hasDerivWithinAt (s := Ioi 0))
    simpa [fac_zero] using this
  constructor
  · intro h n
    have h1 : Tendsto (fun t : ℝ => (t⁻¹ • (rot t x - x)) n) (𝓝[>] 0) (𝓝 (y n)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun t => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 h))
      exact lp.norm_apply_le_norm two_ne_zero (t⁻¹ • (rot t x - x) - y) n
    refine tendsto_nhds_unique h1 (((quot n).mul_const (x n)).congr fun t => ?_)
    change _ = t⁻¹ • (fac t n * x n - x n)
    rw [← sub_one_mul, smul_mul_assoc]
  · intro h
    refine tendsto_of_sq ?_
    have eq (t : ℝ) : ‖t⁻¹ • (rot t x - x) - y‖ ^ 2 =
        ∑' n : ℕ+, ‖t⁻¹ • (fac t n - 1) - Complex.I * n‖ ^ 2 * ‖x n‖ ^ 2 := by
      rw [norm_sq]
      refine tsum_congr fun n => ?_
      change ‖t⁻¹ • (fac t n * x n - x n) - y n‖ ^ 2 = _
      rw [h n, ← sub_one_mul, ← smul_mul_assoc, ← sub_mul, norm_mul, mul_pow]
    change Tendsto (fun t : ℝ => ‖t⁻¹ • (rot t x - x) - y‖ ^ 2) _ _
    simp only [eq]
    have := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun t (n : ℕ+) => ‖t⁻¹ • (fac t n - 1) - Complex.I * n‖ ^ 2 * ‖x n‖ ^ 2)
      (g := fun _ => 0) (bound := fun n => 4 * ‖y n‖ ^ 2) ((summable_sq y).mul_left 4)
      (fun n => ?_) ?_
    · simpa using this
    · simpa using ((((quot n).sub_const (Complex.I * n)).norm).pow 2).mul_const (‖x n‖ ^ 2)
    · filter_upwards [self_mem_nhdsWithin] with t ht n
      have ht' : 0 < t := ht
      have b1 : ‖t⁻¹ • (fac t n - 1)‖ ≤ n := by
        have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (n : ℝ) * t)
        rw [Real.norm_of_nonneg (by positivity)] at this
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht'.le, inv_mul_le_iff₀ ht', mul_comm t]
        exact this
      have b2 : ‖Complex.I * (n : ℂ)‖ = n := by simp
      have b3 : ‖t⁻¹ • (fac t n - 1) - Complex.I * n‖ ≤ 2 * n :=
        (norm_sub_le _ _).trans (by rw [b2]; linarith)
      rw [Real.norm_of_nonneg (by positivity), h n, norm_mul, b2, mul_pow, ← mul_assoc]
      gcongr
      calc _ ≤ (2 * (n : ℝ)) ^ 2 := by gcongr
        _ = _ := by ring

/-- ... defined for the `x` with `∑ n² |x n|² < ∞`. -/
lemma domain_iff (x : L2) :
    x ∈ (generator T).domain ↔ Summable fun n : ℕ+ => (n : ℝ) ^ 2 * ‖x n‖ ^ 2 := by
  have k (n : ℕ+) : ‖Complex.I * n * x n‖ ^ 2 = (n : ℝ) ^ 2 * ‖x n‖ ^ 2 := by
    simp [mul_pow]
  constructor
  · rintro ⟨y, hy⟩
    refine (summable_sq y).congr fun n => ?_
    rw [(hasGen_iff x y).1 hy n, k]
  · intro h
    exact ⟨⟨fun n => Complex.I * n * x n, mem_iff.2 (h.congr fun n => (k n).symm)⟩,
      (hasGen_iff _ _).2 fun n => rfl⟩

/-- The sequence `1 / n`. -/
def harm : L2 := ⟨fun n => (n : ℂ)⁻¹, mem_iff.2 (by
  have := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
  simpa [Function.comp_def] using this.comp_injective PNat.coe_injective)⟩

lemma harm_not_mem : harm ∉ (generator T).domain := by
  rw [domain_iff]
  intro h
  have one (n : ℕ+) : (n : ℝ) ^ 2 * ‖harm n‖ ^ 2 = 1 := by
    change (n : ℝ) ^ 2 * ‖(n : ℂ)⁻¹‖ ^ 2 = 1
    have : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
    simp [this]
  simp only [one, summable_const_iff] at h
  exact one_ne_zero h

/-- *What is true*: if `‖T t - 1‖ → 0`, then the generator is defined everywhere and bounded. -/
theorem what_is_true {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] (S : ContractionSemigroup 𝕜 X)
    (h : Tendsto (supDist S) (𝓝[>] 0) (𝓝 0)) :
    (generator S).domain = ⊤ ∧
      ∃ B : X →L[𝕜] X, ∀ x : (generator S).domain, generator S x = B x := by
  simp only [funext (supDist_eq S)] at h
  have ev := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨t, ht, k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
  have ht' : 0 < t := ht
  let V : X →L[𝕜] X := ((t⁻¹ : ℝ) : 𝕜) • integ S t
  have hV (x : X) : V x = t⁻¹ • integ S t x := (RCLike.real_smul_eq_coe_smul _ _).symm
  have small : ‖1 - V‖ < 1 := by
    refine lt_of_le_of_lt (b := 1 / 2) ?_ (by norm_num)
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    have e : (1 - V) x = t⁻¹ • ∫ s in (0 : ℝ)..t, (x - orb S x s) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((orb_continuous S x).intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
        smul_sub, smul_smul, inv_mul_cancel₀ ht'.ne', one_smul]
      change x - V x = _
      rw [hV]; rfl
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := 1 / 2 * ‖x‖) (f := fun s => x - orb S x s) fun s hs => by
        rw [uIoc_of_le ht'.le] at hs
        rw [orb_of_nonneg S hs.1.le, norm_sub_rev]
        exact (S.T s - 1).le_of_opNorm_le (le_of_lt (k hs)) x
    rw [sub_zero, abs_of_pos ht'] at b
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg ht'.le, inv_mul_le_iff₀ ht']
    linarith
  have top : (generator S).domain = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    have u := isUnit_one_sub_of_norm_lt_one small
    rw [sub_sub_cancel] at u
    obtain ⟨W, hW⟩ := u.exists_right_inv
    have e : V (W y) = y := congrArg (fun B : X →L[𝕜] X => B y) hW
    rw [← e]
    exact ⟨_, (hasGen_integ S ht'.le (W y)).smul ((t⁻¹ : ℝ) : 𝕜)⟩
  refine ⟨top, ?_⟩
  have mem (x : X) : x ∈ (generator S).domain := top ▸ Submodule.mem_top
  let G : X →ₗ[𝕜] X := (generator S).toFun ∘ₗ LinearMap.codRestrict _ LinearMap.id mem
  have hG (x : X) : G x = generator S ⟨x, mem x⟩ := rfl
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := G) fun u x y hx hy => ?_, fun x => rfl⟩
  obtain ⟨_, e⟩ := generator_closed S (fun n => ⟨u n, mem _⟩) x y hx hy
  exact e.symm

/-- `ana.semigroups.false-norm.witness`. Both parts of the claim fail for the rotations `T` of
`ℓ²`; the times at which the supremum is `2`; the generator; the sequence `1 / n`. -/
theorem false_norm :
    (∀ t x, ∀ n : ℕ+, T.T t x n = Complex.exp (Complex.I * ((n : ℝ) * t : ℝ)) * x n) ∧
    (∀ t x, ‖T.T t x‖ = ‖x‖) ∧
    (∀ n : ℕ+, ‖e n‖ = 1 ∧ T.T (Real.pi / n) (e n) = -e n ∧
      ‖T.T (Real.pi / n) (e n) - e n‖ = 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ supDist T t = 2) ∧
    ¬ Tendsto (supDist T) (𝓝[>] 0) (𝓝 0) ∧
    (∀ x : L2, x ∈ (generator T).domain ↔ Summable fun n : ℕ+ => (n : ℝ) ^ 2 * ‖x n‖ ^ 2) ∧
    (∀ (x : (generator T).domain) (n : ℕ+), generator T x n = Complex.I * n * (x : L2) n) ∧
    (∀ n : ℕ+, harm n = 1 / n) ∧ harm ∉ (generator T).domain ∧ (generator T).domain ≠ ⊤ := by
  refine ⟨fun _ _ _ => rfl, norm_rot, fun n => ⟨norm_e n, rot_e n, norm_rot_e n⟩, small_times,
    fun h => ?_, domain_iff, fun x => (hasGen_iff _ _).1 (generator_spec T x),
    fun n => (one_div _).symm, harm_not_mem, fun h => harm_not_mem (h ▸ Submodule.mem_top)⟩
  have ev := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨ε, hε, k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  obtain ⟨t, h0, h1, h2⟩ := small_times ε hε
  have : supDist T t < 1 := k ⟨h0, h1⟩
  rw [h2] at this
  norm_num at this

end Arche.Lessons.OperatorSemigroups.FalseNorm
