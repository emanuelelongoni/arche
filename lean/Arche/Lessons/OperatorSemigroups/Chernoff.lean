import Arche.Lessons.OperatorSemigroups.Shared
import Arche.Lessons.OperatorSemigroups.Semigroup
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! Chernoff's product formula, with the Poisson distribution comparing powers and exponentials. -/

namespace Arche.Lessons.OperatorSemigroups.Chernoff

set_option linter.unusedSectionVars false

open Filter Topology Shared Basic Set Arche.Lessons.OperatorSemigroups.Semigroup

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma pow_contr {C : X →L[𝕜] X} (hC : ‖C‖ ≤ 1) (k : ℕ) (x : X) : ‖(C ^ k) x‖ ≤ ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (C.le_of_opNorm_le hC _).trans (by rwa [one_mul])

lemma pow_step {C : X →L[𝕜] X} (hC : ‖C‖ ≤ 1) (k : ℕ) (x : X) :
    ‖(C ^ k) x - x‖ ≤ k * ‖(C - 1) x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (C ^ (k + 1)) x - x = (C ^ k) ((C - 1) x) + ((C ^ k) x - x) := by
      rw [pow_succ]
      change (C ^ k) (C x) - x = (C ^ k) (C x - x) + _
      rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [pow_contr hC k ((C - 1) x)]

/-- `‖C^k x - C^n x‖ ≤ |k - n| ‖(C-1) x‖`. -/
lemma pow_diff {C : X →L[𝕜] X} (hC : ‖C‖ ≤ 1) (k n : ℕ) (x : X) :
    ‖(C ^ k) x - (C ^ n) x‖ ≤ |(k : ℝ) - n| * ‖(C - 1) x‖ := by
  wlog h : n ≤ k generalizing k n
  · rw [norm_sub_rev, abs_sub_comm]; exact this n k (le_of_not_ge h)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : (C ^ (n + m)) x - (C ^ n) x = (C ^ n) ((C ^ m) x - x) := by
    rw [pow_add, map_sub]; rfl
  rw [e]
  refine (pow_contr hC n _).trans ((pow_step hC m x).trans (le_of_eq ?_))
  push_cast
  rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg m)]

/-- Step 1. `‖e^{n(C-1)} x - C^n x‖ ≤ √n ‖(C-1) x‖`. The mean of `|N - n|` is at most the square
root of the variance `n` of `N`, here by `2 √n |k - n| ≤ n + (k - n)²`. -/
theorem power_exp [CompleteSpace X] {C : X →L[𝕜] X} (hC : ‖C‖ ≤ 1) (n : ℕ) (x : X) :
    ‖NormedSpace.exp (((n : ℝ) : 𝕜) • (C - 1)) x - (C ^ n) x‖ ≤ √n * ‖(C - 1) x‖ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have r : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have rr : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have w1 := ((weight_total n).mapL (RCLike.ofRealCLM (K := 𝕜))).smul_const ((C ^ n) x)
  have h1 := (exp_mean C (n : ℝ) x).sub w1
  have h2 := (((weight_total n).mul_right (√n / 2)).add
    ((weight_variance n).mul_right (1 / (2 * √n)))).mul_right ‖(C - 1) x‖
  have key := h1.norm_le_of_bounded h2 fun k => ?_
  · have e : (1 * (√(n : ℝ) / 2) + n * (1 / (2 * √n))) = √n := by
      field_simp; linarith
    rw [e] at key
    simpa using key
  · have w := weight_nonneg hn'.le k
    rw [RCLike.ofRealCLM_apply, ← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_nonneg w,
      mul_assoc, ← mul_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((pow_diff hC k n x).trans ?_) w
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have q := sq_nonneg (|(k : ℝ) - n| - √n)
    have q' := sq_abs ((k : ℝ) - n)
    have : √(n : ℝ) / 2 + (k - n) ^ 2 * (1 / (2 * √n)) = (n + ((k : ℝ) - n) ^ 2) / (2 * √n) := by
      field_simp; rw [Real.sq_sqrt hn'.le]
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The derivative of `s ↦ e^{sB} u(s)`. -/
lemma exp_deriv [CompleteSpace X] (B : X →L[𝕜] X) {u : ℝ → X} {u' : X} {s : ℝ}
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : 𝕜) • B) (u s))
      (NormedSpace.exp ((s : 𝕜) • B) (B (u s) + u')) s := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := 𝕜) B (s : 𝕜)
  have h2 := h1.scomp s (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt
  rw [RCLike.ofRealCLM_apply, RCLike.ofReal_one, one_smul] at h2
  have h3 := (ContinuousLinearMap.restrictScalarsL 𝕜 X X ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h2
  have h4 := h3.clm_apply hu
  refine h4.congr_deriv ?_
  rw [map_add]
  rfl

/-- `s ↦ e^{sB}` is a contraction semigroup for `B = c (C - 1)`, `c ≥ 0`, `‖C‖ ≤ 1`. -/
noncomputable def expSemigroup [CompleteSpace X] (C : X →L[𝕜] X) (hC : ‖C‖ ≤ 1) (c : ℝ)
    (hc : 0 ≤ c) : ContractionSemigroup 𝕜 X where
  T s := NormedSpace.exp ((s : 𝕜) • ((c : 𝕜) • (C - 1)))
  zero := by simp
  add {s t} _ _ x := by
    let _ : NormedAlgebra ℚ (X →L[𝕜] X) := NormedAlgebra.restrictScalars ℚ 𝕜 _
    rw [RCLike.ofReal_add, add_smul, NormedSpace.exp_add_of_commute]
    · rfl
    · exact ((Commute.refl _).smul_left _).smul_right _
  contr {t} ht x := by
    rw [smul_smul, ← RCLike.ofReal_mul]
    simpa using ContinuousLinearMap.le_of_opNorm_le _
      (exp_contraction C hC (mul_nonneg ht hc)) x
  cont x := by
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    have : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
    have h := (exp_deriv ((c : 𝕜) • (C - 1)) (hasDerivAt_const (0 : ℝ) x)).continuousAt
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this

/-- The generator of `e^{sB}` is `B`. -/
lemma expSemigroup_gen [CompleteSpace X] (C : X →L[𝕜] X) (hC : ‖C‖ ≤ 1) (c : ℝ)
    (hc : 0 ≤ c) (x : X) : HasGen (expSemigroup C hC c hc) x (((c : 𝕜) • (C - 1)) x) := by
  have h := (exp_deriv ((c : 𝕜) • (C - 1)) (hasDerivAt_const (0 : ℝ) x)).tendsto_slope_zero_right
  simpa [HasGen, expSemigroup] using h

/-- Contractions that converge on a dense set converge everywhere. -/
lemma tendsto_of_dense {ι : Type*} {l : Filter ι} {L : ι → X →L[𝕜] X} {L₀ : X →L[𝕜] X}
    (h : ∀ᶠ n in l, ‖L n‖ ≤ 1) (h₀ : ‖L₀‖ ≤ 1) {s : Set X} (hs : Dense s)
    (hc : ∀ x ∈ s, Tendsto (fun n => L n x) l (𝓝 (L₀ x))) (x : X) :
    Tendsto (fun n => L n x) l (𝓝 (L₀ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, d⟩ := Metric.dense_iff.1 hs x (ε / 3) (by positivity)
  filter_upwards [h, Metric.tendsto_nhds.1 (hc y d) (ε / 3) (by positivity)] with n hn a
  rw [dist_eq_norm] at a ⊢
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have b := (L n).le_of_opNorm_le hn (y - x)
  have c := L₀.le_of_opNorm_le h₀ (y - x)
  rw [map_sub, one_mul] at b c
  have e : L n x - L₀ x = (L n y - L₀ y) - (L n y - L n x) + (L₀ y - L₀ x) := by abel
  rw [e]
  linarith [norm_add_le ((L n y - L₀ y) - (L n y - L n x)) (L₀ y - L₀ x),
    norm_sub_le (L n y - L₀ y) (L n y - L n x)]

variable [CompleteSpace X]

/-- The inverse `(1 - A)⁻¹` for the generator `A` of a contraction semigroup. -/
noncomputable abbrev inv (S : ContractionSemigroup 𝕜 X) : X →L[𝕜] X := resolvent S 1 one_pos

lemma inv_norm (S : ContractionSemigroup 𝕜 X) : ‖inv S‖ ≤ 1 := by
  simpa using norm_resolvent S one_pos

lemma inv_gen (S : ContractionSemigroup 𝕜 X) (x : X) : HasGen S (inv S x) (inv S x - x) := by
  simpa using hasGen_resolvent S one_pos x

lemma inv_sub {S : ContractionSemigroup 𝕜 X} {x y : X} (h : HasGen S x y) :
    inv S (x - y) = x := by
  rw [map_sub, (resolvent_comm S one_pos h).unique (inv_gen S x)]; abel

/-- Step 2. The inverses converge: `Rₙ y → R y` for all `y`, if `Aₙ x → A x` on a subspace whose
image under `1 - A` is dense. -/
theorem inverses {Q : ℕ → ContractionSemigroup 𝕜 X} {S : ContractionSemigroup 𝕜 X}
    {D : Set X} {A : X → X} {B : ℕ → X → X} (hA : ∀ x ∈ D, HasGen S x (A x))
    (hB : ∀ n x, HasGen (Q n) x (B n x))
    (hd : Dense ((fun x => x - A x) '' D))
    (hc : ∀ x ∈ D, Tendsto (fun n => B n x) atTop (𝓝 (A x))) (y : X) :
    Tendsto (fun n => inv (Q n) y) atTop (𝓝 (inv S y)) := by
  refine tendsto_of_dense (Eventually.of_forall fun n => inv_norm _) (inv_norm S) hd ?_ y
  rintro _ ⟨x, hx, rfl⟩
  simp only
  rw [inv_sub (hA x hx), tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 (hc x hx))
  have e : inv (Q n) (x - A x) - x = inv (Q n) (B n x - A x) := by
    have h : inv (Q n) (B n x - A x) = inv (Q n) (x - A x) - inv (Q n) (x - B n x) := by
      rw [← map_sub]; congr 1; abel
    rw [h, inv_sub (hB n x)]
  rw [e]
  simpa using (inv (Q n)).le_of_opNorm_le (inv_norm _) (B n x - A x)

/-- Step 3, the estimate: the derivative of `s ↦ e^{(t-s)Aₙ} Rₙ T(s) R x` is
`e^{(t-s)Aₙ} (R - Rₙ) T(s) x`, and the norm of the difference of the end values is at most the
integral of the norm. -/
lemma compare (Q S : ContractionSemigroup 𝕜 X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖inv Q (S.T t (inv S x)) - Q.T t (inv Q (inv S x))‖ ≤
      ∫ s in (0 : ℝ)..t, ‖inv S (orb S x s) - inv Q (orb S x s)‖ := by
  have d : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => Q.T (t - s) (inv Q (S.T s (inv S x))))
      (Q.T (t - s) (inv S (S.T s x) - inv Q (S.T s x))) (Icc 0 t) s := by
    intro s hs
    have h1 := (orbit_deriv (inv_gen S x) hs.1).mono (fun r (hr : r ∈ Icc 0 t) => hr.1)
    have h2 := ((ContinuousLinearMap.restrictScalars ℝ (inv Q)).hasFDerivAt).comp_hasDerivWithinAt
      s h1
    refine (prod_deriv hs h2 (inv_gen Q (S.T s (inv S x)))).congr_deriv ?_
    rw [← map_sub, ← T_resolvent_comm S one_pos hs.1]
    congr 1
    change inv Q (S.T s (inv S x - x)) - _ = _
    rw [map_sub, map_sub]; abel
  have i := ftc ht d (continuousOn_T Q (by fun_prop) (fun s hs => sub_nonneg.2 hs.2)
    (((inv S).continuous.comp_continuousOn ((orbit_continuousOn S x).mono Icc_subset_Ici_self)).sub
      ((inv Q).continuous.comp_continuousOn
        ((orbit_continuousOn S x).mono Icc_subset_Ici_self))))
  rw [sub_self, sub_zero, T_zero, T_zero] at i
  rw [← i]
  refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_
  · refine Eventually.of_forall fun s hs => ?_
    rw [orb_of_nonneg S hs.1.le]
    exact Q.contr (sub_nonneg.2 hs.2) _
  · exact (((inv S).continuous.comp (orb_continuous S x)).sub
      ((inv Q).continuous.comp (orb_continuous S x))).norm.intervalIntegrable _ _

/-- Step 3. If the inverses converge, the semigroups converge. -/
theorem exponentials {Q : ℕ → ContractionSemigroup 𝕜 X} {S : ContractionSemigroup 𝕜 X}
    (hR : ∀ y, Tendsto (fun n => inv (Q n) y) atTop (𝓝 (inv S y))) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Tendsto (fun n => (Q n).T t x) atTop (𝓝 (S.T t x)) := by
  have dR : DenseRange (inv S) := (domain_dense S).mono fun x hx =>
    ⟨_, inv_sub (generator_spec S ⟨x, hx⟩)⟩
  have dRR : DenseRange fun x => inv S (inv S x) := dR.comp dR (inv S).continuous
  refine tendsto_of_dense (Eventually.of_forall fun n => norm_T _ ht) (norm_T S ht) dRR ?_ x
  rintro _ ⟨x, rfl⟩
  have lim : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
      ‖inv S (orb S x s) - inv (Q n) (orb S x s)‖) atTop (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := 0) (b := t) (l := atTop)
      (F := fun n s => ‖inv S (orb S x s) - inv (Q n) (orb S x s)‖) (f := fun _ => 0)
      (fun _ => 2 * ‖x‖) ?_ ?_ (by simp) ?_
    · simpa using this
    · exact Eventually.of_forall fun n => (((inv S).continuous.comp (orb_continuous S x)).sub
        ((inv (Q n)).continuous.comp (orb_continuous S x))).norm.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_
      rw [norm_norm]
      have a := (inv S).le_of_opNorm_le (inv_norm S) (orb S x s)
      have b := (inv (Q n)).le_of_opNorm_le (inv_norm _) (orb S x s)
      linarith [norm_sub_le (inv S (orb S x s)) (inv (Q n) (orb S x s)), norm_orb S x s]
    · refine Eventually.of_forall fun s _ => ?_
      simpa using ((hR (orb S x s)).const_sub (inv S (orb S x s))).norm
  have l1 : Tendsto (fun n => inv (Q n) (S.T t (inv S x)) - (Q n).T t (inv (Q n) (inv S x)))
      atTop (𝓝 0) := squeeze_zero_norm (fun n => compare (Q n) S ht x) lim
  have l2 : Tendsto (fun n => (Q n).T t (inv (Q n) (inv S x) - inv S (inv S x))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (Q n).contr ht _)
      (tendsto_iff_norm_sub_tendsto_zero.1 (hR (inv S x)))
  have l3 := ((hR (S.T t (inv S x))).sub l1).sub l2
  rw [sub_zero, sub_zero, ← T_resolvent_comm S one_pos ht] at l3
  refine l3.congr fun n => ?_
  rw [map_sub]; abel

/-- `ana.semigroups.chernoff.proof`. Chernoff's product formula: `F (t/n) ^ n x → T(t) x`. -/
theorem chernoff (S : ContractionSemigroup 𝕜 X) (D : Submodule 𝕜 X)
    (hD : D ≤ (generator S).domain)
    (dense : Dense {y : X | ∃ (x : X) (hx : x ∈ D), y = x - generator S ⟨x, hD hx⟩})
    (F : ℝ → X →L[𝕜] X) (contr : ∀ t, 0 ≤ t → ‖F t‖ ≤ 1) (zero : F 0 = 1)
    (first : ∀ (x : X) (hx : x ∈ D), Tendsto (fun t : ℝ => t⁻¹ • (F t x - x)) (𝓝[>] 0)
      (𝓝 (generator S ⟨x, hD hx⟩))) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (F (t / n) ^ n) x) atTop (𝓝 (S.T t x)) := by
  classical
  rcases ht.eq_or_lt with rfl | ht'
  · simp [zero, T_zero]
  let C (n : ℕ) : X →L[𝕜] X := F (t / n)
  have hC (n : ℕ) : ‖C n‖ ≤ 1 := contr _ (by positivity)
  let Q (n : ℕ) : ContractionSemigroup 𝕜 X := expSemigroup (C n) (hC n) (n / t) (by positivity)
  let B (n : ℕ) (x : X) : X := ((n / t : ℝ) : 𝕜) • (C n - 1) x
  let A (x : X) : X := if h : x ∈ (generator S).domain then generator S ⟨x, h⟩ else 0
  have hA (x) (hx : x ∈ D) : A x = generator S ⟨x, hD hx⟩ := dite_eq_left (hD hx)
  have hB (x) (hx : x ∈ D) : Tendsto (fun n => B n x) atTop (𝓝 (A x)) := by
    rw [hA x hx]
    have l : Tendsto (fun n : ℕ => t / n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat t, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact mem_Ioi.2 (by positivity)
    refine ((first x hx).comp l).congr fun n => ?_
    simp only [Function.comp, B, C]
    rw [inv_div, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rfl
  have s2 := inverses (Q := Q) (S := S) (D := D) (A := A) (B := B)
    (fun x hx => by rw [hA x hx]; exact generator_spec S ⟨x, hD hx⟩)
    (fun n x => expSemigroup_gen (C n) (hC n) (n / t) (by positivity) x)
    (dense.mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp only [hA x hx]⟩)) hB
  have s3 := fun x => exponentials s2 ht x
  have dD : Dense (D : Set X) := by
    have dR : DenseRange (inv S) := (domain_dense S).mono fun x hx =>
      ⟨_, inv_sub (generator_spec S ⟨x, hx⟩)⟩
    refine (dR.dense_image (inv S).continuous dense).mono ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [inv_sub (generator_spec S ⟨x, hD hx⟩)]
    exact hx
  refine tendsto_of_dense (L := fun n => C n ^ n) (Eventually.of_forall fun n =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simpa using pow_contr (hC n) n x) (norm_T S ht) dD (fun x hx => ?_) x
  have diff : Tendsto (fun n => (Q n).T t x - (C n ^ n) x) atTop (𝓝 0) := by
    have l : Tendsto (fun n : ℕ => t / √n * ‖B n x‖) atTop (𝓝 0) := by
      have := (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
        t)).mul (hB x hx).norm
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) l
    have e : (Q n).T t = NormedSpace.exp (((n : ℝ) : 𝕜) • (C n - 1)) := by
      change NormedSpace.exp _ = _
      rw [smul_smul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ ht'.ne']
    rw [e]
    refine (power_exp (hC n) n x).trans (le_of_eq ?_)
    simp only [B]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), ← mul_assoc]
    congr 1
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    field_simp
    exact Real.sq_sqrt (Nat.cast_nonneg n)
  simpa using (s3 x).sub diff

end Arche.Lessons.OperatorSemigroups.Chernoff
