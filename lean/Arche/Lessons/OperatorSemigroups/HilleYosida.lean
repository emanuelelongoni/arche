import Arche.Lessons.OperatorSemigroups.Semigroup
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! `ana.semigroups.hille-yosida.proof`: Yosida's bounded approximations. -/

open Filter Topology Set MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.HilleYosida
open Basic Arche.Lessons.OperatorSemigroups.Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-! ### The exponential of a bounded operator -/

/-- `e^{tB}`, the exponential series. -/
def E (B : X →L[𝕜] X) (t : ℝ) : X →L[𝕜] X := NormedSpace.exp ((t : 𝕜) • B)

lemma exp_add' {B C : X →L[𝕜] X} (h : Commute B C) :
    NormedSpace.exp (B + C) = NormedSpace.exp B * NormedSpace.exp C :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := 𝕜) h
    ((NormedSpace.expSeries_radius_eq_top 𝕜 (X →L[𝕜] X)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top 𝕜 (X →L[𝕜] X)).symm ▸ edist_lt_top _ _)

lemma E_add (B : X →L[𝕜] X) (s t : ℝ) : E B (s + t) = E B s * E B t := by
  rw [E, E, E, RCLike.ofReal_add, add_smul]
  exact exp_add' (((Commute.refl B).smul_left _).smul_right _)

lemma E_zero (B : X →L[𝕜] X) : E B 0 = 1 := by simp [E]

lemma E_comm {B C : X →L[𝕜] X} (h : Commute B C) (t : ℝ) : Commute C (E B t) :=
  (Commute.exp_right (h.symm.smul_right _))

lemma E_deriv (B : X →L[𝕜] X) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => E B s x) (E B t (B x)) t := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := 𝕜) B (t : 𝕜)
  have h2 : HasDerivAt (fun u : 𝕜 => NormedSpace.exp (u • B) x)
      (NormedSpace.exp ((t : 𝕜) • B) (B x)) (t : 𝕜) :=
    ((ContinuousLinearMap.apply 𝕜 X x).hasFDerivAt.comp_hasDerivAt _ h1)
  have h3 : HasDerivAt (fun s : ℝ => (s : 𝕜)) 1 t := by
    simpa using (RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := t)
  simpa [Function.comp_def, E] using h2.scomp t h3

/-- `‖e^B‖ ≤ e^{‖B‖}`. -/
lemma norm_exp_le (B : X →L[𝕜] X) : ‖NormedSpace.exp B‖ ≤ Real.exp ‖B‖ := by
  have hp (n : ℕ) : ‖B ^ n‖ ≤ ‖B‖ ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (by gcongr)
  rw [NormedSpace.exp_eq_tsum 𝕜, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_of_norm_bounded (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖B‖).hasSum fun n => ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, smul_eq_mul]
  gcongr; exact hp n

/-- The contraction semigroup `e^{tB}`. -/
def expSemigroup (B : X →L[𝕜] X) (h : ∀ t : ℝ, 0 ≤ t → ‖E B t‖ ≤ 1) :
    ContractionSemigroup 𝕜 X where
  T := E B
  zero := E_zero B
  add := fun _ _ x => by rw [E_add]; rfl
  contr := fun ht x => by simpa using (E B _).le_of_opNorm_le (h _ ht) x
  cont := fun x => by
    have := (E_deriv B x 0).continuousAt.tendsto
    rw [E_zero] at this
    exact this.mono_left nhdsWithin_le_nhds

lemma hasGen_exp (B : X →L[𝕜] X) (h : ∀ t : ℝ, 0 ≤ t → ‖E B t‖ ≤ 1) (x : X) :
    HasGen (expSemigroup B h) x (B x) := by
  have := tendsto_quot ((E_deriv B x 0).hasDerivWithinAt (s := Ioi 0))
  simpa [HasGen, expSemigroup, E_zero] using this

/-! ### Step 1: bounded operators -/

section
variable {A : X →ₗ.[𝕜] X} {R : ℝ → X →L[𝕜] X}

/-- `A_lam = lam² R(lam) - lam`. -/
def Y (R : ℝ → X →L[𝕜] X) (lam : ℝ) : X →L[𝕜] X :=
  ((lam ^ 2 : ℝ) : 𝕜) • R lam - (lam : 𝕜) • 1

lemma Y_apply (lam : ℝ) (x : X) : Y R lam x = lam • (lam • R lam x - x) := by
  change ((lam ^ 2 : ℝ) : 𝕜) • R lam x - (lam : 𝕜) • x = _
  rw [← RCLike.real_smul_eq_coe_smul, ← RCLike.real_smul_eq_coe_smul, smul_sub, smul_smul,
    pow_two]

/-- `lam R(lam) x - x = R(lam) A x` for `x ∈ D(A)`. -/
lemma R_dom {lam : ℝ} (h : IsResolvent A lam (R lam)) (x : A.domain) :
    lam • R lam x - x = R lam (A x) := by
  have := h.2 x
  rw [map_sub, (R lam).map_smul_of_tower] at this
  nth_rewrite 2 [← this]; abel

variable (dense : Dense (A.domain : Set X)) (hR : ∀ lam : ℝ, 0 < lam → IsResolvent A lam (R lam))
  (nR : ∀ lam : ℝ, 0 < lam → ‖R lam‖ ≤ 1 / lam)

include nR in
lemma norm_R {lam : ℝ} (hl : 0 < lam) (x : X) : lam * ‖R lam x‖ ≤ ‖x‖ := by
  have := (R lam).le_of_opNorm_le (nR lam hl) x
  rwa [one_div, ← div_eq_inv_mul, le_div_iff₀ hl, mul_comm] at this

include dense hR nR in
/-- `lam R(lam) y → y` for all `y`. -/
lemma tendsto_R (y : X) : Tendsto (fun lam : ℝ => lam • R lam y) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx, hxy⟩ := dense.exists_dist_lt y (by positivity : 0 < ε / 3)
  refine ⟨3 * (‖A ⟨x, hx⟩‖ + 1) / ε, fun lam hlam => ?_⟩
  have hl : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have h1 : ‖lam • R lam x - x‖ < ε / 3 := by
    rw [R_dom (hR lam hl) ⟨x, hx⟩]
    have := norm_R nR hl (A ⟨x, hx⟩)
    rw [ge_iff_le, div_le_iff₀ hε] at hlam
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hl.le]
  have h2 : ‖lam • R lam (y - x)‖ < ε / 3 := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    exact (norm_R nR hl _).trans_lt (by rwa [← dist_eq_norm])
  have h3 : ‖x - y‖ < ε / 3 := by rwa [← dist_eq_norm, dist_comm]
  rw [dist_eq_norm]
  calc ‖lam • R lam y - y‖ = ‖lam • R lam (y - x) + (lam • R lam x - x) + (x - y)‖ := by
        rw [map_sub, smul_sub]; congr 1; abel
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

include dense hR nR in
/-- `A_lam x → A x` for `x ∈ D(A)`. -/
lemma tendsto_Y (x : A.domain) : Tendsto (fun lam : ℝ => Y R lam x) atTop (𝓝 (A x)) := by
  refine (tendsto_R dense hR nR (A x)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hl
  rw [Y_apply, R_dom (hR lam hl)]

include nR in
/-- `e^{t A_lam} = e^{-lam t} e^{lam² t R(lam)}` has norm at most one. -/
lemma norm_E_Y {lam : ℝ} (hl : 0 < lam) (t : ℝ) (ht : 0 ≤ t) : ‖E (Y R lam) t‖ ≤ 1 := by
  have e : (t : 𝕜) • Y R lam =
      ((t * lam ^ 2 : ℝ) : 𝕜) • R lam + algebraMap 𝕜 (X →L[𝕜] X) ((-(lam * t) : ℝ) : 𝕜) := by
    rw [Algebra.algebraMap_eq_smul_one, Y, smul_sub, smul_smul, smul_smul, sub_eq_add_neg,
      ← neg_smul]
    push_cast; congr 3; ring
  have c : Commute (((t * lam ^ 2 : ℝ) : 𝕜) • R lam)
      (algebraMap 𝕜 (X →L[𝕜] X) ((-(lam * t) : ℝ) : 𝕜)) := (Algebra.commutes _ _).symm
  rw [E, e, exp_add' c, ← NormedSpace.algebraMap_exp_comm]
  refine (norm_mul_le _ _).trans ?_
  have h1 : ‖((t * lam ^ 2 : ℝ) : 𝕜) • R lam‖ ≤ lam * t := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    calc _ ≤ t * lam ^ 2 * (1 / lam) := by gcongr; exact nR lam hl
      _ = lam * t := by field_simp
  have h2 : ‖algebraMap 𝕜 (X →L[𝕜] X) (NormedSpace.exp ((-(lam * t) : ℝ) : 𝕜))‖ ≤
      Real.exp (-(lam * t)) := by
    rw [Algebra.algebraMap_eq_smul_one, norm_smul]
    have : NormedSpace.exp ((-(lam * t) : ℝ) : 𝕜) = ((Real.exp (-(lam * t)) : ℝ) : 𝕜) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := 𝕜) _).symm
    rw [this, RCLike.norm_ofReal, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
  calc _ ≤ Real.exp (lam * t) * Real.exp (-(lam * t)) := by
        gcongr; exact (norm_exp_le _).trans (Real.exp_le_exp.2 h1)
    _ = 1 := by rw [← Real.exp_add]; simp

/-! ### Step 2: the limit -/

/-- `R(lam) - R(mu) = (mu - lam) R(mu) R(lam)`. -/
lemma resolvent_identity {lam mu : ℝ} {P Q : X →L[𝕜] X} (h : IsResolvent A lam P)
    (k : IsResolvent A mu Q) (x : X) : P x - Q x = (mu - lam) • Q (P x) := by
  obtain ⟨hx, e⟩ := h.1 x
  have := k.2 ⟨P x, hx⟩
  have e2 : mu • P x - A ⟨P x, hx⟩ = x + (mu - lam) • P x := by
    nth_rewrite 3 [← e]; rw [sub_smul]; abel
  rw [e2, map_add, Q.map_smul_of_tower] at this
  change _ = P x at this
  nth_rewrite 1 [← this]; abel

lemma resolvent_commute {lam mu : ℝ} {P Q : X →L[𝕜] X} (h : IsResolvent A lam P)
    (k : IsResolvent A mu Q) (hne : lam ≠ mu) : Commute P Q := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := resolvent_identity h k x
  have h2 := resolvent_identity k h x
  have : (mu - lam) • (P (Q x) - Q (P x)) = 0 := by
    rw [smul_sub, ← h1, ← neg_sub lam mu, neg_smul, ← h2]; abel
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm))

include hR in
lemma Y_commute {lam mu : ℝ} (hl : 0 < lam) (hm : 0 < mu) : Commute (Y R lam) (Y R mu) := by
  rcases eq_or_ne lam mu with rfl | hne
  · exact Commute.refl _
  · have := resolvent_commute (hR lam hl) (hR mu hm) hne
    have one (c : 𝕜) (B : X →L[𝕜] X) : Commute (c • 1) B := (Commute.one_left B).smul_left c
    exact (((this.smul_left _).smul_right _).sub_right (one _ _).symm).sub_left (one _ _)
end

/-- Two semigroups are compared by integrating `d/ds (S (t - s) (S' s x))`. -/
lemma compare {S S' : ContractionSemigroup 𝕜 X} {x y y' : X} (h' : HasGen S' x y')
    (h : ∀ s : ℝ, 0 ≤ s → HasGen S (S'.T s x) (S'.T s y)) {t : ℝ} (ht : 0 ≤ t) :
    ‖S'.T t x - S.T t x‖ ≤ t * ‖y' - y‖ := by
  have := ftc ht (f := fun s => S.T (t - s) (S'.T s x))
    (f' := fun s => S.T (t - s) (S'.T s (y' - y)))
    (fun s hs => by
      have := prod_deriv hs ((orbit_deriv h' hs.1).mono Icc_subset_Ici_self) (h s hs.1)
      rwa [← map_sub, ← map_sub] at this)
    (continuousOn_T S (by fun_prop) (fun s hs => sub_nonneg.2 hs.2)
      ((orbit_continuousOn S' _).mono Icc_subset_Ici_self))
  simp only [sub_self, sub_zero, T_zero] at this
  rw [← this]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ‖y' - y‖)
    (f := fun s => S.T (t - s) (S'.T s (y' - y))) fun s hs => by
      rw [uIoc_of_le ht] at hs
      exact (S.contr (sub_nonneg.2 hs.2) _).trans (S'.contr hs.1.le _)
  simpa [abs_of_nonneg ht, mul_comm] using this

/-- A family of contraction semigroups that is uniformly Cauchy on bounded intervals for each
vector converges to a contraction semigroup, uniformly on bounded intervals. -/
lemma limit_semigroup (Z : ℝ → ContractionSemigroup 𝕜 X)
    (cau : ∀ (x : X) (b ε : ℝ), 0 < ε → ∃ N, ∀ lam ≥ N, ∀ mu ≥ N, ∀ t ∈ Icc 0 b,
      ‖(Z lam).T t x - (Z mu).T t x‖ ≤ ε) :
    ∃ S : ContractionSemigroup 𝕜 X, ∀ (x : X) (b ε : ℝ), 0 < ε → ∃ N, ∀ lam ≥ N,
      ∀ t ∈ Icc 0 b, ‖(Z lam).T t x - S.T t x‖ ≤ ε := by
  have ex (t : ℝ) (x : X) : ∃ y, Tendsto (fun lam => (Z lam).T (max t 0) x) atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := cau x (max t 0) (ε / 2) (by positivity)
    exact ⟨N, fun m hm n hn => by
      rw [dist_eq_norm]
      exact (hN m hm n hn _ ⟨le_max_right _ _, le_rfl⟩).trans_lt (by linarith)⟩
  choose L hL using ex
  have contr (t x) : ‖L t x‖ ≤ ‖x‖ := le_of_tendsto (hL t x).norm
    (Eventually.of_forall fun lam => (Z lam).contr (le_max_right _ _) x)
  let T (t : ℝ) : X →L[𝕜] X := LinearMap.mkContinuous
    { toFun := L t
      map_add' := fun x y => tendsto_nhds_unique (hL t (x + y))
        (((hL t x).add (hL t y)).congr fun lam => (map_add _ _ _).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hL t (c • x))
        (((hL t x).const_smul c).congr fun lam => (map_smul _ _ _).symm) }
    1 fun x => by simpa using contr t x
  have hT {t : ℝ} (ht : 0 ≤ t) (x : X) :
      Tendsto (fun lam => (Z lam).T t x) atTop (𝓝 (T t x)) := by
    have := hL t x; rwa [max_eq_left ht] at this
  have unif (x : X) (b ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ lam ≥ N,
      ∀ t ∈ Icc 0 b, ‖(Z lam).T t x - T t x‖ ≤ ε := by
    obtain ⟨N, hN⟩ := cau x b ε hε
    refine ⟨N, fun lam hl t ht => le_of_tendsto (tendsto_const_nhds.sub (hT ht.1 x)).norm ?_⟩
    filter_upwards [eventually_ge_atTop N] with mu hm using hN lam hl mu hm t ht
  refine ⟨⟨T, ?_, ?_, fun {t} _ x => contr t x, ?_⟩, unif⟩
  · refine ContinuousLinearMap.ext fun x => tendsto_nhds_unique (hT le_rfl x) ?_
    simp [T_zero]
  · intro s t hs ht x
    refine tendsto_nhds_unique (hT (add_nonneg hs ht) x) ?_
    have h1 := hT hs (T t x)
    have h2 : Tendsto (fun lam => (Z lam).T s ((Z lam).T t x - T t x)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun lam => (Z lam).contr hs _)
        (by simpa using ((hT ht x).sub_const (T t x)).norm)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun lam => ?_
    rw [(Z lam).add hs ht, map_sub]; abel
  · intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := unif x 1 (ε / 2) (by positivity)
    have := Metric.tendsto_nhds.1 ((Z N).cont x) (ε / 2) (by positivity)
    filter_upwards [this, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t h1 ht
    have h2 := hN N le_rfl t ⟨ht.1.le, ht.2.le⟩
    rw [← dist_eq_norm, dist_comm] at h2
    linarith [dist_triangle (T t x) ((Z N).T t x) x]

section
variable {A : X →ₗ.[𝕜] X} {R : ℝ → X →L[𝕜] X}
  (dense : Dense (A.domain : Set X)) (hR : ∀ lam : ℝ, 0 < lam → IsResolvent A lam (R lam))
  (nR : ∀ lam : ℝ, 0 < lam → ‖R lam‖ ≤ 1 / lam)

lemma one_max (lam : ℝ) : 0 < max lam 1 := lt_of_lt_of_le one_pos (le_max_right _ _)

/-- `e^{t A_lam}`, for `lam ≥ 1`; smaller `lam` are replaced by `1`. -/
def Z (nR : ∀ lam : ℝ, 0 < lam → ‖R lam‖ ≤ 1 / lam) (lam : ℝ) : ContractionSemigroup 𝕜 X :=
  expSemigroup (Y R (max lam 1)) (norm_E_Y nR (one_max lam))

include dense hR nR in
lemma tendsto_Z (x : A.domain) :
    Tendsto (fun lam : ℝ => Y R (max lam 1) x) atTop (𝓝 (A x)) :=
  (tendsto_Y dense hR nR x).comp (tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id)

include dense hR in
/-- `‖e^{t A_lam} x - e^{t A_mu} x‖ ≤ t ‖A_lam x - A_mu x‖`, and then density of `D(A)`. -/
lemma cauchy (x : X) (b ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ lam ≥ N, ∀ mu ≥ N, ∀ t ∈ Icc 0 b,
    ‖(Z nR lam).T t x - (Z nR mu).T t x‖ ≤ ε := by
  obtain ⟨z, hz, hxz⟩ := dense.exists_dist_lt x (by positivity : 0 < ε / 3)
  rw [dist_eq_norm] at hxz
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tendsto_Z dense hR nR ⟨z, hz⟩).cauchySeq
    (ε / (3 * (|b| + 1))) (by positivity)
  refine ⟨N, fun lam hl mu hm t ht => ?_⟩
  have h1 : ‖(Z nR lam).T t z - (Z nR mu).T t z‖ ≤ ε / 3 := by
    refine (compare (hasGen_exp _ _ z) (y := Y R (max mu 1) z) (fun s hs => ?_) ht.1).trans ?_
    · have := hasGen_exp (Y R (max mu 1)) (norm_E_Y nR (one_max mu)) ((Z nR lam).T s z)
      have c := E_comm (Y_commute hR (one_max lam) (one_max mu)) s
      have e : Y R (max mu 1) ((Z nR lam).T s z) = (Z nR lam).T s (Y R (max mu 1) z) :=
        congrArg (fun B : X →L[𝕜] X => B z) c.eq
      rwa [e] at this
    · have := (hN lam hl mu hm).le
      rw [dist_eq_norm] at this
      calc _ ≤ (|b| + 1) * (ε / (3 * (|b| + 1))) := by
            gcongr
            · exact ht.2.trans ((le_abs_self b).trans (by linarith))
        _ = ε / 3 := by field_simp
  have h2 (nu) : ‖(Z nR nu).T t (x - z)‖ ≤ ε / 3 := ((Z nR nu).contr ht.1 _).trans hxz.le
  calc _ = ‖(Z nR lam).T t (x - z) + ((Z nR lam).T t z - (Z nR mu).T t z)
          - (Z nR mu).T t (x - z)‖ := by rw [map_sub, map_sub]; congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ε := by linarith [h2 lam, h2 mu]

/-! ### Step 3: the generator -/

include dense hR in
lemma limit_generator {S : ContractionSemigroup 𝕜 X}
    (hS : ∀ (x : X) (b ε : ℝ), 0 < ε → ∃ N, ∀ lam ≥ N,
      ∀ t ∈ Icc 0 b, ‖(Z nR lam).T t x - S.T t x‖ ≤ ε) (x : A.domain) : HasGen S x (A x) := by
  refine hasGen_of_integ fun t ht => ?_
  have h1 : Tendsto (fun lam => (Z nR lam).T t x - x) atTop (𝓝 (S.T t x - x)) := by
    refine Tendsto.sub_const (Metric.tendsto_atTop.2 fun ε hε => ?_) _
    obtain ⟨N, hN⟩ := hS x t (ε / 2) (by positivity)
    exact ⟨N, fun lam hl => by
      rw [dist_eq_norm]; exact (hN lam hl t ⟨ht, le_rfl⟩).trans_lt (by linarith)⟩
  refine tendsto_nhds_unique h1 ?_
  have h2 : Tendsto (fun lam => integ (Z nR lam) t (A x)) atTop (𝓝 (integ S t (A x))) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hS (A x) t (ε / (2 * (t + 1))) (by positivity)
    refine ⟨N, fun lam hl => ?_⟩
    rw [dist_eq_norm, integ_apply, integ_apply, ← intervalIntegral.integral_sub
      ((orb_continuous _ _).intervalIntegrable _ _) ((orb_continuous _ _).intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := ε / (2 * (t + 1))) (f := fun s => orb (Z nR lam) (A x) s - orb S (A x) s)
      fun s hs => by
        rw [uIoc_of_le ht] at hs
        rw [orb_of_nonneg _ hs.1.le, orb_of_nonneg _ hs.1.le]
        exact hN lam hl s ⟨hs.1.le, hs.2⟩
    refine this.trans_lt ?_
    rw [sub_zero, abs_of_nonneg ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 : Tendsto (fun lam => integ (Z nR lam) t (Y R (max lam 1) x - A x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun lam => norm_integ_le _ ht _) ?_
    simpa using (((tendsto_Z dense hR nR x).sub_const (A x)).norm).const_mul t
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine h4.congr fun lam => ?_
  have h5 : (Z nR lam).T t x - x = integ (Z nR lam) t (Y R (max lam 1) x) :=
    sub_eq_integ (hasGen_exp _ _ _) ht
  rw [map_sub, h5]; abel
end

/-- A generator that extends `A` is `A`, if `1 - A` is surjective. -/
lemma generator_eq {A : X →ₗ.[𝕜] X} {S : ContractionSemigroup 𝕜 X}
    (h : ∀ x : A.domain, HasGen S x (A x))
    (surj : Function.Surjective fun x : A.domain => (1 : ℝ) • (x : X) - A x) :
    generator S = A := by
  refine LinearPMap.eq_of_eq_graph (SetLike.ext fun p => ?_)
  obtain ⟨x, y⟩ := p
  rw [mem_graph, LinearPMap.mem_graph_iff]
  constructor
  · intro hx
    obtain ⟨x', hx'⟩ := surj ((1 : ℝ) • x - y)
    have k := h x'
    have := (isResolvent S one_pos).bijective.1
      (a₁ := ⟨x', ⟨_, k⟩⟩) (a₂ := ⟨x, ⟨_, hx⟩⟩) (by
        simp only
        rw [(generator_spec S ⟨x', ⟨_, k⟩⟩).unique k, (generator_spec S ⟨x, ⟨_, hx⟩⟩).unique hx]
        exact hx')
    have e : (x' : X) = x := congrArg Subtype.val this
    exact ⟨x', e, k.unique (by rw [e]; exact hx)⟩
  · rintro ⟨z, rfl, rfl⟩; exact h z

/-- `ana.semigroups.hille-yosida.proof`. A closed densely defined operator all of whose
`lam - A`, `lam > 0`, have an inverse of norm at most `1 / lam` generates exactly one contraction
semigroup; conversely every generator has these properties. -/
theorem hille_yosida (A : X →ₗ.[𝕜] X) :
    (Dense (A.domain : Set X) → ClosedOp A →
      (∀ lam : ℝ, 0 < lam → ∃ R : X →L[𝕜] X, IsResolvent A lam R ∧ ‖R‖ ≤ 1 / lam) →
      ∃ S : ContractionSemigroup 𝕜 X, generator S = A ∧
        ∀ S' : ContractionSemigroup 𝕜 X, generator S' = A →
          ∀ t : ℝ, 0 ≤ t → S'.T t = S.T t) ∧
    ∀ S : ContractionSemigroup 𝕜 X, generator S = A →
      Dense (A.domain : Set X) ∧ ClosedOp A ∧
        ∀ lam : ℝ, 0 < lam → ∃ R : X →L[𝕜] X, IsResolvent A lam R ∧ ‖R‖ ≤ 1 / lam := by
  constructor
  · intro dense _ res
    choose! R h using res
    have hR lam hl := (h lam hl).1
    have nR lam hl := (h lam hl).2
    obtain ⟨S, hS⟩ := limit_semigroup (Z nR) (cauchy dense hR nR)
    have e := generator_eq (limit_generator dense hR nR hS) (hR 1 one_pos).bijective.2
    exact ⟨S, e, fun S' h' t ht => unique (h'.trans e.symm) ht⟩
  · rintro S rfl
    exact ⟨domain_dense S, generator_closed S,
      fun lam hl => ⟨resolvent S lam hl, isResolvent S hl, norm_resolvent S hl⟩⟩

end Arche.Lessons.OperatorSemigroups.HilleYosida
