import Mathlib
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import Arche.Lessons.ModularForms.Generators

open UpperHalfPlane ModularGroup MeasureTheory Filter Set ModularForm
open scoped MatrixGroups Modular Topology ComplexConjugate ENNReal
noncomputable section
namespace Arche.Lessons.ModularForms.Petersson

variable {k : ℤ}

/-! Step 1: the bounded function. -/

/-- The factor of automorphy. -/
lemma autom (f : CuspForm 𝒮ℒ k) (g : SL(2, ℤ)) (z : ℍ) :
    f (g • z) = denom g z ^ k * f z :=
  SlashInvariantForm.slash_action_eqn'' f (MonoidHom.mem_range.mpr ⟨g, rfl⟩) z

/-- The function `y^{k/2}|f(z)|`. -/
def φ (f : CuspForm 𝒮ℒ k) (z : ℍ) : ℝ := z.im ^ ((k : ℝ)/2) * ‖f z‖

lemma φ_nonneg (f : CuspForm 𝒮ℒ k) (z : ℍ) : 0 ≤ φ f z :=
  mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (norm_nonneg _)

lemma φ_invariant (f : CuspForm 𝒮ℒ k) (g : SL(2, ℤ)) (z : ℍ) : φ f (g • z) = φ f z := by
  have hd : 0 < ‖denom g z‖ := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hr : (‖denom g z‖ ^ 2) ^ ((k : ℝ)/2) = ‖denom g z‖ ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_intCast]
    congr 1; push_cast; ring
  unfold φ
  rw [autom, ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq,
    Real.div_rpow z.im_pos.le (sq_nonneg _), hr, norm_mul, norm_zpow]
  field_simp

/-- On the region `𝒟` we have `f = q·u(q)` with `u` bounded, so `φ` is bounded there. -/
lemma φ_bound_region (f : CuspForm 𝒮ℒ k) : ∃ C, ∀ z ∈ 𝒟, φ f z ≤ C := by
  let F := cuspFunction 1 f
  let u := dslope F 0
  have F0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero f one_pos one_mem_strictPeriods_SL
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL
      (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hu : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).mpr hF
  let r := Real.exp (-Real.pi * √3)
  have p0 := Real.pi_pos
  have r0 : 0 < √3 := by positivity
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hu.continuousOn.mono (Metric.closedBall_subset_ball hr))
  -- the elementary bound for `y^{k/2}e^{-2πy}`
  let e := fun y : ℝ => y ^ ((k : ℝ)/2) * Real.exp (-(2*Real.pi) * y)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ (by positivity)
  obtain ⟨Y, hY⟩ := (he.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
  have s3 : 0 < √3/2 := by positivity
  have hc : ContinuousOn e (Icc (√3/2) Y) := by
    refine ContinuousOn.mul (fun y hy => ?_) (by fun_prop)
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (s3.trans_le hy.1).ne')).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC 0 (Metric.mem_closedBall_self (Real.exp_nonneg _)))
  refine ⟨max B 1 * C, fun z hz => ?_⟩
  have y3 : √3/2 ≤ z.im := by
    have h := three_le_four_mul_im_sq_of_mem_fd hz
    have : √3 ≤ 2 * z.im := (Real.sqrt_le_left (by have := z.im_pos; positivity)).mpr
      (by nlinarith)
    linarith
  have qn : ‖Function.Periodic.qParam 1 z‖ = Real.exp (-(2*Real.pi) * z.im) := by
    rw [Function.Periodic.norm_qParam]; simp
  have qr : Function.Periodic.qParam 1 z ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, qn]
    exact Real.exp_le_exp.mpr (by have := Real.pi_pos; nlinarith)
  have fq : ‖f z‖ = Real.exp (-(2*Real.pi) * z.im) * ‖u (Function.Periodic.qParam 1 z)‖ := by
    rw [← qn, ← norm_mul]
    congr 1
    have h := sub_smul_dslope F 0 (Function.Periodic.qParam 1 z)
    rw [F0, sub_zero, sub_zero, smul_eq_mul] at h
    rw [show u _ = dslope F 0 _ from rfl, h]
    exact (SlashInvariantFormClass.eq_cuspFunction f z one_mem_strictPeriods_SL one_ne_zero).symm
  have eb : e z.im ≤ max B 1 := by
    rcases le_total z.im Y with h | h
    · exact ((le_abs_self _).trans (hB _ ⟨y3, h⟩)).trans (le_max_left _ _)
    · exact (hY _ h).le.trans (le_max_right _ _)
  calc φ f z = e z.im * ‖u (Function.Periodic.qParam 1 z)‖ := by
        unfold φ; rw [fq, ← mul_assoc]
    _ ≤ max B 1 * C := mul_le_mul eb (hC _ qr) (norm_nonneg _) (zero_le_one.trans (le_max_right _ _))

/-- Step 1. Every orbit meets `𝒟`, so `φ` is bounded on the half-plane. -/
lemma φ_bound (f : CuspForm 𝒮ℒ k) : ∃ C, ∀ z, φ f z ≤ C := by
  obtain ⟨C, hC⟩ := φ_bound_region f
  refine ⟨C, fun z => ?_⟩
  obtain ⟨g, -, hg⟩ := Generators.reduce z
  exact φ_invariant f g z ▸ hC _ hg

/-! Step 2: the size of the coefficients. -/

/-- The coefficient of `q^n`. -/
def a (f : CuspForm 𝒮ℒ k) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

lemma coefficient_bound (f : CuspForm 𝒮ℒ k) {C : ℝ} (hC : ∀ z, φ f z ≤ C) (n : ℕ) (hn : 1 ≤ n) :
    ‖a f n‖ ≤ Real.exp (2*Real.pi) * C * (n : ℝ) ^ ((k : ℝ)/2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key {y : ℝ} (hy : 0 < y) :
      ‖a f n‖ ≤ C * y ^ (-((k : ℝ)/2)) * Real.exp (2*Real.pi*n*y) := by
    unfold a
    rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral f one_pos
      one_mem_strictPeriods_SL n hy, Complex.ofReal_one, one_div_one, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := C * y ^ (-((k : ℝ)/2)) * Real.exp (2*Real.pi*n*y)) fun x _ => ?_).trans (by simp)
    have h := hC ⟨x + y * Complex.I, by simpa using hy⟩
    have im : (⟨x + y * Complex.I, by simpa using hy⟩ : ℍ).im = y := by
      simp [← UpperHalfPlane.coe_im]
    unfold φ at h
    rw [im] at h
    have q : ‖1 / Function.Periodic.qParam 1 (x + y * Complex.I) ^ n‖ =
        Real.exp (2*Real.pi*n*y) := by
      rw [norm_div, norm_one, norm_pow, Function.Periodic.norm_qParam, ← Real.exp_natCast_mul,
        one_div, ← Real.exp_neg]
      congr 1; simp; ring
    rw [norm_mul, q, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy _), mul_comm]
    exact h
  have h := key (inv_pos.mpr n0)
  rw [Real.inv_rpow n0.le, Real.rpow_neg n0.le, inv_inv, mul_assoc (2*Real.pi),
    mul_inv_cancel₀ n0.ne', mul_one] at h
  linarith

/-! Step 3: domains. -/

/-- The orbit of a point under a subgroup of `SL₂(ℤ)`. -/
def orb (H : Subgroup SL(2, ℤ)) (z : ℍ) : Set ℍ := {w | ∃ g ∈ H, g • z = w}

/-- A domain: a Borel set with exactly one point of each orbit. -/
def Domain (H : Subgroup SL(2, ℤ)) (D : Set ℍ) : Prop :=
  MeasurableSet D ∧ ∀ z, ∃! w, w ∈ D ∧ w ∈ orb H z

lemma Domain.eq {H : Subgroup SL(2, ℤ)} {D : Set ℍ} (h : Domain H D) {z : ℍ} (hz : z ∈ D)
    {g : SL(2, ℤ)} (hg : g ∈ H) (hw : g • z ∈ D) : g • z = z :=
  (h.2 z).unique ⟨hw, g, hg, rfl⟩ ⟨hz, 1, H.one_mem, one_smul _ _⟩

/-- The motions preserve the area. -/
lemma motion (g : SL(2, ℤ)) : MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) (volume : Measure ℍ)

lemma motion_emb (g : SL(2, ℤ)) : MeasurableEmbedding (fun z : ℍ => g • z) :=
  measurableEmbedding_const_smul (g : GL (Fin 2) ℝ)

instance : Countable SL(2, ℤ) := Subtype.countable (α := Fin 2 → Fin 2 → ℤ)

/-- The lexicographic order on the pairs `(x, y)`. -/
def key (z : ℍ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

lemma key_inj {z w : ℍ} (h : key z = key w) : z = w := by
  have := toLex.injective h
  exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst this) (congrArg Prod.snd this))

lemma key_measurable (g : SL(2, ℤ)) : MeasurableSet {z : ℍ | key z ≤ key (g • z)} := by
  have r : Measurable fun z : ℍ => (g • z).re := UpperHalfPlane.continuous_re.measurable.comp
    (motion g).measurable
  have i : Measurable fun z : ℍ => (g • z).im := UpperHalfPlane.continuous_im.measurable.comp
    (motion g).measurable
  simp only [key, Prod.Lex.toLex_le_toLex]
  exact (measurableSet_lt UpperHalfPlane.continuous_re.measurable r).union
    ((measurableSet_eq_fun UpperHalfPlane.continuous_re.measurable r).inter
      (measurableSet_le UpperHalfPlane.continuous_im.measurable i))

/-- The points of `E` that are smallest in their orbit. -/
def least (H : Subgroup SL(2, ℤ)) (E : Set ℍ) : Set ℍ :=
  {z | z ∈ E ∧ ∀ g : H, (g : SL(2, ℤ)) • z ∈ E → key z ≤ key ((g : SL(2, ℤ)) • z)}

/-- If every orbit meets `E` in finitely many points and in at least one, then the smallest
points form a domain. -/
lemma select (H : Subgroup SL(2, ℤ)) {E : Set ℍ} (hE : MeasurableSet E)
    (fin : ∀ z, (E ∩ orb H z).Finite) (ne : ∀ z, (E ∩ orb H z).Nonempty) :
    Domain H (least H E) := by
  constructor
  · have : least H E = E ∩ ⋂ g : H, ((fun z : ℍ => (g : SL(2, ℤ)) • z) ⁻¹' E)ᶜ ∪
        {z | key z ≤ key ((g : SL(2, ℤ)) • z)} := by
      ext z; simp only [least, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        mem_preimage, imp_iff_not_or]
    rw [this]
    exact hE.inter (.iInter fun g => (((motion _).measurable hE).compl).union (key_measurable _))
  intro z
  obtain ⟨w, ⟨hw, g, hg, rfl⟩, min⟩ := exists_min_image _ key (fin z) (ne z)
  refine ⟨g • z, ⟨⟨hw, fun h hh => min _ ⟨hh, h * g, H.mul_mem h.2 hg, mul_smul _ _ _⟩⟩,
    g, hg, rfl⟩, ?_⟩
  rintro _ ⟨⟨hv, low⟩, h, hh, rfl⟩
  refine key_inj (le_antisymm ?_ (min _ ⟨hv, h, hh, rfl⟩))
  have e : (g * h⁻¹) • h • z = g • z := by rw [smul_smul, inv_mul_cancel_right]
  have := low ⟨g * h⁻¹, H.mul_mem hg (H.inv_mem hh)⟩
  simp only [e] at this
  exact this hw

/-- If `z` and `γz` lie in the interior of `𝒟`, then `γ` is `±I`: it fixes every point. -/
lemma interior_fixed {g : SL(2, ℤ)} {z : ℍ} (hz : z ∈ 𝒟ᵒ) (hg : g • z ∈ 𝒟ᵒ) :
    ∀ w : ℍ, g • w = w := by
  -- the case in which the imaginary part does not decrease
  have main {g : SL(2, ℤ)} {z : ℍ} (hz : z ∈ 𝒟ᵒ) (hg : g • z ∈ 𝒟ᵒ)
      (up : z.im ≤ (g • z).im) : ∀ w : ℍ, g • w = w := by
    have hd : Complex.normSq (denom g z) ≤ 1 := by
      rw [ModularGroup.im_smul_eq_div_normSq, le_div_iff₀ (normSq_denom_pos g z.im_ne_zero)] at up
      nlinarith [z.im_pos]
    obtain ⟨h1, h2⟩ := hz
    have expand : Complex.normSq (denom g z) = (g 1 0 : ℝ)^2 * Complex.normSq (z : ℂ) +
        2 * (g 1 0 : ℝ) * (g 1 1) * z.re + (g 1 1 : ℝ)^2 := by
      rw [ModularGroup.denom_apply]; simp [Complex.normSq_apply]; ring
    have hc : g 1 0 = 0 := by
      by_contra hc
      have c1 : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      have c2 : 0 < (g 1 0 : ℝ)^2 := by positivity
      by_cases h : g 1 1 = 0
      · rw [expand, h] at hd
        have := sq_abs (g 1 0 : ℝ)
        push_cast at hd
        nlinarith
      · have d1 : (1 : ℝ) ≤ |(g 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
        have cross : -(|(g 1 0 : ℝ)| * |(g 1 1 : ℝ)|) ≤ 2 * (g 1 0 : ℝ) * (g 1 1) * z.re := by
          have : |2 * (g 1 0 : ℝ) * (g 1 1) * z.re| ≤ |(g 1 0 : ℝ)| * |(g 1 1 : ℝ)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_two]
            nlinarith [mul_nonneg (abs_nonneg (g 1 0 : ℝ)) (abs_nonneg (g 1 1 : ℝ))]
          exact (abs_le.mp this).1
        rw [expand] at hd
        nlinarith [sq_abs (g 1 0 : ℝ), sq_abs (g 1 1 : ℝ), sq_nonneg (|(g 1 0 : ℝ)| - |(g 1 1 : ℝ)|),
          mul_le_mul c1 d1 zero_le_one (abs_nonneg _)]
    obtain ⟨n, hn⟩ := exists_eq_T_zpow_of_c_eq_zero hc
    have hre : (g • z).re = z.re + n := by rw [hn, re_T_zpow_smul]
    have n0 : n = 0 := by
      have h3 := abs_lt.mp h2
      have h4 := abs_lt.mp hg.2
      rw [hre] at h4
      have a1 : (n : ℝ) < 1 := by linarith
      have a2 : (-1 : ℝ) < n := by linarith
      have : n < 1 := by exact_mod_cast a1
      have : -1 < n := by exact_mod_cast a2
      omega
    intro w; rw [hn, n0, zpow_zero, one_smul]
  rcases le_total z.im (g • z).im with h | h
  · exact main hz hg h
  · have := main (g := g⁻¹) (z := g • z) hg (by rwa [inv_smul_smul]) (by rwa [inv_smul_smul])
    intro w; rw [← inv_smul_eq_iff.mp (this w)]

/-- The same if only `γz ∈ 𝒟`: move `z` a little, as `𝒟` is the closure of its interior. -/
lemma interior_fixed' {g : SL(2, ℤ)} {z : ℍ} (hz : z ∈ 𝒟ᵒ) (hg : g • z ∈ 𝒟) :
    ∀ w : ℍ, g • w = w := by
  have cont : Continuous fun w : ℍ => g⁻¹ • w :=
    continuous_const_smul ((g⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)
  rw [fd_eq_closure_fdo] at hg
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.mp hg _ (isOpen_fdo.preimage cont)
    (show g⁻¹ • g • z ∈ 𝒟ᵒ by rwa [inv_smul_smul])
  exact interior_fixed (z := g⁻¹ • w) hw (by rwa [smul_inv_smul])

/-- An orbit has finitely many points in `𝒟`. -/
lemma finite_orbit (z : ℍ) : (𝒟 ∩ orb ⊤ z).Finite := by
  have rows : {p : Fin 2 → ℤ | Complex.normSq ((p 0 : ℂ) * z + p 1) ≤ 2 * z.im}.Finite := by
    have := (tendsto_normSq_coprime_pair z).eventually (eventually_gt_atTop (2 * z.im))
    simpa [Filter.eventually_cofinite] using this
  refine (rows.biUnion (t := fun p => {w | w ∈ 𝒟 ∧ ∃ g : SL(2, ℤ), g 1 = p ∧ g • z = w})
    fun p _ => ?_).subset ?_
  · -- a pair determines `γz` up to a translation
    rcases eq_empty_or_nonempty {w | w ∈ 𝒟 ∧ ∃ g : SL(2, ℤ), g 1 = p ∧ g • z = w} with h | h
    · rw [h]; exact finite_empty
    obtain ⟨w, hw, g, hp, rfl⟩ := h
    refine ((finite_Icc (-1 : ℤ) 1).image fun n => T ^ n • g • z).subset ?_
    rintro _ ⟨hv, h, hq, rfl⟩
    have c0 : (h * g⁻¹) 1 0 = 0 := by
      have e0 := congrFun (hq.trans hp.symm) 0
      have e1 := congrFun (hq.trans hp.symm) 1
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two, e0, e1]
      ring
    obtain ⟨n, hn⟩ := exists_eq_T_zpow_of_c_eq_zero c0
    have e : h • z = T ^ n • g • z := by rw [← hn, smul_smul, inv_mul_cancel_right]
    refine ⟨n, ?_, e.symm⟩
    have b1 := abs_le.mp hw.2
    have b2 := abs_le.mp hv.2
    rw [e, re_T_zpow_smul] at b2
    have a1 : (n : ℝ) ≤ 1 := by linarith
    have a2 : (-1 : ℝ) ≤ n := by linarith
    exact ⟨by exact_mod_cast a2, by exact_mod_cast a1⟩
  · rintro _ ⟨hw, g, -, rfl⟩
    refine mem_biUnion (x := g 1) ?_ ⟨hw, g, rfl, rfl⟩
    have h := three_le_four_mul_im_sq_of_mem_fd hw
    have h' : 1/2 ≤ (g • z).im := by nlinarith [(g • z).im_pos]
    rw [ModularGroup.im_smul_eq_div_normSq, le_div_iff₀ (normSq_denom_pos g z.im_ne_zero),
      ModularGroup.denom_apply] at h'
    simp only [mem_ofPred_eq]
    linarith

/-- The domain of Step 3 for the whole group. -/
def D₀ : Set ℍ := least ⊤ 𝒟

lemma D₀_domain : Domain ⊤ D₀ := by
  refine select ⊤ isClosed_fd.measurableSet finite_orbit fun z => ?_
  obtain ⟨g, -, hg⟩ := Generators.reduce z
  exact ⟨g • z, hg, g, trivial, rfl⟩

lemma D₀_sub : D₀ ⊆ 𝒟 := fun _ h => h.1

lemma sub_D₀ : 𝒟ᵒ ⊆ D₀ := fun z hz =>
  ⟨fdo_subset_fd hz, fun _ hg => (congrArg key (interior_fixed' hz hg z)).ge⟩

/-- The border of `𝒟` lies on two lines and a circle, so it has area `0`. -/
lemma border : volume (𝒟 \ 𝒟ᵒ) = 0 := by
  refine measure_mono_null (t := UpperHalfPlane.coe ⁻¹'
    (Metric.sphere 0 1 ∪ ({z | z.re = 1/2} ∪ {z | z.re = -(1/2)}))) ?_
    (volume_preimage_coe_null (measure_union_null (Measure.addHaar_sphere _ _ _)
      (measure_union_null (Complex.volume_setOf_re_eq _) (Complex.volume_setOf_re_eq _))))
  rintro z ⟨⟨h1, h2⟩, h3⟩
  by_cases h : Complex.normSq (z : ℂ) = 1
  · left
    rw [Complex.normSq_eq_norm_sq] at h
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (z : ℂ)]
  · right
    have : |z.re| = 1/2 := le_antisymm h2 (not_lt.mp fun h4 => h3 ⟨lt_of_le_of_ne h1 (Ne.symm h), h4⟩)
    exact eq_or_eq_neg_of_abs_eq this

lemma D₀_ae : D₀ =ᵐ[volume] 𝒟 := by
  refine (ae_eq_set).mpr ⟨?_, measure_mono_null (sdiff_subset_sdiff_right sub_D₀) border⟩
  rw [sdiff_eq_empty.mpr D₀_sub, measure_empty]

/-- The area of `𝒟` is at most `2/√3`. -/
lemma area : volume 𝒟 ≤ ENNReal.ofReal (2/√3) := by
  have s3 : 0 < √3 := by positivity
  have strip {A : ℝ} (hA : 0 < A) (h : A < √3/2) : volume 𝒟 ≤ ENNReal.ofReal A⁻¹ := by
    have e := volume_setOf_re_mem_and_lt_im (Icc (-(1/2)) (1/2)) hA
    rw [Real.volume_Icc, show (1/2 : ℝ) - -(1/2) = 1 by norm_num, ENNReal.ofReal_one, one_mul] at e
    rw [← e]
    refine measure_mono fun z hz => ⟨abs_le.mp hz.2, h.trans_le ?_⟩
    have := (Real.sqrt_le_left (x := 3) (y := 2*z.im) (by have := z.im_pos; positivity)).mpr
      (by nlinarith [three_le_four_mul_im_sq_of_mem_fd hz])
    linarith
  have lim : Tendsto (fun A : ℝ => ENNReal.ofReal A⁻¹) (𝓝[<] (√3/2)) (𝓝 (ENNReal.ofReal (2/√3))) := by
    have : ContinuousAt (fun A : ℝ => ENNReal.ofReal A⁻¹) (√3/2) :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ (by positivity))
    have h := this.tendsto
    rw [inv_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT (show 0 < √3/2 by positivity)] with A hA
  exact strip hA.1 hA.2

lemma D₀_area : volume D₀ < ∞ :=
  (measure_mono D₀_sub).trans_lt (area.trans_lt ENNReal.ofReal_lt_top)

/-- A subgroup of finite index has a domain of finite area. -/
lemma exists_domain (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    ∃ D, Domain H D ∧ volume D < ∞ := by
  -- representatives with `Γ = ⋃ H r_q`
  let r := fun q : SL(2, ℤ) ⧸ H => (q.out : SL(2, ℤ))⁻¹
  have hr (g : SL(2, ℤ)) : ∃ h ∈ H, ∃ q, g = h * r q := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    exact ⟨h, h.2, _, by simp only [r]; rw [hh]; group⟩
  let E := ⋃ q, (fun z : ℍ => r q • z) '' D₀
  have mE : MeasurableSet E := .iUnion fun q => (motion_emb _).measurableSet_image' D₀_domain.1
  have dom := select H mE (fun z => ?_) (fun z => ?_)
  · refine ⟨_, dom, (measure_mono (show least H E ⊆ E from fun z hz => hz.1)).trans_lt
      ((measure_iUnion_le _).trans_lt ?_)⟩
    have same : ∀ q, volume ((fun z : ℍ => r q • z) '' D₀) = volume D₀ := fun q => by
      rw [← (motion (r q)).measure_preimage_emb (motion_emb _),
        preimage_image_eq _ (motion_emb _).injective]
    have fint := Fintype.ofFinite (SL(2, ℤ) ⧸ H)
    simp only [same, tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) D₀_area
  · obtain ⟨w, -, u⟩ := D₀_domain.2 z
    refine (finite_range fun q => r q • w).subset ?_
    rintro _ ⟨hE, g, -, rfl⟩
    obtain ⟨q, v, hv, e⟩ := mem_iUnion.mp hE
    refine ⟨q, ?_⟩
    rw [← u v ⟨hv, (r q)⁻¹ * g, trivial, by rw [mul_smul]; exact inv_smul_eq_iff.mpr e.symm⟩]
    exact e
  · obtain ⟨w, ⟨hw, g, -, rfl⟩, -⟩ := D₀_domain.2 z
    obtain ⟨h, hh, q, e⟩ := hr g⁻¹
    refine ⟨r q • g • z, mem_iUnion.mpr ⟨q, _, hw, rfl⟩, h⁻¹, H.inv_mem hh, ?_⟩
    rw [smul_smul, inv_smul_eq_iff, smul_smul, ← mul_assoc, ← e, inv_mul_cancel, one_smul]

/-! Step 4: independence of the domain. -/

/-- Cut `D₁` into the pieces `A_j`, on which `δ_j` is the first map into `D₂`. -/
lemma pieces {H : Subgroup SL(2, ℤ)} {D₁ D₂ : Set ℍ} (h₁ : Domain H D₁) (h₂ : Domain H D₂) :
    ∃ (δ : ℕ → SL(2, ℤ)) (A : ℕ → Set ℍ), (∀ j, δ j ∈ H) ∧ (∀ j, MeasurableSet (A j)) ∧
      Pairwise (Function.onFun Disjoint A) ∧ ⋃ j, A j = D₁ ∧
      Pairwise (Function.onFun Disjoint fun j => (fun z : ℍ => δ j • z) '' A j) ∧
      ⋃ j, (fun z : ℍ => δ j • z) '' A j = D₂ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat H
  let δ := fun j => (e j : SL(2, ℤ))
  let A := fun j => {z | z ∈ D₁ ∧ δ j • z ∈ D₂ ∧ ∀ i < j, δ i • z ∉ D₂}
  have disj : ∀ i j z, z ∈ A i → z ∈ A j → i = j := fun i j z hi hj =>
    le_antisymm (not_lt.mp fun h => hi.2.2 j h hj.2.1) (not_lt.mp fun h => hj.2.2 i h hi.2.1)
  have first {z : ℍ} (hz : z ∈ D₁) : ∃ j, z ∈ A j := by
    obtain ⟨w, ⟨hw, g, hg, rfl⟩, -⟩ := h₂.2 z
    have ex : ∃ j, δ j • z ∈ D₂ := by
      obtain ⟨j, hj⟩ := he ⟨g, hg⟩
      exact ⟨j, by simpa only [δ, hj] using hw⟩
    exact ⟨Nat.find ex, hz, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  refine ⟨δ, A, fun j => (e j).2, fun j => ?_, fun i j ne => ?_, ?_, fun i j ne => ?_, ?_⟩
  · have : A j = D₁ ∩ ((fun z : ℍ => δ j • z) ⁻¹' D₂ ∩
        ⋂ i ∈ Iio j, ((fun z : ℍ => δ i • z) ⁻¹' D₂)ᶜ) := by
      ext z
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_compl_iff, mem_Iio]
    rw [this]
    exact h₁.1.inter (((motion _).measurable h₂.1).inter
      (.biInter (to_countable _) fun i _ => ((motion _).measurable h₂.1).compl))
  · exact disjoint_left.mpr fun z hi hj => ne (disj i j z hi hj)
  · ext z
    rw [mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ => hj.1, first⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e'⟩
    -- two points of `D₁` in one orbit are equal
    have q : ((δ j)⁻¹ * δ i) • z = w := by rw [mul_smul]; exact inv_smul_eq_iff.mpr e'.symm
    have : w = z := q ▸ h₁.eq hz.1 (H.mul_mem (H.inv_mem (e j).2) (e i).2) (q ▸ hw.1)
    exact ne (disj i j z hz (this ▸ hw))
  · ext w
    rw [mem_iUnion]
    constructor
    · rintro ⟨j, z, hz, rfl⟩; exact hz.2.1
    · intro hw
      obtain ⟨z, ⟨hz, g, hg, rfl⟩, -⟩ := h₁.2 w
      obtain ⟨j, hj⟩ := first hz
      refine ⟨j, _, hj, ?_⟩
      have q : (δ j * g) • w = δ j • g • w := mul_smul _ _ _
      exact q.symm.trans (h₂.eq hw (H.mul_mem (e j).2 hg) (q ▸ hj.2.1))

/-- Step 4 for non-negative functions. -/
lemma independent_nonneg {H : Subgroup SL(2, ℤ)} {D₁ D₂ : Set ℍ} (h₁ : Domain H D₁)
    (h₂ : Domain H D₂) (h : ℍ → ℝ≥0∞) (hi : ∀ g ∈ H, ∀ z, h (g • z) = h z) :
    ∫⁻ z in D₁, h z = ∫⁻ z in D₂, h z := by
  obtain ⟨δ, A, hδ, mA, dA, uA, dB, uB⟩ := pieces h₁ h₂
  rw [← uA, ← uB, lintegral_iUnion mA dA,
    lintegral_iUnion (fun j => (motion_emb _).measurableSet_image' (mA j)) dB]
  refine tsum_congr fun j => ?_
  rw [← (motion (δ j)).setLIntegral_comp_emb (motion_emb _)]
  exact lintegral_congr fun z => (hi _ (hδ j) z).symm

/-- Every domain has finite area. -/
lemma finite_area {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {D : Set ℍ} (h : Domain H D) :
    volume D < ∞ := by
  obtain ⟨D', h', fin⟩ := exists_domain H
  have := independent_nonneg h h' (fun _ => 1) (fun _ _ _ => rfl)
  rw [setLIntegral_one, setLIntegral_one] at this
  rwa [this]

lemma bounded_integrable {D : Set ℍ} (fin : volume D < ∞) {h : ℍ → ℂ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ z, ‖h z‖ ≤ C) : IntegrableOn h D := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

/-- Step 4 for bounded functions. -/
lemma independent {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {D₁ D₂ : Set ℍ} (h₁ : Domain H D₁)
    (h₂ : Domain H D₂) {h : ℍ → ℂ} (hm : Measurable h) {C : ℝ} (hC : ∀ z, ‖h z‖ ≤ C)
    (hi : ∀ g ∈ H, ∀ z, h (g • z) = h z) :
    ∫ z in D₁, h z = ∫ z in D₂, h z := by
  have i₁ := bounded_integrable (finite_area h₁) hm hC
  have i₂ := bounded_integrable (finite_area h₂) hm hC
  obtain ⟨δ, A, hδ, mA, dA, uA, dB, uB⟩ := pieces h₁ h₂
  rw [← uA] at i₁ ⊢
  rw [← uB] at i₂ ⊢
  rw [integral_iUnion mA dA i₁,
    integral_iUnion (fun j => (motion_emb _).measurableSet_image' (mA j)) dB i₂]
  refine tsum_congr fun j => ?_
  rw [(motion (δ j)).setIntegral_image_emb (motion_emb _)]
  exact integral_congr_ae (ae_of_all _ fun z => (hi _ (hδ j) z).symm)

/-! Step 5: the inner product. -/

/-- The integrand `f(z) \overline{g(z)} y^k`. -/
def integrand (f g : CuspForm 𝒮ℒ k) (z : ℍ) : ℂ := f z * conj (g z) * (z.im : ℂ) ^ k

/-- The integral over a set `D`. -/
def pair (D : Set ℍ) (f g : CuspForm 𝒮ℒ k) : ℂ := ∫ z in D, integrand f g z

lemma cont (f : CuspForm 𝒮ℒ k) : Continuous f := f.holo'.continuous

lemma integrand_measurable (f g : CuspForm 𝒮ℒ k) : Measurable (integrand f g) := by
  have hf := cont f
  have hg := cont g
  unfold integrand
  exact (Continuous.mul (by fun_prop) ((Complex.continuous_ofReal.comp continuous_im).zpow₀ _
    fun z => Or.inl (by simpa using z.im_ne_zero))).measurable

lemma integrand_invariant (f g : CuspForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    integrand f g (γ • z) = integrand f g z := by
  have hd : denom γ z ≠ 0 := denom_ne_zero _ _
  have hd' : conj (denom γ z) ≠ 0 := (map_ne_zero _).mpr hd
  unfold integrand
  rw [autom, autom, ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div,
    ← Complex.mul_conj, map_mul, map_zpow₀, div_zpow, mul_zpow]
  field_simp

lemma integrand_norm (f g : CuspForm 𝒮ℒ k) (z : ℍ) : ‖integrand f g z‖ = φ f z * φ g z := by
  have h : z.im ^ ((k : ℝ)/2) * z.im ^ ((k : ℝ)/2) = z.im ^ k := by
    rw [← Real.rpow_add z.im_pos, add_halves, Real.rpow_intCast]
  unfold integrand φ
  rw [norm_mul, norm_mul, RCLike.norm_conj, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos z.im_pos, ← h]
  ring

lemma integrand_bound (f g : CuspForm 𝒮ℒ k) : ∃ C, ∀ z, ‖integrand f g z‖ ≤ C := by
  obtain ⟨A, hA⟩ := φ_bound f
  obtain ⟨B, hB⟩ := φ_bound g
  refine ⟨A * B, fun z => ?_⟩
  rw [integrand_norm]
  exact mul_le_mul (hA z) (hB z) (φ_nonneg g z) ((φ_nonneg f z).trans (hA z))

lemma integrand_integrable {D : Set ℍ} (h : volume D < ∞) (f g : CuspForm 𝒮ℒ k) :
    IntegrableOn (integrand f g) D := by
  obtain ⟨C, hC⟩ := integrand_bound f g
  exact bounded_integrable h (integrand_measurable f g) hC

lemma pair_region {D : Set ℍ} (h : Domain ⊤ D) (f g : CuspForm 𝒮ℒ k) :
    pair D f g = pair 𝒟 f g := by
  obtain ⟨C, hC⟩ := integrand_bound f g
  exact (independent h D₀_domain (integrand_measurable f g) hC
    (fun γ _ => integrand_invariant f g γ)).trans (setIntegral_congr_set D₀_ae)

lemma integrand_self (f : CuspForm 𝒮ℒ k) (z : ℍ) :
    integrand f f z = ((‖f z‖ ^ 2 * z.im ^ k : ℝ) : ℂ) := by
  unfold integrand
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

lemma pair_self (D : Set ℍ) (f : CuspForm 𝒮ℒ k) :
    pair D f f = ((∫ z in D, ‖f z‖ ^ 2 * z.im ^ k : ℝ) : ℂ) := by
  unfold pair
  simp_rw [integrand_self]
  exact integral_ofReal

lemma density_nonneg (f : CuspForm 𝒮ℒ k) (z : ℍ) : 0 ≤ ‖f z‖ ^ 2 * z.im ^ k :=
  mul_nonneg (sq_nonneg _) (zpow_nonneg z.im_pos.le _)

/-- If the integral of `|f|²y^k` is `0`, then `f = 0` on the interior of `𝒟`, so `f = 0`. -/
lemma definite (f : CuspForm 𝒮ℒ k) (h : pair 𝒟 f f = 0) : f = 0 := by
  have int : IntegrableOn (fun z : ℍ => ‖f z‖ ^ 2 * z.im ^ k) 𝒟 := by
    have := (integrand_integrable (area.trans_lt ENNReal.ofReal_lt_top) f f).re
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [integrand_self]; exact Complex.ofReal_re _
  rw [pair_self, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (density_nonneg f) int] at h
  have h0 : (f : ℍ → ℂ) =ᵐ[volume.restrict 𝒟ᵒ] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset fdo_subset_fd h] with z hz
    simpa [zpow_ne_zero _ z.im_ne_zero] using hz
  have h1 : EqOn (f : ℍ → ℂ) (fun _ => 0) 𝒟ᵒ :=
    Measure.eqOn_open_of_ae_eq h0 isOpen_fdo (cont f).continuousOn continuousOn_const
  -- the identity theorem
  let w : ℍ := ⟨2 * Complex.I, by simp⟩
  have hw : w ∈ 𝒟ᵒ := by constructor <;> norm_num [w, Complex.normSq_apply, ← UpperHalfPlane.coe_re]
  have an := (UpperHalfPlane.mdifferentiable_iff.mp f.holo').analyticOnNhd isOpen_upperHalfPlaneSet
  have ev : (fun x => f (ofComplex x)) =ᶠ[𝓝 (w : ℂ)] fun _ => 0 := by
    have : UpperHalfPlane.coe '' 𝒟ᵒ ∈ 𝓝 (w : ℂ) :=
      (isOpenEmbedding_coe.isOpenMap _ isOpen_fdo).mem_nhds ⟨w, hw, rfl⟩
    filter_upwards [this]
    rintro _ ⟨z, hz, rfl⟩
    simpa using h1 hz
  have all := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (Convex.isPreconnected (convex_halfSpace_im_gt 0)) w.im_pos ev
  ext z
  simpa using all z.im_pos

lemma pair_add {D : Set ℍ} (h : volume D < ∞) (f f' g : CuspForm 𝒮ℒ k) :
    pair D (f + f') g = pair D f g + pair D f' g := by
  unfold pair
  rw [← integral_add (integrand_integrable h f g) (integrand_integrable h f' g)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp [integrand]; ring)

lemma pair_smul (D : Set ℍ) (c : ℂ) (f g : CuspForm 𝒮ℒ k) :
    pair D (c • f) g = c * pair D f g := by
  unfold pair
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by simp [integrand]; ring)

lemma pair_conj (D : Set ℍ) (f g : CuspForm 𝒮ℒ k) : conj (pair D f g) = pair D g f := by
  unfold pair
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [integrand, map_mul, map_zpow₀, Complex.conj_conj, Complex.conj_ofReal]
  ring

open scoped ComplexOrder in
/-- nt.modforms.petersson.proof. Parts (a), (b) and (c), with Mathlib's invariant measure
`dx dy / y²` and Mathlib's closed region `𝒟 = {|z| ≥ 1, |x| ≤ 1/2}`. -/
theorem petersson :
    (∀ (k : ℤ) (f : CuspForm 𝒮ℒ k), (∃ C, ∀ z, φ f z ≤ C) ∧
      (∀ (g : SL(2, ℤ)) z, φ f (g • z) = φ f z) ∧
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a f n‖ ≤ C * (n : ℝ) ^ ((k : ℝ)/2)) ∧
    (∀ (H : Subgroup SL(2, ℤ)) [H.FiniteIndex], (∃ D, Domain H D) ∧
      (∀ D, Domain H D → volume D < ∞) ∧
      ∀ h : ℍ → ℂ, Measurable h → (∃ C, ∀ z, ‖h z‖ ≤ C) → (∀ g ∈ H, ∀ z, h (g • z) = h z) →
        ∀ D₁ D₂, Domain H D₁ → Domain H D₂ → ∫ z in D₁, h z = ∫ z in D₂, h z) ∧
    ∀ (k : ℤ) (D : Set ℍ), Domain ⊤ D →
      (∀ f g : CuspForm 𝒮ℒ k, IntegrableOn (integrand f g) D ∧ pair D f g = pair 𝒟 f g) ∧
      (∀ f f' g : CuspForm 𝒮ℒ k, pair D (f + f') g = pair D f g + pair D f' g) ∧
      (∀ (c : ℂ) (f g : CuspForm 𝒮ℒ k), pair D (c • f) g = c * pair D f g) ∧
      (∀ f g : CuspForm 𝒮ℒ k, pair D g f = conj (pair D f g)) ∧
      ∀ f : CuspForm 𝒮ℒ k, 0 ≤ pair D f f ∧ (pair D f f = 0 → f = 0) := by
  refine ⟨fun k f => ⟨φ_bound f, φ_invariant f, ?_⟩, fun H _ => ⟨?_, fun D => finite_area, ?_⟩,
    fun k D h => ⟨fun f g => ⟨integrand_integrable (finite_area h) f g, pair_region h f g⟩,
      pair_add (finite_area h), pair_smul D, fun f g => (pair_conj D f g).symm, fun f => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨C, hC⟩ := φ_bound f
    exact ⟨_, coefficient_bound f hC⟩
  · obtain ⟨D, h, -⟩ := exists_domain H
    exact ⟨D, h⟩
  · rintro h hm ⟨C, hC⟩ hi D₁ D₂ h₁ h₂
    exact independent h₁ h₂ hm hC hi
  · rw [pair_self]
    exact Complex.zero_le_real.mpr (integral_nonneg (density_nonneg f))
  · intro h0
    exact definite f (pair_region h f f ▸ h0)

end Arche.Lessons.ModularForms.Petersson
