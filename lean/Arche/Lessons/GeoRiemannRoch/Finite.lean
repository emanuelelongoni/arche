import Arche.Lessons.GeoRiemannRoch.Forms
import Arche.Lessons.Conformal.Montel

/-! The holomorphic forms on a compact Riemann surface, their inner product, and Step 1 of
`geo.riemann-roch.dbar.proof`: the space `Ω(X)` has a finite dimension. -/

open MeasureTheory Set Topology Filter Complex Metric
open scoped ContDiff Manifold ENNReal ComplexConjugate Real
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Finite
open Shared Integral Energy Forms Poisson

section plane

lemma nd {r : ℝ} (θ : ℝ) (hr : 0 < r) : ‖(r:ℂ) * Potential.dir θ‖ = r := by
  have : ‖Potential.dir θ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, Potential.dir_sq]; simp
  rw [norm_mul, this, mul_one, norm_real, Real.norm_of_nonneg hr.le]

/-- A holomorphic function is its mean over discs. -/
lemma area {a : ℂ → ℂ} {U : Set ℂ} (ha : DifferentiableOn ℂ a U) {z : ℂ} {s : ℝ}
    (hs : 0 < s) (sub : closedBall z s ⊆ U) : ∫ w in ball z s, a w = (π * s^2 : ℝ) * a z := by
  have dc : ∀ r ∈ Ioo 0 s, ∫ θ in Ioo (-π) π, a (z + r * Potential.dir θ) = 2 * π * a z := by
    intro r hr
    have h1 : DiffContOnCl ℂ a (ball z |r|) := by
      rw [abs_of_pos hr.1]
      exact (ha.mono ((closure_ball_subset_closedBall.trans
        (closedBall_subset_closedBall hr.2.le)).trans sub)).diffContOnCl
    have h2 := h1.circleAverage
    rw [Real.circleAverage_eq_integral_add (-π)] at h2
    rw [intervalIntegral.integral_comp_add_right (fun θ => a (circleMap z r θ)),
      show 0 + -π = -π by ring, show 2 * π + -π = π by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      real_smul] at h2
    have h3 : ∀ θ : ℝ, a (z + r * Potential.dir θ) = a (circleMap z r θ) := fun θ => by
      simp [circleMap, Potential.dir, exp_mul_I]
    simp_rw [h3]
    rw [← h2]; push_cast
    field_simp
  have c0 : ContinuousOn a (closedBall z s) := ha.continuousOn.mono sub
  let G : ℂ → ℂ := fun w => (ball z s).indicator a (z + w)
  have e1 : ∫ w in ball z s, a w = ∫ w, G w := by
    rw [integral_add_left_eq_self (fun w => (ball z s).indicator a w) z,
      integral_indicator measurableSet_ball]
  let H : ℝ × ℝ → ℂ := fun p => p.1 • a (z + p.1 * Potential.dir p.2)
  have e2 : ∫ w, G w = ∫ p in Ioo 0 s ×ˢ Ioo (-π) π, H p := by
    rw [← Complex.integral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, θ⟩
    have e : Complex.polarCoord.symm (r, θ) = r * Potential.dir θ := by simp [Potential.dir]
    by_cases h : (r, θ) ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π
    · rw [indicator_of_mem h, e]
      by_cases h' : r < s
      · rw [indicator_of_mem (show (r, θ) ∈ Ioo 0 s ×ˢ Ioo (-π) π from ⟨⟨h.1, h'⟩, h.2⟩)]
        simp only [G, H]
        rw [indicator_of_mem (by rw [mem_ball_iff_norm, add_sub_cancel_left, nd θ h.1]; exact h')]
      · rw [indicator_of_notMem (show (r, θ) ∉ Ioo 0 s ×ˢ Ioo (-π) π from fun k => h' k.1.2)]
        simp only [G]
        rw [indicator_of_notMem (by rw [mem_ball_iff_norm, add_sub_cancel_left, nd θ h.1]; exact h'), smul_zero]
    · rw [indicator_of_notMem h, indicator_of_notMem
        (show (r, θ) ∉ Ioo 0 s ×ˢ Ioo (-π) π from fun k => h ⟨k.1.1, k.2⟩)]
  have ci : IntegrableOn H (Ioo 0 s ×ˢ Ioo (-π) π) := by
    refine IntegrableOn.mono_set (t := Icc 0 s ×ˢ Icc (-π) π) ?_
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    refine continuousOn_fst.smul (c0.comp (by fun_prop) ?_)
    rintro ⟨r, θ⟩ ⟨h, -⟩
    rcases h.1.eq_or_lt with h0 | h0
    · simp only at h0; simp [← h0, hs.le]
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, nd θ h0]; exact h.2
  rw [e1, e2, Measure.volume_eq_prod, setIntegral_prod _ ci]
  have e3 : ∀ r ∈ Ioo 0 s, ∫ θ in Ioo (-π) π, H (r, θ) = (r:ℂ) * (2 * π * a z) := fun r hr => by
    simp only [H]; rw [integral_smul, dc r hr, real_smul]
  rw [setIntegral_congr_fun measurableSet_Ioo e3, integral_mul_const, integral_complex_ofReal,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le, integral_id]
  push_cast; ring

/-- The square of the absolute value is at most the mean of the squares. -/
lemma mean_sq {a : ℂ → ℂ} {U : Set ℂ} (ha : DifferentiableOn ℂ a U) {z : ℂ} {s : ℝ}
    (hs : 0 < s) (sub : closedBall z s ⊆ U) :
    π * s^2 * ‖a z‖^2 ≤ ∫ w in ball z s, ‖a w‖^2 := by
  have ca : ContinuousOn a (closedBall z s) := ha.continuousOn.mono sub
  have int : ∀ {g : ℂ → ℂ}, ContinuousOn g (closedBall z s) → IntegrableOn g (ball z s) :=
    fun h => (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have int' : IntegrableOn (fun w => ‖a w‖^2) (ball z s) :=
    ((ca.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have vol : volume.real (ball z s) = π * s^2 := by
    simp [Measure.real, Complex.volume_ball, hs.le]; ring
  have i1 : IntegrableOn (fun w => (conj (a z) * a w).re) (ball z s) :=
    (int (continuousOn_const.mul ca)).re
  have e : ∀ w, ‖a w - a z‖^2 = ‖a w‖^2 - 2 * (conj (a z) * a w).re + ‖a z‖^2 := fun w => by
    simp only [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have p : 0 ≤ ∫ w in ball z s, ‖a w - a z‖^2 := integral_nonneg fun _ => sq_nonneg _
  simp_rw [e] at p
  have c0 : IntegrableOn (fun _ : ℂ => ‖a z‖^2) (ball z s) :=
    integrableOn_const measure_ball_lt_top.ne
  rw [integral_add (by exact int'.sub (i1.const_mul 2)) c0, integral_sub int' (i1.const_mul 2),
    integral_const_mul, setIntegral_const, vol] at p
  have q : ∫ w in ball z s, (conj (a z) * a w).re = π * s^2 * ‖a z‖^2 := by
    have h := reCLM.integral_comp_comm (int (continuousOn_const.mul ca) (g := fun w => conj (a z) * a w))
    simp only [reCLM_apply] at h
    rw [h, integral_const_mul, area ha hs sub]
    rw [show conj (a z) * ((π * s^2 : ℝ) * a z) = ((π * s^2 : ℝ):ℂ) * ((‖a z‖^2 : ℝ):ℂ) by
      rw [sq_conj]; ring, ← ofReal_mul, ofReal_re]
  rw [q, smul_eq_mul] at p; linarith
end plane

/-- The vector space `Ω(X)` of the holomorphic forms `a dz`. The coefficients are `0` outside the
images of the charts, where they have no meaning. -/
def Ω (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] : Submodule ℂ (Chart X → ℂ → ℂ) where
  carrier := {a | (∀ e, DifferentiableOn ℂ (a e) e.1.target) ∧
    (∀ e e', ∀ z ∈ ov e e', a e z = deriv (tr e e') z * a e' (tr e e' z)) ∧
    ∀ e, ∀ z ∉ e.1.target, a e z = 0}
  zero_mem' := ⟨fun _ => differentiableOn_const 0, by simp, by simp⟩
  add_mem' := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨fun e => (a1 e).add (b1 e), fun e e' z hz => by
    simp only [Pi.add_apply]; rw [a2 e e' z hz, b2 e e' z hz]; ring, fun e z hz => by
    simp [a3 e z hz, b3 e z hz]⟩
  smul_mem' := fun k a ⟨a1, a2, a3⟩ => ⟨fun e => (a1 e).const_mul k, fun e e' z hz => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [a2 e e' z hz]; ring, fun e z hz => by
    simp [a3 e z hz]⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

lemma Ω_smooth (w : Ω X) (e : Chart X) : ContDiffOn ℝ ∞ (w.1 e) e.1.target := fun z hz =>
  ((((w.2.1 e).analyticOnNhd e.1.open_target) z hz).contDiffAt (n := ∞)).restrict_scalars ℝ
    |>.contDiffWithinAt

/-- A holomorphic form as a smooth form. -/
def form (w : Ω X) : Form1 X where
  a := w.1
  b _ _ := 0
  sa := Ω_smooth w
  sb _ := contDiffOn_const
  ca := w.2.2.1
  cb _ _ _ _ := by simp

/-- The coefficient of `(i/2) ω' ∧ ω̄`. -/
def pr (w w' : Ω X) : Form2 X ℂ where
  den e z := conj (w.1 e z) * w'.1 e z
  smooth e := (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (Ω_smooth w e)).mul
    (Ω_smooth w' e)
  change e e' z hz := by
    rw [w.2.2.1 e e' z hz, w'.2.2.1 e e' z hz, real_smul, sq_conj]; simp; ring

/-- `|a|² dx ∧ dy`. -/
def sq (w : Ω X) : Form2 X ℝ where
  den e z := ‖w.1 e z‖^2
  smooth e := (Ω_smooth w e).norm_sq ℝ
  change e e' z hz := by rw [w.2.2.1 e e' z hz, norm_mul, smul_eq_mul]; ring

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (c : Cutoff X)

/-- The square of the norm. -/
def N (w : Ω X) : ℝ := ∫ x, quot c (sq w) x ∂(μ c)

lemma sq_nonneg' (w : Ω X) (x : X) : 0 ≤ quot c (sq w) x := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  have h0 : 0 ≤ c.sden e z * quot c (sq w) (e.1.symm z) := by
    rw [← smul_eq_mul, ← quot_spec c (sq w) e hz]; exact sq_nonneg _
  exact nonneg_of_mul_nonneg_right h0 (c.sden_pos hz)

lemma sq_int (w : Ω X) : Integrable (quot c (sq w)) (μ c) :=
  integrable c (quot_smooth c _).continuous

lemma image_open (e : Chart X) {z : ℂ} {r : ℝ} (sub : ball z r ⊆ e.1.target) :
    IsOpen (e.1.symm '' ball z r) := e.1.symm.isOpen_image_of_subset_source isOpen_ball sub

/-- The bound for the coefficients in a disc. -/
lemma sup_bound {w : Ω X} (hw : N c w ≤ 1) (e : Chart X) {z : ℂ} {s : ℝ} (hs : 0 < s)
    (sub : closedBall z s ⊆ e.1.target) : ‖w.1 e z‖ ≤ 1 + (π * s^2)⁻¹ := by
  have h := mean_sq (w.2.1 e) hs sub
  have sub' := ball_subset_closedBall.trans sub
  have h1 : ∫ y in ball z s, ‖w.1 e y‖^2 ≤ N c w := by
    have := int_part c (sq w) e (image_open e sub').measurableSet measurableSet_ball sub'
    refine this.symm.le.trans ?_
    exact setIntegral_le_integral (sq_int c w) (ae_of_all _ (sq_nonneg' c w))
  have p : 0 < π * s^2 := by positivity
  have h2 : ‖w.1 e z‖^2 ≤ (π * s^2)⁻¹ := by
    rw [← one_div, le_div_iff₀ p]; linarith
  nlinarith [sq_nonneg (‖w.1 e z‖ - 1), norm_nonneg (w.1 e z), inv_pos.2 p]

/-- An infinite orthonormal sequence is impossible. -/
theorem no_seq (w : ℕ → Ω X) (one : ∀ n, N c (w n) = 1)
    (two : ∀ n m, n ≠ m → N c (w n - w m) = 2) : False := by
  -- finitely many discs
  have disc : ∀ x : X, ∃ (e : Chart X) (z : ℂ) (r : ℝ), 0 < r ∧ e.1.symm z = x ∧
      ball z (3 * r) ⊆ e.1.target := fun x => by
    obtain ⟨e, z, hz, rfl⟩ := chart_of x
    obtain ⟨R, Rpos, hR⟩ := Metric.isOpen_iff.1 e.1.open_target z hz
    exact ⟨e, z, R / 3, by positivity, rfl, by rwa [show 3 * (R / 3) = R by ring]⟩
  choose e z r rpos hz sub using disc
  have sub1 : ∀ x, ball (z x) (r x) ⊆ (e x).1.target := fun x =>
    (ball_subset_ball (by linarith [rpos x])).trans (sub x)
  let A : X → Set X := fun x => (e x).1.symm '' ball (z x) (r x)
  have oA : ∀ x, IsOpen (A x) := fun x => image_open _ (sub1 x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover A oA
    fun x _ => mem_iUnion.2 ⟨x, z x, mem_ball_self (rpos x), hz x⟩
  -- subsequences
  have sel : ∀ t : Finset X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x ∈ t,
      UniformCauchySeqOn (fun n => (w (φ n)).1 (e x)) atTop (closedBall (z x) (r x)) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert x t _ ih =>
      obtain ⟨φ, hφ, H⟩ := ih
      have b : Conformal.Montel.BoundedDiscs (fun n => (w (φ n)).1 (e x))
          (ball (z x) (2 * r x)) := fun q s hs hq => ⟨1 + (π * (r x / 2)^2)⁻¹, fun n y hy =>
        sup_bound c (one _).le (e x) (by linarith [rpos x]) fun v hv => sub x (by
          have h1 := hq hy
          simp only [mem_ball, mem_closedBall] at h1 hv ⊢
          linarith [dist_triangle v y (z x), rpos x])⟩
      obtain ⟨ψ, hψ, K⟩ := Conformal.Montel.oneDisc isOpen_ball (fun n => ((w (φ n)).2.1 (e x)).mono
        ((ball_subset_ball (by linarith [rpos x])).trans (sub x))) b (z x) (r x) (rpos x)
        (closedBall_subset_ball (by linarith [rpos x]))
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact K
      · intro u hu
        have := H y hy u hu
        exact (hψ.tendsto_atTop.prodMap hψ.tendsto_atTop).eventually this
  obtain ⟨φ, hφ, H⟩ := sel t
  -- the distances tend to zero
  let V := ∑ x ∈ t, volume.real (ball (z x) (r x))
  have Vn : 0 ≤ V := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  let ε := (V + 1)⁻¹
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ev : ∀ x ∈ t, ∃ M, ∀ m ≥ M, ∀ n ≥ M, ∀ y ∈ closedBall (z x) (r x),
      dist ((w (φ m)).1 (e x) y) ((w (φ n)).1 (e x) y) < ε := fun x hx =>
    Metric.uniformCauchySeqOn_iff.1 (H x hx) ε ε0
  choose! M hM using ev
  let m := t.sup M
  let u := w (φ m) - w (φ (m+1))
  have small : N c u ≤ ∑ x ∈ t, ∫ y in ball (z x) (r x), ‖u.1 (e x) y‖^2 := by
    have : ∀ x, ∫ y in ball (z x) (r x), ‖u.1 (e x) y‖^2 = ∫ y, (A x).indicator (quot c (sq u)) y
        ∂(μ c) := fun x => by
      rw [integral_indicator (oA x).measurableSet]
      exact (int_part c (sq u) (e x) (oA x).measurableSet measurableSet_ball (sub1 x)).symm
    simp_rw [this]
    rw [← integral_finsetSum _ fun x _ => (sq_int c u).indicator (oA x).measurableSet]
    refine integral_mono (sq_int c u) (integrable_finsetSum _ fun x _ =>
      (sq_int c u).indicator (oA x).measurableSet) fun y => ?_
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    have nn : ∀ x ∈ t, 0 ≤ (A x).indicator (quot c (sq u)) y := fun x _ =>
      indicator_nonneg (fun _ _ => sq_nonneg' c u _) _
    calc _ = (A x).indicator (quot c (sq u)) y := (indicator_of_mem hy _).symm
      _ ≤ _ := Finset.single_le_sum nn hx
  have le : ∀ x ∈ t, ∫ y in ball (z x) (r x), ‖u.1 (e x) y‖^2
      ≤ ε * volume.real (ball (z x) (r x)) := fun x hx => by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ball (z x) (r x))
      (f := fun y => ‖u.1 (e x) y‖^2) (C := ε) measure_ball_lt_top fun y hy => by
        have h := hM x hx m (Finset.le_sup hx) (m+1) ((Finset.le_sup hx).trans (Nat.le_succ _)) y
          (ball_subset_closedBall hy)
        rw [dist_eq_norm] at h
        have h' : ‖u.1 (e x) y‖ < ε := h
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (u.1 (e x) y)]
    exact (le_abs_self _).trans this
  have fin := small.trans (Finset.sum_le_sum le)
  rw [← Finset.mul_sum, two _ _ (hφ.injective.ne (Nat.lt_succ_self m).ne)] at fin
  have : ε * V ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]; linarith
  linarith

end Arche.Lessons.GeoRiemannRoch.Finite
