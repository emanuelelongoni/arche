import Arche.Lessons.HardySpaces.Beurling
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # The factorisation of functions in Hardy spaces -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Factorisation
noncomputable section
open Boundary Blaschke BlaschkeProduct Approach InnerMul Series Zeros Kernel

universe u v

variable {f S F S₁ F₁ : ℂ → ℂ} {ι : Type u} {κ : Type v} {a : ι → ℂ} {a₁ : κ → ℂ} {p : ℝ≥0∞}

/-- A Blaschke product is inner. -/
lemma inner_B (ha : ∀ i, a i ∈ D) (hs : Summable fun i => 1 - ‖a i‖) : Inner (B a) :=
  ⟨memH_bdd (B_diff ha hs) (fun _ hz => B_le ha hs hz) ∞, unimodular ha hs⟩

/-! ### Steps 1 and 2 -/

lemma factors (hp : p ≠ 0) (hf : MemH p f) (nz : ∃ z ∈ D, f z ≠ 0) {fs : Circle → ℂ}
    (bf : IsBdry f fs) (L : Lists a f) :
    ∃ S F, Inner S ∧ (∀ z ∈ D, S z ≠ 0) ∧ Outer F ∧ MemH p F ∧
      (∃ Fs, IsBdry F Fs ∧ ∀ᵐ ζ ∂m, ‖Fs ζ‖ = ‖fs ζ‖) ∧ ∀ z ∈ D, f z = B a z * S z * F z := by
  obtain ⟨hs, g, hg, gn, eq, -⟩ := (Blaschke.blaschke.{0, u}.2 p hp f hf nz).2 ι a L
  obtain ⟨gs, bg⟩ := exists_bdry hp hg
  obtain ⟨S, F, iS, oF, HF, Fn, ⟨Fs, bF, e⟩, eg⟩ :=
    divide_outer hp hg ⟨0, by simp [D], gn 0 (by simp [D])⟩ bg
  have ab := Beurling.same_abs (inner_B L.1 hs) eq bf bg
  refine ⟨S, F, iS, fun z hz h => gn z hz (by rw [eg z hz, h, zero_mul]), ⟨_, oF⟩, HF,
    ⟨Fs, bF, ?_⟩, fun z hz => by rw [eq z hz, eg z hz, mul_assoc]⟩
  filter_upwards [e, ab] with ζ h1 h2 using h1.trans h2.symm

/-- Two lists of the same zeros give the same product. -/
lemma same_B (L : Lists a f) (L₁ : Lists a₁ f) (fin : ∀ z ∈ D, {i | a i = z}.Finite) :
    B a₁ = B a := by
  have E : ∀ z, Nonempty ({i // a₁ i = z} ≃ {i // a i = z}) := fun z => by
    by_cases hz : z ∈ D
    · have h : {i | a₁ i = z}.encard = {i | a i = z}.encard := (L₁.2 z hz).symm.trans (L.2 z hz)
      have f0 : Finite {i | a i = z} := fin z hz
      have f1 : {i | a₁ i = z}.Finite := Set.finite_of_encard_le_coe (k := {i | a i = z}.ncard) (by
        rw [h, (fin z hz).cast_ncard_eq])
      have f1' : Finite {i | a₁ i = z} := f1
      refine (Finite.card_eq (α := {i | a₁ i = z}) (β := {i | a i = z})).mp ?_
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard, Set.ncard, h]
    · have : IsEmpty {i // a₁ i = z} := ⟨fun i => hz (i.2 ▸ L₁.1 _)⟩
      have : IsEmpty {i // a i = z} := ⟨fun i => hz (i.2 ▸ L.1 _)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let e : κ ≃ ι := Equiv.ofFiberEquiv (f := a₁) (g := a) fun z => (E z).some
  have he : ∀ i, a (e i) = a₁ i := fun i => Equiv.ofFiberEquiv_map _ i
  funext z
  rw [B, B, ← e.tprod_eq]
  simp_rw [he]

lemma order_unit {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b D) (n : ∀ z ∈ D, b z ≠ 0) {z : ℂ}
    (hz : z ∈ D) : analyticOrderAt b z = 0 := (anal hb z hz).analyticOrderAt_eq_zero.mpr (n z hz)

lemma outer_ne (h : Outer F) : ∀ z ∈ D, F z ≠ 0 := by
  obtain ⟨k, hk, c, hc, e⟩ := h
  intro z hz
  rw [e hz]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)) (exp_ne_zero _)

lemma outer_hol (h : Outer F) : DifferentiableOn ℂ F D := by
  obtain ⟨k, hk, c, hc, e⟩ := h
  exact (Outer.outer_diff hk).congr e

lemma lists_of (ha : ∀ i, a i ∈ D) (hs : Summable fun i => 1 - ‖a i‖) (iS : Inner S)
    (nS : ∀ z ∈ D, S z ≠ 0) (oF : Outer F) (e : ∀ z ∈ D, f z = B a z * S z * F z) : Lists a f := by
  refine ⟨ha, fun z hz => ?_⟩
  have dF := outer_hol oF
  have : f =ᶠ[𝓝 z] B a * (fun z => S z) * F := eventually_of_mem (openD.mem_nhds hz) e
  rw [analyticOrderAt_congr this, analyticOrderAt_mul ((anal (B_diff ha hs) z hz).mul
    (anal iS.1.1 z hz)) (anal dF z hz), analyticOrderAt_mul (anal (B_diff ha hs) z hz)
    (anal iS.1.1 z hz), order_unit iS.1.1 nS hz, order_unit dF (outer_ne oF) hz, add_zero, add_zero,
    B_order ha hs hz]

lemma unique (ha : ∀ i, a i ∈ D) (hs : Summable fun i => 1 - ‖a i‖) (iS : Inner S)
    (nS : ∀ z ∈ D, S z ≠ 0) (oF : Outer F) (e : ∀ z ∈ D, f z = B a z * S z * F z)
    (ha₁ : ∀ i, a₁ i ∈ D) (hs₁ : Summable fun i => 1 - ‖a₁ i‖) (iS₁ : Inner S₁)
    (nS₁ : ∀ z ∈ D, S₁ z ≠ 0) (oF₁ : Outer F₁) (e₁ : ∀ z ∈ D, f z = B a₁ z * S₁ z * F₁ z) :
    B a₁ = B a ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, S₁ z = c * S z ∧ F₁ z = conj c * F z := by
  have L := lists_of ha hs iS nS oF e
  have L₁ := lists_of ha₁ hs₁ iS₁ nS₁ oF₁ e₁
  have eB := same_B L L₁ fun z hz => finite_fib hs hz
  refine ⟨eB, ?_⟩
  obtain ⟨k, oFk⟩ := id oF
  obtain ⟨k₁, oFk₁⟩ := id oF₁
  obtain ⟨Fs, bF, -⟩ := (Outer.outer.2.1 k F oFk).1
  obtain ⟨Fs₁, bF₁, -⟩ := (Outer.outer.2.1 k₁ F₁ oFk₁).1
  have iB := inner_B ha hs
  obtain ⟨t, bt, nt⟩ := inner_bdry iB
  obtain ⟨s, bs, ns⟩ := inner_bdry iS
  obtain ⟨s₁, bs₁, ns₁⟩ := inner_bdry iS₁
  have ab : ∀ᵐ ζ ∂m, ‖Fs₁ ζ‖ = ‖Fs ζ‖ := by
    filter_upwards [bF, bF₁, bt, nt, bs, ns, bs₁, ns₁] with ζ h1 h2 h3 h4 h5 h6 h7 h8
    have l := (h3.mul h5).mul h1
    have l₁ := (h3.mul h7).mul h2
    have := tendsto_nhds_unique l (l₁.congr' (near.mono fun r hr => by
      have hz := rcirc hr ζ
      simp only [dil]
      rw [← e _ hz, e₁ _ hz, eB]))
    have := congrArg norm this
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h4, h6, h8, one_mul, one_mul, one_mul] at this
    exact this.symm
  obtain ⟨d, hd, ed⟩ := Outer.outer.2.2 F₁ F Fs₁ Fs oF₁ oF bF₁ bF ab
  have dB := B_diff ha hs
  have z0 : ∀ z ∈ D, B a z * (S z - d * S₁ z) = 0 := fun z hz => by
    have h := e₁ z hz
    rw [e z hz, ed z hz, eB] at h
    have : F z * (B a z * (S z - d * S₁ z)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left (outer_ne oF z hz)
  have dd : DifferentiableOn ℂ (fun z => S z - d * S₁ z) D := iS.1.1.sub (iS₁.1.1.const_mul d)
  have zz : ∀ z ∈ D, S z = d * S₁ z := by
    rcases (anal dB).eq_zero_or_eq_zero_of_mul_eq_zero (anal dd) z0 connD with h | h
    · obtain ⟨w, hw, h1⟩ := Beurling.inner_nz iB
      exact absurd (h w hw) h1
    · exact fun z hz => sub_eq_zero.mp (h z hz)
  have cd : conj d * d = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hd]; simp
  refine ⟨conj d, by rw [RCLike.norm_conj, hd], fun z hz => ⟨?_, by rw [conj_conj, ed z hz]⟩⟩
  rw [zz z hz, ← mul_assoc, cd, one_mul]

/-! ### Step 3 -/

/-- The Poisson integral of a positive measure. -/
def Pσ (σ : Measure Circle) (z : ℂ) : ℝ := ∫ ζ, P z ζ ∂σ

/-- A positive harmonic function, the real part of a holomorphic one, is the Poisson integral of a
finite positive measure. -/
lemma herglotz {w : ℂ → ℂ} (dw : DifferentiableOn ℂ w D) (pos : ∀ z ∈ D, 0 ≤ (w z).re)
    (p0 : 0 < (w 0).re) :
    ∃ σ : Measure Circle, IsFiniteMeasure σ ∧ ∀ z ∈ D, (w z).re = Pσ σ z := by
  classical
  set A := (w 0).re
  let v : ℝ → Circle → ℝ := fun r ζ => (dil w r ζ).re / A
  have cv : ∀ r ∈ Ico (0 : ℝ) 1, Continuous (v r) := fun r hr => by
    have := continuous_re.comp (cont_dil dw.continuousOn hr)
    exact this.div_const _
  have vp : ∀ r ∈ Ico (0 : ℝ) 1, ∀ ζ, 0 ≤ v r ζ := fun r hr ζ => div_nonneg (pos _ (rcirc hr ζ)) p0.le
  have PIv : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ D, PI (v r) z = (w (r * z)).re / A := fun r hr z hz => by
    rw [reproduce_re dw hr hz]
    simp only [PI, smul_eq_mul, v]
    rw [← integral_div]
    congr 1; ext; ring
  let Q : ℝ → Measure Circle := fun r => m.withDensity fun ζ => ENNReal.ofReal (v r ζ)
  have pQ : ∀ r ∈ Ico (0 : ℝ) 1, IsProbabilityMeasure (Q r) := fun r hr => ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (cont_int (cv r hr)) (ae_of_all _ (vp r hr)),
      ← Beurling.P0, PIv r hr 0 (by simp [D]), mul_zero, div_self p0.ne', ENNReal.ofReal_one]⟩
  let R : ℝ → ProbabilityMeasure Circle := fun r =>
    if hr : r ∈ Ico (0 : ℝ) 1 then ⟨Q r, pQ r hr⟩ else ⟨m, inferInstance⟩
  let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[<] 1)
  have hl : (l : Filter ℝ) ≤ 𝓝[<] 1 := Ultrafilter.of_le _
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (l.map R) (by simp)
  have T : Tendsto R l (𝓝 ν) := hν
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at T
  refine ⟨ENNReal.ofReal A • (ν : Measure Circle),
    Measure.smul_finite _ ENNReal.ofReal_ne_top, fun z hz => ?_⟩
  have t1 := T (BoundedContinuousFunction.mkOfCompact ⟨P z, cont_P hz⟩)
  have t2 : Tendsto (fun r : ℝ => (w (r * z)).re / A) l (𝓝 ((w z).re / A)) := by
    have c : ContinuousAt w z := dw.continuousOn.continuousAt (openD.mem_nhds hz)
    have cz : Continuous fun r : ℝ => (r : ℂ) * z := by fun_prop
    have t := (cz.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rw [ofReal_one, one_mul] at t
    exact (((continuous_re.tendsto _).comp (c.tendsto.comp t)).div_const A).mono_left hl
  have key := tendsto_nhds_unique (t2.congr' ((near.filter_mono hl).mono fun r hr => ?_)) t1
  · rw [Pσ, integral_smul_measure, ENNReal.toReal_ofReal p0.le, smul_eq_mul]
    rw [div_eq_iff p0.ne', mul_comm] at key
    exact key
  · have eR : R r = ⟨Q r, pQ r hr⟩ := dite_eq_left hr
    rw [eR]
    change _ = ∫ ζ, P z ζ ∂(Q r)
    rw [integral_withDensity_eq_integral_toReal_smul (cv r hr).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← PIv r hr z hz]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (vp r hr ζ), mul_comm]

/-! ### Step 4 -/

lemma H_int (σ : Measure Circle) [IsFiniteMeasure σ] {z : ℂ} (hz : z ∈ D) : Integrable (H z) σ :=
  cont_int (cont_H hz) σ

lemma re_H (σ : Measure Circle) [IsFiniteMeasure σ] {z : ℂ} (hz : z ∈ D) :
    (∫ ζ, H z ζ ∂σ).re = Pσ σ z := by
  have := reCLM.integral_comp_comm (H_int σ hz)
  simp only [reCLM_apply, ← P_eq_re] at this
  exact this.symm

lemma H_hol (σ : Measure Circle) [IsFiniteMeasure σ] :
    DifferentiableOn ℂ (fun z => ∫ ζ, H z ζ ∂σ) D := by
  let a : ℕ → ℂ := fun n => if n = 0 then 1 else 2
  have ab : ∀ n, ‖a n‖ ≤ 2 := fun n => by by_cases h : n = 0 <;> simp [a, h]
  refine ps_diff (c := fun n => a n * ∫ ζ : Circle, (ζ : ℂ) ^ (-(n : ℤ)) ∂σ) fun z hz => ?_
  let T : ℕ → Circle → ℂ := fun n ζ => a n * z ^ n * (ζ : ℂ) ^ (-(n : ℤ))
  have z1 := mem_D.mp hz
  have geo := summable_geometric_of_lt_one (norm_nonneg z) z1
  have S := hasSum_integral_of_summable_integral_norm (μ := σ) (F := T)
    (fun n => (cont_int (cont_zpow _) σ).const_mul _) (by
      simp only [T, norm_mul, norm_pow, norm_zpow, mul_one, integral_const, smul_eq_mul]
      refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun n => by positivity)
        (fun n => mul_le_mul_of_nonneg_right (ab n) (by positivity)) (geo.mul_left 2)))
  have pt : ∀ ζ : Circle, ∑' n, T n ζ = H z ζ := fun ζ => by
    have g := hasSum_geometric_of_norm_lt_one (ξ := z * (ζ : ℂ)⁻¹) (by simpa using z1)
    have g2 := (g.mul_left 2).sub (hasSum_ite_eq 0 (1 : ℂ))
    have hζ := Circle.coe_ne_zero ζ
    have e : 2 * (1 - z * (ζ : ℂ)⁻¹)⁻¹ - 1 = H z ζ := by
      have n1 := sub_ne hz ζ
      have : 1 - z * (ζ : ℂ)⁻¹ = (ζ - z) / ζ := by field_simp
      rw [this, H, inv_div]
      field_simp
      ring
    rw [← e]
    refine (g2.congr_fun fun n => ?_).tsum_eq
    by_cases h : n = 0
    · subst h; simp [T, a]; ring
    · simp [T, a, h, mul_pow]; ring
  simp_rw [pt] at S
  refine S.congr_fun fun n => ?_
  simp only [T]
  rw [integral_const_mul]; ring

/-- Part (b). -/
lemma singular (iS : Inner S) (nS : ∀ z ∈ D, S z ≠ 0) :
    ∃ (c : ℂ) (σ : Measure Circle), ‖c‖ = 1 ∧ IsFiniteMeasure σ ∧
      (∃ N, MeasurableSet N ∧ m N = 0 ∧ σ Nᶜ = 0) ∧
      ∀ z ∈ D, S z = c * exp (-∫ ζ, H z ζ ∂σ) := by
  have D0 : (0 : ℂ) ∈ D := by simp [D]
  have le := inner_le iS
  by_cases big : 1 ≤ ‖S 0‖
  · obtain ⟨h1, h2⟩ := const_of_max iS.1.1 le D0 big
    exact ⟨S 0, 0, h1, inferInstance, ⟨∅, MeasurableSet.empty, measure_empty, by simp⟩, fun z hz => by
      rw [h2 z hz]; simp⟩
  obtain ⟨g, _, dg, _, hg⟩ := (Conformal.Star.star openD (c := 0) D0
    ((convex_ball (0 : ℂ) 1).starConvex (by simp)) iS.1.1).2 nS
  let w : ℂ → ℂ := fun z => -g z
  have u : ∀ z ∈ D, (w z).re = -Real.log ‖S z‖ := fun z hz => by
    rw [(hg z hz).1, norm_exp, Real.log_exp]; rfl
  have pos : ∀ z ∈ D, 0 ≤ (w z).re := fun z hz => by
    rw [u z hz]; exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (le z hz))
  have p0 : 0 < (w 0).re := by
    rw [u 0 D0]
    exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (nS 0 D0)) (not_le.mp big))
  obtain ⟨σ, fσ, hσ⟩ := herglotz (w := w) dg.neg pos p0
  -- the formula
  let k : ℂ → ℂ := fun z => exp (∫ ζ, H z ζ ∂σ - w z)
  have dk : DifferentiableOn ℂ k D := ((H_hol σ).sub dg.neg).cexp
  have nk : ∀ z ∈ D, ‖k z‖ = 1 := fun z hz => by
    rw [norm_exp, sub_re, re_H σ hz, hσ z hz, sub_self, Real.exp_zero]
  obtain ⟨-, ck⟩ := const_of_max dk (fun z hz => (nk z hz).le) D0 (nk 0 D0).ge
  refine ⟨k 0, σ, nk 0 D0, fσ, ?_, fun z hz => ?_⟩
  swap
  · rw [← ck z hz, ← exp_add, (hg z hz).1]
    congr 1; simp only [w]; ring
  -- the measure is singular
  let q : Circle → ℝ := fun ζ => (σ.rnDeriv m ζ).toReal
  have iq : Integrable q m := Measure.integrable_toReal_rnDeriv
  have dec : σ = σ.singularPart m + m.withDensity (σ.rnDeriv m) :=
    Measure.haveLebesgueDecomposition_add σ m
  have fw : IsFiniteMeasure (m.withDensity (σ.rnDeriv m)) := inferInstance
  have ge : ∀ z ∈ D, PI q z ≤ (w z).re := fun z hz => by
    rw [hσ z hz, Pσ]
    conv_rhs => rw [dec]
    rw [integral_add_measure (cont_int (cont_P hz) _) (cont_int (cont_P hz) _)]
    have e : ∫ ζ, P z ζ ∂(m.withDensity (σ.rnDeriv m)) = PI q z := by
      rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top _ _)]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      simp only [smul_eq_mul, q]; ring
    rw [e]
    have : 0 ≤ ∫ ζ, P z ζ ∂(σ.singularPart m) := integral_nonneg fun ζ => (P_pos hz ζ).le
    linarith
  obtain ⟨s, bs, ns⟩ := inner_bdry iS
  have q0 : ∀ᵐ ζ ∂m, σ.rnDeriv m ζ = 0 := by
    filter_upwards [bs, ns, Radial.boundary iq, Measure.rnDeriv_lt_top σ m] with ζ h1 h2 h3 h4
    have t : Tendsto (fun r => -Real.log ‖dil S r ζ‖) (𝓝[<] 1) (𝓝 0) := by
      have := (h1.norm.log (by rw [h2]; exact one_ne_zero)).neg
      rwa [h2, Real.log_one, neg_zero] at this
    have : q ζ ≤ 0 := le_of_tendsto_of_tendsto h3 t (near.mono fun r hr => by
      have hz := rcirc hr ζ
      exact (ge _ hz).trans (u _ hz).le)
    have h5 : q ζ = 0 := le_antisymm this ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp h5).resolve_right h4.ne
  have : σ = σ.singularPart m := by
    conv_lhs => rw [dec]
    rw [withDensity_congr_ae (show σ.rnDeriv m =ᵐ[m] 0 from q0), withDensity_zero, add_zero]
  have ms : σ ⟂ₘ m := this ▸ Measure.mutuallySingular_singularPart σ m
  obtain ⟨N, hN, h1, h2⟩ := ms.symm
  exact ⟨N, hN, h1, h2⟩

/-- `ana.hardy.factorisation.proof`. Part (a): a function `f ∈ H^p`, `0 < p ≤ ∞`, not constant `0`,
with the zeros `a` (listed with their orders) is `B S F` on the disc, with the Blaschke product `B`
of `a`, an inner function `S` without zeros and an outer function `F ∈ H^p` with `|F^*| = |f^*|`
a.e.; and in two factorisations of this kind the Blaschke products are equal, and the other factors
differ by constants `c` and `conj c` with `|c| = 1`. Part (b): an inner function without zeros is
`c exp(-∫ (ζ + z)/(ζ - z) dσ)` with a finite positive measure `σ` concentrated on a null set. -/
theorem factorisation :
    (∀ (p : ℝ≥0∞) (f : ℂ → ℂ) (fs : Circle → ℂ), p ≠ 0 → MemH p f → (∃ z ∈ D, f z ≠ 0) →
      IsBdry f fs → ∀ (ι : Type*) (a : ι → ℂ), Lists a f →
        (Summable fun i => 1 - ‖a i‖) ∧
        (∃ S F, Inner S ∧ (∀ z ∈ D, S z ≠ 0) ∧ Outer F ∧ MemH p F ∧
          (∃ Fs, IsBdry F Fs ∧ ∀ᵐ ζ ∂m, ‖Fs ζ‖ = ‖fs ζ‖) ∧ ∀ z ∈ D, f z = B a z * S z * F z) ∧
        ∀ (S F : ℂ → ℂ), Inner S → (∀ z ∈ D, S z ≠ 0) → Outer F →
          (∀ z ∈ D, f z = B a z * S z * F z) →
          ∀ (κ : Type*) (a₁ : κ → ℂ) (S₁ F₁ : ℂ → ℂ), (∀ i, a₁ i ∈ D) →
            (Summable fun i => 1 - ‖a₁ i‖) → Inner S₁ → (∀ z ∈ D, S₁ z ≠ 0) → Outer F₁ →
            (∀ z ∈ D, f z = B a₁ z * S₁ z * F₁ z) →
            B a₁ = B a ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, S₁ z = c * S z ∧ F₁ z = conj c * F z) ∧
    ∀ S, Inner S → (∀ z ∈ D, S z ≠ 0) → ∃ (c : ℂ) (σ : Measure Circle), ‖c‖ = 1 ∧
      IsFiniteMeasure σ ∧ (∃ N, MeasurableSet N ∧ m N = 0 ∧ σ Nᶜ = 0) ∧
      ∀ z ∈ D, S z = c * exp (-∫ ζ, ((ζ : ℂ) + z) / ((ζ : ℂ) - z) ∂σ) := by
  refine ⟨fun p f fs hp hf nz bf ι a L => ?_, fun S iS nS => singular iS nS⟩
  have hs := summable_zeros hp hf nz L
  exact ⟨hs, factors hp hf nz bf L, fun S F iS nS oF e κ a₁ S₁ F₁ ha₁ hs₁ iS₁ nS₁ oF₁ e₁ =>
    unique L.1 hs iS nS oF e ha₁ hs₁ iS₁ nS₁ oF₁ e₁⟩

end
end Arche.Lessons.HardySpaces.Factorisation
