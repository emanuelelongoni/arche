import Arche.Lessons.Interpolation.SteinDuality
import Arche.Lessons.Interpolation.SteinStrip
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqFun

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Interpolation.Stein
open SteinDuality SteinStrip

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- The indicator function with complex values. -/
def ind (A : Set X) : X → ℂ := A.indicator fun _ => 1

lemma ind_mem {A : Set X} (hA : MeasurableSet A) (h : μ A < ∞) : ind A ∈ simples μ := by
  refine ⟨measurable_const.indicator hA, ((finite_singleton (1 : ℂ)).insert 0).subset ?_,
    (measure_mono support_indicator_subset).trans_lt h⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ A <;> simp [ind, hx]

/-- The hypothesis of the theorem on the integrals `∫_B T_z 1_A dν`: they exist for `z` in the
strip, are continuous on the strip, holomorphic inside, and at most `c₁ e^{c₁ |Im z|}`. -/
def Admissible (T : ℂ → simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) : Prop :=
  ∀ (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hAf : μ A < ∞), MeasurableSet B → ν B < ∞ →
    (∀ z ∈ strip, IntegrableOn (T z ⟨ind A, ind_mem hA hAf⟩) B ν) ∧
    Good fun z => ∫ y in B, T z ⟨ind A, ind_mem hA hAf⟩ y ∂ν

/-! ### Operators on plain functions -/

/-- `L f` for a function `f`, with the value `0` if `f` is not simple. -/
def ap (L : simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) (f : X → ℂ) : Y → ℂ := by
  classical exact if h : f ∈ simples μ then (L ⟨f, h⟩ : Y → ℂ) else 0

lemma ap_of (L : simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) {f : X → ℂ} (h : f ∈ simples μ) :
    ap L f = L ⟨f, h⟩ := by simp [ap, h]

lemma ap_meas (L : simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) (f : X → ℂ) : AEStronglyMeasurable (ap L f) ν := by
  by_cases h : f ∈ simples μ
  · rw [ap_of L h]; exact AEEqFun.aestronglyMeasurable _
  · simp only [ap, h, dite_false]; exact aestronglyMeasurable_zero

lemma ap_smul (L : simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) (c : ℂ) {f : X → ℂ} (h : f ∈ simples μ) :
    ap L (c • f) =ᵐ[ν] c • ap L f := by
  rw [ap_of L h, ap_of L (Submodule.smul_mem _ c h)]
  have : (⟨c • f, Submodule.smul_mem _ c h⟩ : simples μ) = c • ⟨f, h⟩ := rfl
  rw [this, map_smul]; exact AEEqFun.coeFn_smul _ _

lemma ap_add (L : simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) {f g : X → ℂ} (hf : f ∈ simples μ)
    (hg : g ∈ simples μ) : ap L (f + g) =ᵐ[ν] ap L f + ap L g := by
  rw [ap_of L hf, ap_of L hg, ap_of L (add_mem hf hg)]
  have : (⟨f + g, add_mem hf hg⟩ : simples μ) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
  rw [this, map_add]; exact AEEqFun.coeFn_add _ _

lemma ap_sum (L : simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {f : ι → X → ℂ} (h : ∀ i ∈ s, f i ∈ simples μ) :
    (∑ i ∈ s, c i • f i ∈ simples μ) ∧
      ap L (∑ i ∈ s, c i • f i) =ᵐ[ν] fun y => ∑ i ∈ s, c i * ap L (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨zero_mem _, ?_⟩
    rw [ap_of L (zero_mem _)]
    have : (⟨0, zero_mem _⟩ : simples μ) = 0 := rfl
    rw [this, map_zero]; exact AEEqFun.coeFn_zero
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h i (Finset.mem_insert_self i s)
    have h4 := Submodule.smul_mem _ (c i) h3
    simp only [Finset.sum_insert hi]
    refine ⟨add_mem h4 h1, (ap_add L h4 h1).trans ?_⟩
    filter_upwards [h2, ap_smul L (c i) h3] with y hy hy'
    rw [Pi.add_apply, hy, hy', Pi.smul_apply, smul_eq_mul]

/-! ### Step 1: the function in the strip -/

/-- The nonzero values of a simple function. -/
def vals {f : X → ℂ} (hf : f ∈ simples μ) : Finset ℂ := hf.2.1.toFinset.erase 0

lemma fiber {f : X → ℂ} (hf : f ∈ simples μ) {c : ℂ} (hc : c ∈ vals hf) :
    MeasurableSet (f ⁻¹' {c}) ∧ μ (f ⁻¹' {c}) < ∞ := by
  refine ⟨hf.1 (measurableSet_singleton c), (measure_mono fun x hx => ?_).trans_lt hf.2.2⟩
  have : f x = c := hx
  rw [Function.mem_support, this]; exact (Finset.mem_erase.mp hc).1

/-- `u ∘ f` is a finite sum over disjoint sets. -/
lemma comp_eq_sum {f : X → ℂ} (hf : f ∈ simples μ) {u : ℂ → ℂ} (hu : u 0 = 0) :
    (fun x => u (f x)) = ∑ c ∈ vals hf, u c • ind (f ⁻¹' {c}) := by
  ext x
  rw [Finset.sum_apply]
  have h1 : ∀ c, (u c • ind (f ⁻¹' {c})) x = if f x = c then u c else 0 := fun c => by
    by_cases h : f x = c <;> simp [ind, h]
  simp only [h1, Finset.sum_ite_eq]
  by_cases h : f x = 0
  · simp [h, hu]
  · rw [ite_eq_left]
    exact Finset.mem_erase.mpr ⟨h, hf.2.1.mem_toFinset.mpr (mem_range_self x)⟩

lemma comp_mem {f : X → ℂ} (hf : f ∈ simples μ) {u : ℂ → ℂ} (hu : u 0 = 0) :
    (fun x => u (f x)) ∈ simples μ := by
  rw [comp_eq_sum hf hu]
  exact Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _
    (ind_mem (fiber hf hc).1 (fiber hf hc).2)

/-- `|c|^w (c/|c|)`, and `0` for `c = 0`. -/
def phase (w c : ℂ) : ℂ := if c = 0 then 0 else exp (w * Real.log ‖c‖) * (c / ‖c‖)

lemma phase_zero (w : ℂ) : phase w 0 = 0 := by simp [phase]

lemma phase_one (c : ℂ) : phase 1 c = c := by
  unfold phase
  split_ifs with h
  · exact h.symm
  · have h1 := norm_pos_iff.mpr h
    have : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    rw [one_mul, ← ofReal_exp, Real.exp_log h1]; field_simp

lemma norm_phase (w : ℂ) {c : ℂ} (h : c ≠ 0) : ‖phase w c‖ = ‖c‖ ^ w.re := by
  have h1 := norm_pos_iff.mpr h
  rw [phase, ite_eq_right h, norm_mul, norm_div, norm_real, norm_norm, div_self h1.ne', mul_one, norm_exp,
    re_mul_ofReal, Real.rpow_def_of_pos h1, mul_comm]

lemma phase_differentiable (α β : ℝ) (c : ℂ) : Differentiable ℂ fun z : ℂ => phase (α + β * z) c := by
  unfold phase
  split_ifs
  · exact differentiable_const _
  · fun_prop

lemma phase_bounded (α β : ℝ) (c : ℂ) : ∀ z ∈ strip,
    ‖phase (α + β * z) c‖ ≤ Real.exp ((|α| + |β|) * |Real.log ‖c‖|) := by
  intro z hz
  rcases eq_or_ne c 0 with rfl | h
  · rw [phase_zero, norm_zero]; positivity
  rw [norm_phase _ h, Real.rpow_def_of_pos (norm_pos_iff.mpr h)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have : ((α : ℂ) + β * z).re = α + β * z.re := by simp
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg hz.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hz.2

/-- `F(z) = ∑_{k,j} a_k^{l(z)} b_j^{m(z)} u_k v_j ∫_{B_j} T_z 1_{A_k} dν` with `l(z) = α + β z` and
`m(z) = α' + β' z`. -/
def stripFun (T : ℂ → simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) {f : X → ℂ} (hf : f ∈ simples μ) {h : Y → ℂ}
    (hh : h ∈ simples ν) (α β α' β' : ℝ) (z : ℂ) : ℂ :=
  ∑ c ∈ vals hf, ∑ d ∈ vals hh, phase (α + β * z) c * (phase (α' + β' * z) d *
    ∫ y in h ⁻¹' {d}, ap (T z) (ind (f ⁻¹' {c})) y ∂ν)

variable {T : ℂ → simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)}

lemma stripFun_good (hT : Admissible T) {f : X → ℂ} (hf : f ∈ simples μ) {h : Y → ℂ}
    (hh : h ∈ simples ν) (α β α' β' : ℝ) : Good (stripFun T hf hh α β α' β') := by
  refine Good.sum _ fun c hc => Good.sum _ fun d hd => ?_
  have hA := fiber hf hc
  have hB := fiber hh hd
  refine Good.mul (Good.mul ?_ (phase_differentiable α' β' d) (phase_bounded α' β' d))
    (phase_differentiable α β c) (phase_bounded α β c)
  have := (hT _ _ hA.1 hA.2 hB.1 hB.2).2
  simpa only [ap_of _ (ind_mem hA.1 hA.2)] using this

/-- `F(z) = ∫ (T_z f_z) h_z dν`. -/
lemma stripFun_eq (hT : Admissible T) {f : X → ℂ} (hf : f ∈ simples μ) {h : Y → ℂ}
    (hh : h ∈ simples ν) (α β α' β' : ℝ) {z : ℂ} (hz : z ∈ strip) :
    (fun x => phase (α + β * z) (f x)) ∈ simples μ ∧
    stripFun T hf hh α β α' β' z =
      ∫ y, ap (T z) (fun x => phase (α + β * z) (f x)) y * phase (α' + β' * z) (h y) ∂ν := by
  have hs := ap_sum (T z) (vals hf) (fun c => phase (α + β * z) c)
    (f := fun c => ind (f ⁻¹' {c})) fun c hc => ind_mem (fiber hf hc).1 (fiber hf hc).2
  rw [← comp_eq_sum hf (phase_zero _)] at hs
  refine ⟨hs.1, ?_⟩
  have hh' := comp_eq_sum hh (phase_zero (α' + β' * z))
  have hint : ∀ c ∈ vals hf, ∀ d ∈ vals hh, Integrable
      ((h ⁻¹' {d}).indicator (ap (T z) (ind (f ⁻¹' {c})))) ν := fun c hc d hd => by
    rw [integrable_indicator_iff (fiber hh hd).1, ap_of _ (ind_mem (fiber hf hc).1 (fiber hf hc).2)]
    exact (hT _ _ (fiber hf hc).1 (fiber hf hc).2 (fiber hh hd).1 (fiber hh hd).2).1 z hz
  have hcongr : (fun y => ap (T z) (fun x => phase (α + β * z) (f x)) y * phase (α' + β' * z) (h y))
      =ᵐ[ν] fun y => ∑ c ∈ vals hf, ∑ d ∈ vals hh, (phase (α + β * z) c * phase (α' + β' * z) d) *
        (h ⁻¹' {d}).indicator (ap (T z) (ind (f ⁻¹' {c}))) y := by
    filter_upwards [hs.2] with y hy
    rw [hy, congrFun hh' y, Finset.sum_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : h y = d
    · simp [ind, hd]; ring
    · simp [ind, hd]
  rw [integral_congr_ae hcongr, integral_finsetSum _ fun c hc => integrable_finsetSum _ fun d hd =>
    (hint c hc d hd).const_mul _]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [integral_finsetSum _ fun d hd => (hint c hc d hd).const_mul _]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [integral_const_mul, integral_indicator (fiber hh hd).1, mul_assoc]

/-! ### Step 2: the two edges -/

/-- The relation of the exponent `x` with the two spaces: `x/s = 1/s₀`. -/
def Rel (s s₀ : ℝ≥0∞) (x : ℝ) : Prop :=
  x * s⁻¹.toReal = s₀⁻¹.toReal ∧ (s = ∞ → s₀ = ∞ ∧ x = 1)

/-- The exponents of the family. -/
lemma exponents {s s₀ s₁ : ℝ≥0∞} (h₀ : 1 ≤ s₀) (h₁ : 1 ≤ s₁) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hs : s⁻¹.toReal = (1 - θ) * s₀⁻¹.toReal + θ * s₁⁻¹.toReal) (hs1 : 1 ≤ s) :
    ∃ α β : ℝ, α + β * θ = 1 ∧ Rel s s₀ α ∧ Rel s s₁ (α + β) := by
  have hfin : ∀ t : ℝ≥0∞, 1 ≤ t → t⁻¹ ≠ ∞ := fun t ht => by
    simpa using (zero_lt_one.trans_le ht).ne'
  have htop : ∀ t : ℝ≥0∞, 1 ≤ t → t⁻¹.toReal = 0 → t = ∞ := fun t ht h => by
    rcases (ENNReal.toReal_eq_zero_iff _).mp h with h | h
    · exact ENNReal.inv_eq_zero.mp h
    · exact absurd h (hfin t ht)
  have n0 : 0 ≤ s₀⁻¹.toReal := ENNReal.toReal_nonneg
  have n1 : 0 ≤ s₁⁻¹.toReal := ENNReal.toReal_nonneg
  by_cases hr : s⁻¹.toReal = 0
  · rw [hr] at hs
    have h2 : 0 ≤ (1 - θ) * s₀⁻¹.toReal := mul_nonneg (by linarith) n0
    have h3 : 0 ≤ θ * s₁⁻¹.toReal := mul_nonneg hθ.le n1
    have e0 : s₀⁻¹.toReal = 0 := by
      have : (1 - θ) * s₀⁻¹.toReal = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    have e1 : s₁⁻¹.toReal = 0 := by
      have : θ * s₁⁻¹.toReal = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hθ.ne'
    exact ⟨1, 0, by ring, ⟨by rw [hr, e0]; ring, fun _ => ⟨htop _ h₀ e0, rfl⟩⟩,
      ⟨by rw [hr, e1]; ring, fun _ => ⟨htop _ h₁ e1, by ring⟩⟩⟩
  · have hst : s ≠ ∞ := by rintro rfl; simp at hr
    refine ⟨s₀⁻¹.toReal / s⁻¹.toReal, (s₁⁻¹.toReal - s₀⁻¹.toReal) / s⁻¹.toReal, ?_,
      ⟨by field_simp, fun h => absurd h hst⟩, ⟨by field_simp; ring, fun h => absurd h hst⟩⟩
    field_simp; rw [hs]; ring

/-- On an edge the members of the family have norm at most `1`. -/
lemma edge_norm {u : X → ℂ} (hu : u ∈ simples μ) {s s₀ : ℝ≥0∞} (h1 : 1 ≤ s) (h₀ : 1 ≤ s₀)
    (hn : eLpNorm u s μ = 1) {w : ℂ} (hw : Rel s s₀ w.re)
    (hm : (fun x => phase w (u x)) ∈ simples μ) : eLpNorm (fun x => phase w (u x)) s₀ μ ≤ 1 := by
  have hm' := hm.1.aestronglyMeasurable (μ := μ)
  rcases eq_or_ne s ∞ with rfl | hs
  · obtain ⟨rfl, hw1⟩ := hw.2 rfl
    rw [← hn]
    refine eLpNorm_mono hm' fun x => ?_
    rcases eq_or_ne (u x) 0 with h | h
    · rw [h, phase_zero]
    · rw [norm_phase _ h, hw1, Real.rpow_one]
  have hs0 : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le h1).ne' hs
  have hrel := hw.1
  rcases eq_or_ne s₀ ∞ with rfl | hs₀
  · have hw0 : w.re = 0 := by
      rw [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.toReal_inv] at hrel
      exact (mul_eq_zero.mp hrel).resolve_right (by positivity)
    refine (eLpNorm_le_of_ae_bound (C := 1) hm' (ae_of_all _ fun x => ?_)).trans (by simp)
    rcases eq_or_ne (u x) 0 with h | h
    · rw [h, phase_zero, norm_zero]; exact zero_le_one
    · rw [norm_phase _ h, hw0, Real.rpow_zero]
  · have hs00 : 0 < s₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le h₀).ne' hs₀
    have hws : w.re * s₀.toReal = s.toReal := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at hrel
      field_simp at hrel; linarith
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le h1).ne' hs
      hu.1.aestronglyMeasurable] at hn
    have hI : ∫⁻ x, ‖u x‖ₑ ^ s.toReal ∂μ = 1 := by
      have := congrArg (fun t : ℝ≥0∞ => t ^ s.toReal) hn
      simpa [← ENNReal.rpow_mul, hs0.ne'] using this
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le h₀).ne' hs₀ hm']
    have : ∀ x, ‖phase w (u x)‖ₑ ^ s₀.toReal = ‖u x‖ₑ ^ s.toReal := fun x => by
      rcases eq_or_ne (u x) 0 with h | h
      · rw [h, phase_zero, eNorm_zero, ENNReal.zero_rpow_of_pos hs00, ENNReal.zero_rpow_of_pos hs0]
      · have hp := norm_pos_iff.mpr h
        rw [← ofReal_norm, ← ofReal_norm, norm_phase _ h, ENNReal.ofReal_rpow_of_pos (by positivity),
          ENNReal.ofReal_rpow_of_pos hp, ← Real.rpow_mul hp.le, hws]
    simp only [this, hI, ENNReal.one_rpow, le_refl]

/-- Hölder's inequality for the integral of a product. -/
lemma holder {G h : Y → ℂ} (hG : AEStronglyMeasurable G ν) (hh : AEStronglyMeasurable h ν)
    {q q' : ℝ≥0∞} [q.HolderConjugate q'] :
    ‖∫ y, G y * h y ∂ν‖ₑ ≤ eLpNorm G q ν * eLpNorm h q' ν := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := q') (r := 1) hG hh
  rwa [eLpNorm_one_eq_lintegral_eNorm (hG.smul hh)] at this

/-- A simple function lies in all the spaces. -/
lemma simple_memLp {f : X → ℂ} (hf : f ∈ simples μ) (s : ℝ≥0∞) : MemLp f s μ := by
  have h := comp_eq_sum hf (u := id) rfl
  have h' : f = ∑ c ∈ vals hf, id c • ind (f ⁻¹' {c}) := h
  rw [h']
  refine memLp_finsetSum' _ fun c hc => MemLp.const_smul ?_ _
  exact memLp_indicator_const s (fiber hf hc).1.nullMeasurableSet 1 (Or.inr (fiber hf hc).2.ne)

/-! ### Step 4 -/

/-- The data of the theorem: exponents, and the bounds on the two edges. -/
structure Edges (T : ℂ → simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) (p₀ p₁ q₀ q₁ : ℝ≥0∞) (M₀ M₁ a : ℝ) :
    Prop where
  left : ∀ (f : simples μ) (y : ℝ), eLpNorm (T (y * I) f) q₀ ν ≤
    ENNReal.ofReal (M₀ * Real.exp (a * |y|)) * eLpNorm (f : X → ℂ) p₀ μ
  right : ∀ (f : simples μ) (y : ℝ), eLpNorm (T (1 + y * I) f) q₁ ν ≤
    ENNReal.ofReal (M₁ * Real.exp (a * |y|)) * eLpNorm (f : X → ℂ) p₁ μ

lemma left_mem (y : ℝ) : (y * I : ℂ) ∈ strip := by simp [strip]
lemma right_mem (y : ℝ) : (1 + y * I : ℂ) ∈ strip := by simp [strip]
lemma theta_mem {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) : (θ : ℂ) ∈ strip := by
  simp [strip, hθ.le, hθ'.le]

/-- Steps 1 to 3 for `‖f‖_p = ‖h‖_{q'} = 1`. -/
lemma pairing_one (hT : Admissible T) {p₀ p₁ p q₀ q₁ q₀' q₁' q' : ℝ≥0∞}
    [q₀.HolderConjugate q₀'] [q₁.HolderConjugate q₁'] {M₀ M₁ a θ : ℝ}
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (ha : 0 ≤ a) (hθ : 0 < θ) (hθ' : θ < 1)
    (hE : Edges T p₀ p₁ q₀ q₁ M₀ M₁ a) (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p)
    (hq₀' : 1 ≤ q₀') (hq₁' : 1 ≤ q₁') (hq' : 1 ≤ q')
    (hpr : p⁻¹.toReal = (1 - θ) * p₀⁻¹.toReal + θ * p₁⁻¹.toReal)
    (hqr : q'⁻¹.toReal = (1 - θ) * q₀'⁻¹.toReal + θ * q₁'⁻¹.toReal)
    {f : X → ℂ} (hf : f ∈ simples μ) (hf1 : eLpNorm f p μ = 1)
    {h : Y → ℂ} (hh : h ∈ simples ν) (hh1 : eLpNorm h q' ν = 1) :
    ‖∫ y, ap (T θ) f y * h y ∂ν‖ ≤ Real.exp (a * √(θ * (1 - θ))) * M₀ ^ (1 - θ) * M₁ ^ θ := by
  obtain ⟨α, β, hαβ, hr0, hr1⟩ := exponents hp₀ hp₁ hθ hθ' hpr hp
  obtain ⟨α', β', hαβ', hr0', hr1'⟩ := exponents hq₀' hq₁' hθ hθ' hqr hq'
  -- a bound on one edge
  have edge : ∀ (z : ℂ) (s t t' : ℝ≥0∞) (M : ℝ) [t.HolderConjugate t'], z ∈ strip → 0 ≤ M →
      1 ≤ s → 1 ≤ t' → Rel p s (α + β * z.re) → Rel q' t' (α' + β' * z.re) →
      (∀ f : simples μ, eLpNorm (T z f) t ν ≤ ENNReal.ofReal M * eLpNorm (f : X → ℂ) s μ) →
      ‖stripFun T hf hh α β α' β' z‖ ≤ M := by
    intro z s t t' M _ hz hM hs ht' h1 h2 hb
    obtain ⟨hm, he⟩ := stripFun_eq hT hf hh α β α' β' hz
    have hre : ∀ x y : ℝ, ((x : ℂ) + y * z).re = x + y * z.re := fun x y => by simp
    have hm' := comp_mem hh (phase_zero (α' + β' * z))
    have n1 := edge_norm hf hp hs hf1 (w := α + β * z) (by rw [hre]; exact h1) hm
    have n2 := edge_norm hh hq' ht' hh1 (w := α' + β' * z) (by rw [hre]; exact h2) hm'
    have h3 : ‖stripFun T hf hh α β α' β' z‖ₑ ≤ ENNReal.ofReal M := by
      rw [he]
      calc _ ≤ eLpNorm (ap (T z) fun x => phase (α + β * z) (f x)) t ν *
              eLpNorm (fun y => phase (α' + β' * z) (h y)) t' ν :=
            holder (ap_meas _ _) hm'.1.aestronglyMeasurable
        _ ≤ (ENNReal.ofReal M * 1) * 1 := by
            refine mul_le_mul' ?_ n2
            rw [ap_of _ hm]
            exact (hb ⟨_, hm⟩).trans (mul_le_mul_right n1 _)
        _ = _ := by rw [mul_one, mul_one]
    rw [← ofReal_norm] at h3
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp h3
  have key := growth (stripFun_good hT hf hh α β α' β') hM₀ hM₁ ha hθ hθ'
    (fun y => edge _ p₀ q₀ q₀' _ (left_mem y) (by positivity) hp₀ hq₀' (by simpa using hr0)
      (by simpa using hr0') fun f => hE.left f y)
    (fun y => edge _ p₁ q₁ q₁' _ (right_mem y) (by positivity) hp₁ hq₁' (by simpa using hr1)
      (by simpa using hr1') fun f => hE.right f y)
  rw [(stripFun_eq hT hf hh α β α' β' (theta_mem hθ hθ')).2] at key
  have e1 : (α : ℂ) + β * θ = 1 := by exact_mod_cast hαβ
  have e2 : (α' : ℂ) + β' * θ = 1 := by exact_mod_cast hαβ'
  simpa only [e1, e2, phase_one] using key

/-- If `f = 0` almost everywhere, then `T_θ f = 0` almost everywhere. -/
lemma of_norm_zero [SigmaFinite ν] (hT : Admissible T) {p₀ p₁ q₀ q₁ : ℝ≥0∞} {M₀ M₁ a θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (hE : Edges T p₀ p₁ q₀ q₁ M₀ M₁ a) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {f : X → ℂ} (hf : f ∈ simples μ) (h0 : f =ᵐ[μ] 0) : ap (T θ) f =ᵐ[ν] 0 := by
  have hz : ∀ s, eLpNorm f s μ = 0 := fun s => by rw [eLpNorm_congr_ae h0]; exact eLpNorm_zero
  have one : ∀ z : ℂ, ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * z = 1 := fun z => by simp
  -- `∫_B T_z f dν` as a function of `z`
  have hF : ∀ B, ∀ (hB : MeasurableSet B) (hBf : ν B < ∞), ∀ z ∈ strip,
      stripFun T hf (ind_mem hB hBf) 1 0 1 0 z = ∫ y in B, ap (T z) f y ∂ν := by
    intro B hB hBf z hz
    rw [(stripFun_eq hT hf (ind_mem hB hBf) 1 0 1 0 hz).2, ← integral_indicator hB]
    simp only [one, phase_one]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ B <;> simp [ind, hy]
  have hint : ∀ B, MeasurableSet B → ν B < ∞ → IntegrableOn (ap (T θ) f) B ν := by
    intro B hB hBf
    have hs := ap_sum (T θ) (vals hf) id (f := fun c => ind (f ⁻¹' {c}))
      fun c hc => ind_mem (fiber hf hc).1 (fiber hf hc).2
    rw [← comp_eq_sum hf (u := id) rfl] at hs
    refine Integrable.congr (integrable_finsetSum _ fun c hc => ?_)
      (ae_restrict_of_ae hs.2.symm)
    refine Integrable.const_mul ?_ _
    rw [ap_of _ (ind_mem (fiber hf hc).1 (fiber hf hc).2)]
    exact (hT _ _ (fiber hf hc).1 (fiber hf hc).2 hB hBf).1 _ (theta_mem hθ hθ')
  refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite hint fun B hB hBf => ?_
  rw [← hF B hB hBf _ (theta_mem hθ hθ'), ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- on the edges the integral is `0`
  have edge : ∀ (z : ℂ) (t : ℝ≥0∞) (C : ℝ≥0∞), z ∈ strip → 1 ≤ t →
      eLpNorm (T z ⟨f, hf⟩) t ν ≤ C * 0 → ‖stripFun T hf (ind_mem hB hBf) 1 0 1 0 z‖ = 0 := by
    intro z t C hz ht h
    rw [mul_zero, nonpos_iff_eq_zero, eLpNorm_eq_zero_iff (zero_lt_one.trans_le ht).ne'] at h
    rw [hF B hB hBf z hz, ap_of _ hf, integral_eq_zero_of_ae (ae_restrict_of_ae h), norm_zero]
  have key := growth (stripFun_good hT hf (ind_mem hB hBf) 1 0 1 0) (a := 0) hδ hδ le_rfl hθ hθ'
    (fun y => by
      rw [edge _ q₀ _ (left_mem y) hq₀ (by rw [← hz p₀]; exact hE.left ⟨f, hf⟩ y)]; positivity)
    (fun y => by
      rw [edge _ q₁ _ (right_mem y) hq₁ (by rw [← hz p₁]; exact hE.right ⟨f, hf⟩ y)]; positivity)
  rw [zero_mul, Real.exp_zero, one_mul, ← Real.rpow_add hδ, sub_add_cancel, Real.rpow_one] at key
  linarith

/-- The exponents in terms of real numbers. -/
lemma toReal_exponents {s s₀ s₁ : ℝ≥0∞} (h₀ : 1 ≤ s₀) (h₁ : 1 ≤ s₁) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1) (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    1 ≤ s ∧ s⁻¹.toReal = (1 - θ) * s₀⁻¹.toReal + θ * s₁⁻¹.toReal := by
  have hi : ∀ t : ℝ≥0∞, 1 ≤ t → t⁻¹ ≤ 1 := fun t ht => ENNReal.inv_le_one.mpr ht
  have hf : ∀ t : ℝ≥0∞, 1 ≤ t → t⁻¹ ≠ ∞ := fun t ht => ((hi t ht).trans_lt ENNReal.one_lt_top).ne
  constructor
  · rw [← ENNReal.inv_le_one, hs]
    calc _ ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 := by
          gcongr <;> [exact hi _ h₀; exact hi _ h₁]
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hθ.le]; simp
  · rw [hs, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _ h₀))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _ h₁)), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hθ.le]

lemma conj_toReal {q q' : ℝ≥0∞} [h : q.HolderConjugate q'] :
    q'⁻¹.toReal = 1 - q⁻¹.toReal := by
  have := congrArg ENNReal.toReal h.inv_add_inv_eq_one
  rw [ENNReal.toReal_add (by simpa using h.ne_zero) (by simpa using h.symm.ne_zero),
    ENNReal.toReal_one] at this
  linarith

lemma normalise {g : X → ℂ} {s : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (hg : eLpNorm g s μ = ENNReal.ofReal r) :
    eLpNorm (((r⁻¹ : ℝ) : ℂ) • g) s μ = 1 := by
  rw [eLpNorm_const_smul, hg, ← ofReal_norm, norm_real, Real.norm_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]

/-- **ana.interpolation.stein.proof** (Stein). The endpoints may be `1` or `∞`. The measure `μ`
need not be `σ`-finite. -/
theorem stein [SigmaFinite ν] (T : ℂ → simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ)) (hT : Admissible T)
    {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {M₀ M₁ a θ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (ha : 0 ≤ a) (hθ : 0 < θ) (hθ' : θ < 1)
    (h₀ : ∀ (f : simples μ) (y : ℝ), eLpNorm (T (y * I) f) q₀ ν ≤
      ENNReal.ofReal (M₀ * Real.exp (a * |y|)) * eLpNorm (f : X → ℂ) p₀ μ)
    (h₁ : ∀ (f : simples μ) (y : ℝ), eLpNorm (T (1 + y * I) f) q₁ ν ≤
      ENNReal.ofReal (M₁ * Real.exp (a * |y|)) * eLpNorm (f : X → ℂ) p₁ μ)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (f : simples μ) :
    eLpNorm (T θ f) q ν ≤
      ENNReal.ofReal (Real.exp (a * √(θ * (1 - θ))) * M₀ ^ (1 - θ) * M₁ ^ θ) *
        eLpNorm (f : X → ℂ) p μ := by
  obtain ⟨f, hf⟩ := f
  have hE : Edges T p₀ p₁ q₀ q₁ M₀ M₁ a := ⟨h₀, h₁⟩
  rw [← ap_of (T θ) hf]
  obtain ⟨hp1, hpr⟩ := toReal_exponents hp₀ hp₁ hθ hθ' hp
  obtain ⟨hq1, hqr⟩ := toReal_exponents hq₀ hq₁ hθ hθ' hq
  have c0 := ENNReal.HolderConjugate.conjExponent hq₀
  have c1 := ENNReal.HolderConjugate.conjExponent hq₁
  have c := ENNReal.HolderConjugate.conjExponent hq1
  have hqr' : q.conjExponent⁻¹.toReal =
      (1 - θ) * q₀.conjExponent⁻¹.toReal + θ * q₁.conjExponent⁻¹.toReal := by
    rw [@conj_toReal q _ c, @conj_toReal q₀ _ c0, @conj_toReal q₁ _ c1, hqr]; ring
  set K := Real.exp (a * √(θ * (1 - θ))) * M₀ ^ (1 - θ) * M₁ ^ θ with hK
  have hK0 : 0 < K := by positivity
  -- the bound for `‖f‖_p = 1`
  have hone : ∀ f ∈ simples μ, eLpNorm f p μ = 1 → eLpNorm (ap (T θ) f) q ν ≤ ENNReal.ofReal K := by
    intro f hf hf1
    refine norm_le_of_tests (q' := q.conjExponent) (K := K.toNNReal) (ap_meas _ _) fun h hh => ?_
    change _ ≤ ENNReal.ofReal K * _
    have hfin := (simple_memLp hh q.conjExponent).eLpNorm_lt_top.ne
    rcases eq_or_ne (eLpNorm h q.conjExponent ν) 0 with h0 | h0
    · rw [eLpNorm_eq_zero_iff c.symm.ne_zero] at h0
      rw [integral_eq_zero_of_ae (h0.mono fun y hy => by simp [hy])]; simp
    set r := (eLpNorm h q.conjExponent ν).toReal with hr
    have hr0 : 0 < r := ENNReal.toReal_pos h0 hfin
    have hre : eLpNorm h q.conjExponent ν = ENNReal.ofReal r := (ENNReal.ofReal_toReal hfin).symm
    have hb := pairing_one hT hM₀ hM₁ ha hθ hθ' hE hp₀ hp₁ hp1 c0.symm.one_le c1.symm.one_le
      c.symm.one_le hpr hqr' hf hf1 (Submodule.smul_mem _ (((r⁻¹ : ℝ) : ℂ)) hh) (normalise hr0 hre)
    have : ∫ y, ap (T θ) f y * (((r⁻¹ : ℝ) : ℂ) • h) y ∂ν =
        ((r⁻¹ : ℝ) : ℂ) * ∫ y, ap (T θ) f y * h y ∂ν := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr0] at hb
    rw [hre, ← ENNReal.ofReal_mul hK0.le, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hb)
  have hfin := (simple_memLp hf p).eLpNorm_lt_top.ne
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · rw [eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp1).ne'] at hf0
    rw [eLpNorm_congr_ae (of_norm_zero hT hθ hθ' hE hq₀ hq₁ hf hf0), eLpNorm_zero]
    exact zero_le
  · set r := (eLpNorm f p μ).toReal with hr
    have hr0 : 0 < r := ENNReal.toReal_pos hf0 hfin
    have hre : eLpNorm f p μ = ENNReal.ofReal r := (ENNReal.ofReal_toReal hfin).symm
    have hb := hone _ (Submodule.smul_mem _ (((r⁻¹ : ℝ) : ℂ)) hf) (normalise hr0 hre)
    rw [eLpNorm_congr_ae (ap_smul _ _ hf), eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hr0, mul_comm,
      ← div_eq_mul_inv, ENNReal.div_le_iff (by simpa using hr0) ENNReal.ofReal_ne_top] at hb
    show _ ≤ _ * eLpNorm f p μ
    rwa [hre]

/-- The last remark of the statement: a single operator, `a = 0`. The condition on the integrals
holds because `T 1_A` is in `L^{q₀}(ν)`. This is the theorem of Riesz and Thorin. -/
theorem rieszThorin [SigmaFinite ν] (T : simples μ →ₗ[ℂ] (Y →ₘ[ν] ℂ))
    {p₀ p₁ q₀ q₁ p q : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {M₀ M₁ θ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hθ : 0 < θ) (hθ' : θ < 1)
    (h₀ : ∀ f : simples μ, eLpNorm (T f) q₀ ν ≤ ENNReal.ofReal M₀ * eLpNorm (f : X → ℂ) p₀ μ)
    (h₁ : ∀ f : simples μ, eLpNorm (T f) q₁ ν ≤ ENNReal.ofReal M₁ * eLpNorm (f : X → ℂ) p₁ μ)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (f : simples μ) :
    eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (f : X → ℂ) p μ := by
  have hT : Admissible fun _ : ℂ => T := by
    intro A B hA hAf hB hBf
    refine ⟨fun _ _ => ?_, continuousOn_const, differentiableOn_const _, ?_⟩
    · have hm : MemLp (T ⟨ind A, ind_mem hA hAf⟩) q₀ ν :=
        (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hq₀).ne').2
          ((h₀ _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (simple_memLp (ind_mem hA hAf) p₀).eLpNorm_lt_top))
      have : IsFiniteMeasure (ν.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      exact (hm.restrict B).integrable hq₀
    · refine ⟨_, fun z _ => le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_)⟩
      positivity
  have := stein (fun _ => T) hT hp₀ hp₁ hq₀ hq₁ hM₀ hM₁ le_rfl hθ hθ'
    (fun f y => by simpa using h₀ f) (fun f y => by simpa using h₁ f) hp hq f
  simpa using this

end Arche.Lessons.Interpolation.Stein
