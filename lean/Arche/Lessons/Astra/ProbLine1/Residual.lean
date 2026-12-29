import Arche.Lessons.Astra.ProbLine1.Laws
import Arche.Lessons.Astra.ProbLine1.Split
import Arche.Lessons.Astra.ProbLine1.Markov
import Arche.Lessons.Astra.ProbLine1.NewData

noncomputable section
namespace Arche.Lessons.Astra.ProbLine1.Residual
open MeasureTheory ProbabilityTheory Module Shared Set
open scoped RealInnerProductSpace
variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]


def df (W : Submodule ℝ E) := finrank ℝ E - finrank ℝ W
def estimate (W : Submodule ℝ E) (y : E) := ‖y - W.starProjection y‖^2 / (df W : ℝ)

omit [MeasurableSpace E] [BorelSpace E] in
lemma unbiased (W : Submodule ℝ E) (hw : finrank ℝ W < finrank ℝ E)
    {μ : E} (hm : μ ∈ W) {σ : ℝ} {ε : Ω → E} (h : Errors P σ ε) :
    (∫ ω, estimate W (μ + ε ω) ∂P) = σ^2 := by
  have hd : 0 < (df W : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hw
  unfold estimate
  rw [integral_div,NewData.old W h,Submodule.starProjection_eq_self_iff.mpr hm,
    sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,div_eq_iff hd.ne',
    df,Nat.cast_sub hw.le,mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
lemma scale (W : Submodule ℝ E) {μ : E} (hm : μ ∈ W)
    {σ : ℝ} (hs : 0 < σ) (z : E) :
    estimate W (μ + σ • z) = σ^2 * ‖Wᗮ.starProjection z‖^2 / (df W : ℝ) := by
  rw [estimate,map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr hm,
    add_sub_add_left_eq_sub,← smul_sub,← Submodule.starProjection_orthogonal_val,
    norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_pow]

lemma normal (W : Submodule ℝ E) (hw : finrank ℝ W < finrank ℝ E)
    {μ : E} (hm : μ ∈ W) {σ : ℝ} (hs : 0 < σ)
    {Z : Ω → E} (hz : HasLaw Z (stdGaussian E) P) :
    let Y := fun ω => μ + σ • Z ω
    let s2 := fun ω => estimate W (Y ω)
    IndepFun (fun ω => W.starProjection (Y ω)) s2 P ∧
    HasLaw (fun ω => (df W : ℝ)*s2 ω/σ^2) (chi (df W)) P ∧
    ∀ᵐ ω ∂P, 0 < s2 ω := by
  intro Y s2
  have hd : 0 < (df W : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hw
  have dim : finrank ℝ Wᗮ = df W := by
    have := W.finrank_add_finrank_orthogonal
    unfold df
    omega
  have law : HasLaw (fun ω => ‖Wᗮ.starProjection (Z ω)‖^2) (chi (df W)) P := by
    rw [← dim]
    exact Split.chi hz Wᗮ
  have e (ω) : s2 ω = σ^2 * ‖Wᗮ.starProjection (Z ω)‖^2 / (df W : ℝ) :=
    scale W hm hs _
  refine ⟨?_,law.congr (Filter.Eventually.of_forall fun ω => ?_),?_⟩
  · have hh := (Split.indep hz W).comp
      (show Measurable (fun x : E => μ + σ • x) by fun_prop)
      (show Measurable (fun x : E => σ^2 * ‖x‖^2 / (df W : ℝ)) by fun_prop)
    simpa only [s2,Y,map_add,map_smul,Submodule.starProjection_eq_self_iff.mpr hm,
      scale W hm hs,Function.comp_def] using hh
  · simp only [e]
    field_simp
  · have q := Laws.chiPos (show 0 < df W from Nat.sub_pos_of_lt hw)
    rw [← law.map_eq] at q
    filter_upwards [ae_of_ae_map law.aemeasurable q] with ω ho
    rw [e]
    exact div_pos (mul_pos (sq_pos_of_pos hs) ho) hd

lemma pivot {X : F →ₗ[ℝ] E} (hw : finrank ℝ X.range < finrank ℝ E)
    {σ : ℝ} (hs : 0 < σ) {Z : Ω → E} (hz : HasLaw Z (stdGaussian E) P)
    {a : E} (ha : a ∈ X.range) {l : F} (hl : X.adjoint a = l) (hn : l ≠ 0)
    (β : F) (b : Ω → F)
    (hb : ∀ ω, X (b ω) = X.range.starProjection (X β + σ • Z ω)) :
    let s := fun ω => Real.sqrt (estimate X.range (X β + σ • Z ω))
    let T := fun ω => (⟪l,b ω⟫ - ⟪l,β⟫) / (s ω * ‖a‖)
    HasLaw T (student (df X.range)) P ∧
    ∀ (α c : ℝ), 0 < α → α < 1 → (student (df X.range)).real (Icc (-c) c) = 1-α →
      P.real {ω | ⟪l,β⟫ ∈ Icc (⟪l,b ω⟫ - c*s ω*‖a‖) (⟪l,b ω⟫ + c*s ω*‖a‖)} = 1-α := by
  intro s T
  let W := X.range
  have hm : X β ∈ W := LinearMap.mem_range_self X β
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr (by rintro rfl; simp at hl; exact hn hl.symm)
  have hd : 0 < (df W : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hw
  let u := ‖a‖⁻¹ • a
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hp.ne']
  have um : u ∈ W := W.smul_mem _ ha
  have huZ := Laws.standard hz u hu
  obtain ⟨_,_,hp2⟩ := normal W hw hm hs hz
  have hT : HasLaw T (student (df W)) P := by
    have ind := (Split.indep hz W).comp
      (show Measurable (fun x : E => ⟪u,x⟫) by fun_prop)
      (show Measurable (fun x : E => ‖x‖^2) by fun_prop)
    have dim : finrank ℝ Wᗮ = df W := by
      have := W.finrank_add_finrank_orthogonal
      unfold df
      omega
    have hzq : HasLaw (fun ω => ‖Wᗮ.starProjection (Z ω)‖^2) (chi (df W)) P := by
      rw [← dim]
      exact Split.chi hz Wᗮ
    have eq (z : E) : ⟪u,W.starProjection z⟫ = ⟪u,z⟫ := by
      rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr um]
    simp only [Function.comp_def,eq] at ind
    refine (Laws.quotient huZ hzq ind
      (fun p => p.1 / Real.sqrt (p.2 / df W)) (by fun_prop)).congr ?_
    apply Filter.Eventually.of_forall
    intro ω
    have he : ⟪l,β⟫ = ⟪a,X β⟫ := by rw [← hl,LinearMap.adjoint_inner_left]
    have se : s ω = σ * Real.sqrt (‖Wᗮ.starProjection (Z ω)‖^2 / df W) := by
      unfold s
      rw [scale W hm hs,mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
    dsimp only [T]
    rw [Markov.fit ha hl (hb ω),he,inner_add_right,add_sub_cancel_left,se,
      real_inner_smul_right,show u = ‖a‖⁻¹ • a from rfl,real_inner_smul_left]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  refine ⟨hT,fun α c _ _ hc => ?_⟩
  rw [← hc]
  have e := hT.measureReal_eq (p := fun x => x ∈ Icc (-c) c) measurableSet_Icc
  refine (measureReal_congr ?_).trans e
  filter_upwards [hp2] with ω ho
  have sp : 0 < s ω := Real.sqrt_pos.mpr ho
  simp only [mem_Icc,T,le_div_iff₀ (mul_pos sp hp),div_le_iff₀ (mul_pos sp hp)]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]

theorem residual (W : Submodule ℝ E) (hw : finrank ℝ W < finrank ℝ E) :
    (∀ μ ∈ W, ∀ {σ : ℝ} {ε : Ω → E}, Errors P σ ε →
      (∫ ω, estimate W (μ + ε ω) ∂P) = σ^2) ∧
    (∀ μ ∈ W, ∀ (σ : ℝ), 0 < σ → ∀ Z : Ω → E, HasLaw Z (stdGaussian E) P →
    let Y := fun ω => μ + σ • Z ω
    let s2 := fun ω => estimate W (Y ω)
    IndepFun (fun ω => W.starProjection (Y ω)) s2 P ∧
    HasLaw (fun ω => (df W : ℝ)*s2 ω/σ^2) (chi (df W)) P ∧
    ∀ᵐ ω ∂P, 0 < s2 ω) ∧
    ∀ (X : F →ₗ[ℝ] E), X.range = W → ∀ σ : ℝ, 0 < σ → ∀ Z : Ω → E,
    HasLaw Z (stdGaussian E) P → ∀ a ∈ W, ∀ l : F, X.adjoint a = l → l ≠ 0 →
    ∀ (β : F) (b : Ω → F), (∀ ω, X (b ω) = X.range.starProjection (X β + σ • Z ω)) →
    let s := fun ω => Real.sqrt (estimate X.range (X β + σ • Z ω))
    let T := fun ω => (⟪l,b ω⟫ - ⟪l,β⟫) / (s ω * ‖a‖)
    HasLaw T (student (df X.range)) P ∧
    ∀ (α c : ℝ), 0 < α → α < 1 → (student (df X.range)).real (Icc (-c) c) = 1-α →
      P.real {ω | ⟪l,β⟫ ∈ Icc (⟪l,b ω⟫ - c*s ω*‖a‖) (⟪l,b ω⟫ + c*s ω*‖a‖)} = 1-α := by
  refine ⟨fun _ hm _ _ h => unbiased W hw hm h,fun _ hm _ hs _ hz => normal W hw hm hs hz,?_⟩
  rintro X rfl σ hs Z hz a ha l hl hn β b hb
  exact pivot hw hs hz ha hl hn β b hb

end Arche.Lessons.Astra.ProbLine1.Residual

