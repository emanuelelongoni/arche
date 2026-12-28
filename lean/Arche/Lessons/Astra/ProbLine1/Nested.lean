import Arche.Lessons.Astra.ProbLine1.Residual

noncomputable section
namespace Arche.Lessons.Astra.ProbLine1.Nested
open MeasureTheory ProbabilityTheory Module Shared Set
open scoped RealInnerProductSpace
variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

open Residual
open scoped Pointwise

variable {V W : Submodule ℝ E}

def gap (V W : Submodule ℝ E) := finrank ℝ W - finrank ℝ V
def gain (V W : Submodule ℝ E) (y : E) :=
  ‖W.starProjection y - V.starProjection y‖^2 / (gap V W : ℝ)
def test (V W : Submodule ℝ E) (y : E) := gain V W y / estimate W y

omit [MeasurableSpace E] [BorelSpace E] in
lemma pyth (h : V ≤ W) (y : E) :
    ‖y - V.starProjection y‖^2 = ‖y - W.starProjection y‖^2 +
      ‖W.starProjection y - V.starProjection y‖^2 := by
  have he := Submodule.starProjection_inner_eq_zero y _
    (W.sub_mem (W.starProjection_apply_mem y) (h (V.starProjection_apply_mem y)))
  rw [← sub_add_sub_cancel y (W.starProjection y) (V.starProjection y),
    norm_add_sq_real,he]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
lemma twice (h : V ≤ W) (y : E) :
    V.starProjection (W.starProjection y) = V.starProjection y :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) y

omit [MeasurableSpace E] [BorelSpace E] in
lemma difference (h : V ≤ W) (y : E) :
    (Vᗮ ⊓ W : Submodule ℝ E).starProjection y = W.starProjection y - V.starProjection y := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨by rw [← twice h y]; exact Submodule.sub_starProjection_mem_orthogonal _,
      W.sub_mem (W.starProjection_apply_mem y) (h (V.starProjection_apply_mem y))⟩
  · intro w hw
    rw [sub_sub_eq_add_sub,add_sub_right_comm,inner_add_left,
      Submodule.starProjection_inner_eq_zero _ w hw.2,
      (Submodule.mem_orthogonal V w).mp hw.1 _ (V.starProjection_apply_mem y),add_zero]

omit [MeasurableSpace E] [BorelSpace E] in
lemma dim (h : V ≤ W) : finrank ℝ (Vᗮ ⊓ W : Submodule ℝ E) = gap V W := by
  have := Submodule.finrank_add_inf_finrank_orthogonal h
  unfold gap
  omega

omit [MeasurableSpace E] [BorelSpace E] in
lemma expectation (h : V ≤ W) (hr : finrank ℝ V < finrank ℝ W)
    {μ : E} (hm : μ ∈ W) {σ : ℝ} {ε : Ω → E} (he : Errors P σ ε) :
    (∫ ω, gain V W (μ + ε ω) ∂P) =
      σ^2 + ‖μ - V.starProjection μ‖^2 / gap V W := by
  let D := (Vᗮ ⊓ W : Submodule ℝ E)
  have old := NewData.old Dᗮ he μ
  have ident (x : E) : x - Dᗮ.starProjection x = W.starProjection x - V.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val,sub_sub_cancel]
    exact difference h _
  have rank : (finrank ℝ E : ℝ) - finrank ℝ Dᗮ = (gap V W : ℝ) := by
    have d := D.finrank_add_finrank_orthogonal
    have t : finrank ℝ E = gap V W + finrank ℝ Dᗮ := by rw [← dim h]; exact d.symm
    rw [t,Nat.cast_add,add_sub_cancel_right]
  simp_rw [ident, Submodule.starProjection_eq_self_iff.mpr hm,rank] at old
  have hp : (0:ℝ) < gap V W := by exact_mod_cast Nat.sub_pos_of_lt hr
  unfold gain
  rw [integral_div,old]
  field_simp
  ring

lemma gaussian (h : V ≤ W) (hw : finrank ℝ W < finrank ℝ E)
    {μ : E} (hm : μ ∈ W) {σ : ℝ} (hs : 0 < σ)
    {Z : Ω → E} (hz : HasLaw Z (stdGaussian E) P) :
    let Y := fun ω => μ + σ • Z ω
    IndepFun (fun ω => gain V W (Y ω)) (fun ω => estimate W (Y ω)) P ∧
    (∀ᵐ ω ∂P, 0 < estimate W (Y ω)) ∧
    (μ ∈ V → HasLaw (fun ω => test V W (Y ω)) (fisher (gap V W) (df W)) P) := by
  intro Y
  obtain ⟨hi,_,hp⟩ := normal W hw hm hs hz
  have hh := hi.comp (show Measurable (fun x => ‖x - V.starProjection x‖^2 / (gap V W : ℝ))
    by fun_prop) measurable_id
  refine ⟨by simpa only [Function.comp_def,twice h,gain,id_eq,Y] using hh,hp,?_⟩
  intro hm0
  let D := (Vᗮ ⊓ W : Submodule ℝ E)
  have small : D ≤ W := inf_le_right
  have ind := (Split.indep hz W).comp
    (show Measurable (fun x => ‖D.starProjection x‖^2) by fun_prop)
    (show Measurable (fun x : E => ‖x‖^2) by fun_prop)
  simp only [Function.comp_def,twice small] at ind
  have l : HasLaw (fun ω => ‖D.starProjection (Z ω)‖^2) (chi (gap V W)) P := by
    rw [← dim h]
    exact Split.chi hz D
  have r : HasLaw (fun ω => ‖Wᗮ.starProjection (Z ω)‖^2) (chi (df W)) P := by
    have d : df W = finrank ℝ Wᗮ := by
      have := W.finrank_add_finrank_orthogonal
      unfold df
      omega
    rw [d]
    exact Split.chi hz Wᗮ
  refine (Laws.quotient l r ind
    (fun p => (p.1 / gap V W) / (p.2 / df W)) (by fun_prop)).congr ?_
  apply Filter.Eventually.of_forall
  intro ω
  have e : W.starProjection (Y ω) - V.starProjection (Y ω) = σ • D.starProjection (Z ω) := by
    unfold Y D
    rw [map_add,map_add,map_smul,map_smul,Submodule.starProjection_eq_self_iff.mpr hm,
      Submodule.starProjection_eq_self_iff.mpr hm0,add_sub_add_left_eq_sub,← smul_sub,
      difference h]
  dsimp only [test,gain]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_pow,scale W hm hs,
    mul_div_assoc,mul_div_assoc (σ^2) _ (df W : ℝ),mul_div_mul_left _ _ (by positivity : σ^2 ≠ 0)]

omit [MeasurableSpace E] [BorelSpace E] in
lemma single (h : V ≤ W) {a : E} (ha : a ∈ W) (hne : a ≠ 0)
    (hv : V = (ℝ ∙ a)ᗮ ⊓ W) :
    gap V W = 1 ∧ ∀ y, estimate W y ≠ 0 →
      test V W y = (⟪a,y⟫ / (Real.sqrt (estimate W y) * ‖a‖))^2 := by
  have e : Vᗮ ⊓ W = ℝ ∙ a := by
    rw [hv,Submodule.orthogonal_inf_orthogonal_inf_of_le ((Submodule.span_singleton_le_iff_mem a W).mpr ha)]
  have g : gap V W = 1 := by rw [← dim h,e,finrank_span_singleton hne]
  refine ⟨g,?_⟩
  intro y _
  have hp : 0 ≤ estimate W y := by unfold estimate; positivity
  have hn := norm_pos_iff.mpr hne
  rw [test,gain,g,← difference h]
  simp only [e]
  rw [Submodule.starProjection_singleton,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,div_pow,mul_pow, Real.sq_sqrt hp]
  norm_num
  field_simp

theorem nested (h : V ≤ W) (hr : finrank ℝ V < finrank ℝ W) (hw : finrank ℝ W < finrank ℝ E) :
    (∀ y : E, ‖y - V.starProjection y‖^2 = ‖y - W.starProjection y‖^2 +
      ‖W.starProjection y - V.starProjection y‖^2) ∧
    (∀ μ ∈ W, ∀ {σ : ℝ} {ε : Ω → E}, Errors P σ ε →
      (∫ ω, gain V W (μ + ε ω) ∂P) =
        σ^2 + ‖μ - V.starProjection μ‖^2 / gap V W ∧
      (∫ ω, estimate W (μ + ε ω) ∂P) = σ^2) ∧
    (∀ μ ∈ W, ∀ {σ : ℝ}, 0 < σ → ∀ {Z : Ω → E}, HasLaw Z (stdGaussian E) P →
      let Y := fun ω => μ + σ • Z ω
      IndepFun (fun ω => gain V W (Y ω)) (fun ω => estimate W (Y ω)) P ∧
      (∀ᵐ ω ∂P, 0 < estimate W (Y ω)) ∧
      (μ ∈ V → HasLaw (fun ω => test V W (Y ω)) (fisher (gap V W) (df W)) P)) ∧
    (∀ a ∈ W, a ≠ 0 → V = (ℝ ∙ a)ᗮ ⊓ W → gap V W = 1 ∧ ∀ y, estimate W y ≠ 0 →
      test V W y = (⟪a,y⟫ / (Real.sqrt (estimate W y) * ‖a‖))^2) :=
  ⟨pyth h,fun _ hm _ _ he => ⟨expectation h hr hm he,Residual.unbiased W hw hm he⟩,
    fun _ hm _ hs _ hz => gaussian h hw hm hs hz,fun _ ha hn hv => single h ha hn hv⟩

end Arche.Lessons.Astra.ProbLine1.Nested

