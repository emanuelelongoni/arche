import Arche.Lessons.Packing.Slices

open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E S σ)
open Arche.Lessons.Packing.Slices
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Cap

private theorem by_polynomials {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-1:ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-1:ℝ) 1)
    (h : ∀ p : Polynomial ℝ, (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  let δ := ε / (μ.real univ + ν.real univ + 1)
  have hm := measureReal_nonneg (μ := μ) (s := univ)
  have hn := measureReal_nonneg (μ := ν) (s := univ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn δ hd
  have near (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hr : ∀ᵐ x ∂ρ, x ∈ Icc (-1:ℝ) 1) :
      dist (∫ x, p.eval x ∂ρ) (∫ x, f x ∂ρ) ≤ ρ.real univ * δ := by
    have hb : ∀ᵐ x ∂ρ, ‖p.eval x - f x‖ ≤ δ := hr.mono fun x hx => (hp x hx).le
    have hi : Integrable (fun x => p.eval x - f x) ρ :=
      (integrable_const δ).mono' (by fun_prop) hb
    have hf : Integrable f ρ := f.integrable (μ := ρ)
    have hpi : Integrable (fun x => p.eval x) ρ := by simpa [Pi.add_def] using hi.add hf
    rw [dist_eq_norm, ← integral_sub hpi hf]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hi.norm (integrable_const δ) hb).trans (by simp))
  have hm' := near μ hμ
  rw [h p,dist_comm] at hm'
  refine (dist_triangle _ _ _).trans ((add_le_add hm' (near ν hν)).trans ?_)
  have he : δ * (μ.real univ + ν.real univ + 1) = ε :=
    div_mul_cancel₀ _ (by positivity)
  linarith


private theorem proj (a : E 3) (ha : ‖a‖ = 1) :
    (σ 3).map (fun θ : S 3 => ⟪a,θ.val⟫) =
      ENNReal.ofReal (ratio (le_refl 3)) • volume.restrict (Icc (-1:ℝ) 1) := by
  have hm : Measurable (fun θ : S 3 => ⟪a,θ.val⟫) := by fun_prop
  have : IsFiniteMeasure (ENNReal.ofReal (ratio (le_refl 3)) •
      (volume : Measure ℝ).restrict (Icc (-1:ℝ) 1)) := by
    constructor
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply by_polynomials
  · rw [ae_map_iff (p := fun x => x ∈ Icc (-1:ℝ) 1) hm.aemeasurable measurableSet_Icc]
    exact ae_of_all _ fun θ => abs_le.mp (by simpa [ha,norm_eq_of_mem_sphere θ] using abs_real_inner_le_norm a θ.val)
  · exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  · intro p
    rw [integral_map hm.aemeasurable (by fun_prop),slice le_rfl ha p, L_eq,
      integral_smul_measure, ENNReal.toReal_ofReal (ratio_pos le_rfl).le,
      intervalIntegral.integral_of_le (by norm_num),integral_Icc_eq_integral_Ioc]
    norm_num [weight]

private theorem area_cut (a : E 3) (ha : ‖a‖ = 1) (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) :
    (σ 3).real {θ : S 3 | ⟪a,θ.val⟫ ≤ b} = (σ 3).real univ / 2 * (b + 1) := by
  have hm : Measurable (fun θ : S 3 => ⟪a,θ.val⟫) := by fun_prop
  have hr : ratio (le_refl 3) = (σ 3).real univ / 2 := by
    rw [ratio, L_eq]
    norm_num [weight]
  have hs : Iic b ∩ Icc (-1:ℝ) 1 = Icc (-1:ℝ) b := by
    ext t; simp only [mem_inter_iff,mem_Iic,mem_Icc]; grind
  change (σ 3).real ((fun θ : S 3 => ⟪a,θ.val⟫) ⁻¹' Iic b) = _
  rw [measureReal_def, ← Measure.map_apply hm measurableSet_Iic, proj a ha,smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic,hs,Real.volume_Icc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (ratio_pos le_rfl).le, ENNReal.toReal_ofReal (sub_nonneg.mpr hb.1),
    hr,sub_neg_eq_add]


/-- Area on a sphere of radius t, using unit directions with surface measure σ. -/
def area (x : E 3) (t : ℝ) (A : Set (E 3)) :=
  t^2 * (σ 3).real {θ : S 3 | x + t • θ.val ∈ A}

theorem m4 (x : E 3) (hx : ‖x‖ = 3) (t : ℝ) :
    (2 ≤ t → t ≤ 4 →
      area x t (sphere x t ∩ closedBall 0 1) / area x t (sphere x t) =
        (1 - (t-3)^2) / (12*t)) ∧
    (t < 2 ∨ 4 < t → Disjoint (sphere x t) (closedBall 0 1)) := by
  constructor
  · intro h2 h4
    have ht : 0 < t := by linarith
    let b := -(t^2+8)/(6*t)
    have hb : b ∈ Icc (-1:ℝ) 1 := by
      unfold b
      constructor
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    let a : E 3 := (1/3:ℝ) • x
    have ha : ‖a‖ = 1 := by rw [norm_smul,hx]; norm_num
    have hs (θ : S 3) : x + t • θ.val ∈ sphere x t := by
      rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,
        norm_eq_of_mem_sphere, Real.norm_of_nonneg ht.le,mul_one]
    have he : {θ : S 3 | x + t • θ.val ∈ sphere x t ∩ closedBall 0 1} =
        {θ : S 3 | ⟪a,θ.val⟫ ≤ b} := by
      ext θ
      simp only [mem_ofPred_eq,mem_inter_iff,hs,true_and,mem_closedBall_zero_iff]
      have hn : ‖x + t • θ.val‖^2 = 9 + 2*t*⟪x,θ.val⟫ + t^2 := by
        rw [norm_add_sq_real,hx,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le,
          norm_eq_of_mem_sphere]
        ring
      unfold a b
      rw [real_inner_smul_left, le_div_iff₀ (by positivity)]
      constructor <;> intro h <;> nlinarith [norm_nonneg (x+t • θ.val)]
    have hu : {θ : S 3 | x + t • θ.val ∈ sphere x t} = univ := Set.eq_univ_of_forall hs
    rw [area,area,he,hu,area_cut a ha b hb]
    have hpos := area_pos (le_refl 3)
    unfold b
    field_simp
    ring
  · intro h
    rw [Set.disjoint_left]
    intro y hy hz
    rw [mem_sphere] at hy
    rw [mem_closedBall_zero_iff] at hz
    have hu := dist_triangle y 0 x
    have hl := dist_triangle 0 y x
    rw [dist_zero_right,dist_zero_left,hx,hy] at hu
    rw [dist_zero_left,dist_zero_left,hx,hy] at hl
    rcases h with h|h <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Cap
end
