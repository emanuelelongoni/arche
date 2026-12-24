import Mathlib
import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.Vector

open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped ENNReal Real
namespace Arche.Lessons.GaussianVectors.Quadrant
open Shared
noncomputable section

/-- Step 1: in polar coordinates the density of a standard vector does not depend on the angle.
So an event that says only that the angle lies in `W` has a constant times the length of `W`. -/
lemma angle {E : Set (ℝ × ℝ)} {W : Set ℝ} (hE : MeasurableSet E) (hW : MeasurableSet W)
    (h : ∀ r ψ : ℝ, 0 < r → ψ ∈ Ioo (-π) π → ((r*Real.cos ψ,r*Real.sin ψ) ∈ E ↔ ψ ∈ W)) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) E =
      (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r*((2*π)⁻¹*Real.exp (-r^2/2)))) *
        volume (W ∩ Ioo (-π) π) := by
  have dens (r ψ : ℝ) : gaussianPDF 0 1 (r*Real.cos ψ) * gaussianPDF 0 1 (r*Real.sin ψ) =
      ENNReal.ofReal ((2*π)⁻¹*Real.exp (-r^2/2)) := by
    rw [gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    rw [mul_mul_mul_comm,← mul_inv,Real.mul_self_sqrt (by positivity),← Real.exp_add]
    congr 2
    linear_combination (-r^2/2)*(Real.cos_sq_add_sin_sq ψ)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _),withDensity_apply _ hE,← lintegral_indicator hE,
    ← Measure.volume_eq_prod,← lintegral_comp_polarCoord_symm]
  have step : EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • E.indicator
      (fun z => gaussianPDF 0 1 z.1*gaussianPDF 0 1 z.2) (polarCoord.symm p))
      (fun p => ENNReal.ofReal (p.1*((2*π)⁻¹*Real.exp (-p.1^2/2))) * W.indicator 1 p.2)
      polarCoord.target := by
    rintro ⟨r,ψ⟩ ⟨hr,hψ⟩
    have hr : 0 < r := hr
    have := h r ψ hr hψ
    simp only [polarCoord_symm_apply,smul_eq_mul]
    by_cases hw : ψ ∈ W
    · rw [indicator_of_mem (this.mpr hw),indicator_of_mem hw,dens,ENNReal.ofReal_mul hr.le]
      simp
    · rw [indicator_of_notMem (fun k => hw (this.mp k)),indicator_of_notMem hw]; simp
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet step]
  change ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, _ = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,lintegral_prod_mul
    (f := fun r : ℝ => ENNReal.ofReal (r*((2*π)⁻¹*Real.exp (-r^2/2)))) (by fun_prop) (measurable_one.indicator hW).aemeasurable,lintegral_indicator_one hW,
    Measure.restrict_apply hW]

/-- Step 1: the angle `Ψ` of a standard vector is uniformly distributed on `(-π,π)`. -/
lemma uniform {E : Set (ℝ × ℝ)} {W : Set ℝ} (hE : MeasurableSet E) (hW : MeasurableSet W)
    (h : ∀ r ψ : ℝ, 0 < r → ψ ∈ Ioo (-π) π → ((r*Real.cos ψ,r*Real.sin ψ) ∈ E ↔ ψ ∈ W)) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) E =
      volume (W ∩ Ioo (-π) π) / ENNReal.ofReal (2*π) := by
  have all := angle (E := univ) (W := univ) .univ .univ (by simp)
  rw [measure_univ,univ_inter,Real.volume_Ioo,show π - -π = 2*π by ring] at all
  rw [angle hE hW h,ENNReal.eq_inv_of_mul_eq_one_left all.symm,ENNReal.div_eq_inv_mul]

/-- Step 2: the wedge `cos Ψ > 0`, `sin(Ψ+θ) > 0`. -/
lemma wedge {θ ψ : ℝ} (hθ : θ ∈ Icc (-(π/2)) (π/2)) (hψ : ψ ∈ Ioo (-π) π) :
    (0 < Real.cos ψ ∧ 0 < Real.sin (ψ+θ)) ↔ ψ ∈ Ioo (-θ) (π/2) := by
  obtain ⟨t1,t2⟩ := hθ
  obtain ⟨p1,p2⟩ := hψ
  constructor
  · rintro ⟨c,s⟩
    have a : ψ < π/2 := by
      by_contra! k
      exact absurd c (Real.cos_nonpos_of_pi_div_two_le_of_le k (by linarith)).not_gt
    have b : -(π/2) < ψ := by
      by_contra! k
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -ψ) (by linarith) (by linarith)
      rw [Real.cos_neg] at this
      exact absurd c this.not_gt
    refine ⟨?_,a⟩
    by_contra! k
    exact absurd s (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)).not_gt
  · rintro ⟨a,b⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith,b⟩,
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- x.prob.gaussian.quadrant.solution. `(X,Y)` is any Gaussian vector with mean 0, variances 1
and the covariance `ρ`; then `|ρ| ≤ 1`, and `ρ = ±1` is allowed. -/
theorem quadrant [IsProbabilityMeasure P] (mX : Measurable X) (mY : Measurable Y)
    (g : ∃ μ C, IsGauss μ C (P.map fun ω => ![X ω,Y ω])) (x0 : ∫ ω, X ω ∂P = 0)
    (y0 : ∫ ω, Y ω ∂P = 0) (xx : ∫ ω, X ω^2 ∂P = 1) (yy : ∫ ω, Y ω^2 ∂P = 1) {ρ : ℝ}
    (xy : ∫ ω, X ω*Y ω ∂P = ρ) :
    |ρ| ≤ 1 ∧ P.real {ω | 0 < X ω ∧ 0 < Y ω} = 1/4+Real.arcsin ρ/(2*π) ∧
      (P.real {ω | 0 < X ω ∧ 0 < Y ω} = 1/3 ↔ ρ = 1/2) := by
  have mp : Measurable fun ω => ![X ω,Y ω] := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i <;> simpa
  obtain ⟨μ,C,g⟩ := g
  obtain ⟨_,_,L,m,c⟩ := Vector.vector.1.2 _ _ _ g
  have co (i : Fin 2) : MemLp (fun ω => ![X ω,Y ω] i) 2 P :=
    (memLp_map_measure_iff (g := fun x : Fin 2 → ℝ => x i)
      (measurable_pi_apply i).aestronglyMeasurable mp.aemeasurable).mp (L i)
  have hμ : μ = 0 := by
    funext i
    rw [← m,integral_map mp.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    fin_cases i <;> simpa
  subst hμ
  have hC : C = !![1,ρ;ρ,1] := by
    ext i j
    rw [← c,integral_map mp.aemeasurable (by
      apply Measurable.aestronglyMeasurable; fun_prop)]
    fin_cases i <;> fin_cases j <;> simp [← pow_two,xx,yy,xy]
    simpa [mul_comm] using xy
  subst hC
  -- `|E(XY)| ≤ 1`
  have le : |ρ| ≤ 1 := by
    have iX : Integrable (fun ω => X ω^2) P := (co 0).integrable_sq
    have iY : Integrable (fun ω => Y ω^2) P := (co 1).integrable_sq
    have iXY : Integrable (fun ω => X ω*Y ω) P := (co 0).integrable_mul (co 1)
    have iS : Integrable (fun ω => X ω^2+Y ω^2) P := iX.add iY
    have a : 0 ≤ ∫ ω, (X ω^2+Y ω^2+2*(X ω*Y ω)) ∂P :=
      integral_nonneg fun ω => by change (0:ℝ) ≤ _; nlinarith [sq_nonneg (X ω+Y ω)]
    have b : 0 ≤ ∫ ω, (X ω^2+Y ω^2-2*(X ω*Y ω)) ∂P :=
      integral_nonneg fun ω => by change (0:ℝ) ≤ _; nlinarith [sq_nonneg (X ω-Y ω)]
    rw [integral_add iS (iXY.const_mul 2),integral_add iX iY,integral_const_mul,
      xx,yy,xy] at a
    rw [integral_sub iS (iXY.const_mul 2),integral_add iX iY,integral_const_mul,
      xx,yy,xy] at b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨l1,l2⟩ := abs_le.mp le
  set θ := Real.arcsin ρ
  have hθ : θ ∈ Icc (-(π/2)) (π/2) := Real.arcsin_mem_Icc ρ
  have sθ : Real.sin θ = ρ := Real.sin_arcsin l1 l2
  -- the pair `(Z₁, Z₁ sin θ + Z₂ cos θ)` has the law of `(X,Y)`
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;Real.sin θ,Real.cos θ]
  have cov : A * Aᵀ = !![1,ρ;ρ,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.mul_apply,sθ]
    rw [← sθ]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have law := Vector.of_std (0 : Fin 2 → ℝ) A
  rw [cov] at law
  have same := Vector.unique g law
  have mQ : MeasurableSet {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1} :=
    (measurableSet_lt (by fun_prop) (by fun_prop) : MeasurableSet {x : Fin 2 → ℝ | 0 < x 0}).inter
      (measurableSet_lt (by fun_prop) (by fun_prop) : MeasurableSet {x : Fin 2 → ℝ | 0 < x 1})
  let E : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.1*Real.sin θ+z.2*Real.cos θ}
  have mE : MeasurableSet E :=
    (measurableSet_lt (by fun_prop) (by fun_prop) : MeasurableSet {z : ℝ × ℝ | 0 < z.1}).inter
      (measurableSet_lt (by fun_prop) (by fun_prop) :
        MeasurableSet {z : ℝ × ℝ | 0 < z.1*Real.sin θ+z.2*Real.cos θ})
  have prob : P {ω | 0 < X ω ∧ 0 < Y ω} = ((gaussianReal 0 1).prod (gaussianReal 0 1)) E := by
    have a : P {ω | 0 < X ω ∧ 0 < Y ω} =
        (P.map fun ω => ![X ω,Y ω]) {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1} := by
      rw [Measure.map_apply mp mQ]; simp
    rw [a,same,Measure.map_apply (by fun_prop) mQ,
      ← (measurePreserving_piFinTwo fun _ : Fin 2 => gaussianReal 0 1).measure_preimage
        mE.nullMeasurableSet]
    congr 1; ext z
    simp [E,A,dotProduct,Fin.sum_univ_two,mul_comm]
  have sub : Ioo (-θ) (π/2) ⊆ Ioo (-π) π := fun x hx =>
    ⟨by linarith [hx.1,hθ.2,Real.pi_pos],by linarith [hx.2,Real.pi_pos]⟩
  have value : P.real {ω | 0 < X ω ∧ 0 < Y ω} = 1/4+θ/(2*π) := by
    rw [Measure.real,prob,uniform (W := Ioo (-θ) (π/2)) mE measurableSet_Ioo]
    · rw [inter_eq_left.mpr sub,Real.volume_Ioo,ENNReal.toReal_div,
        ENNReal.toReal_ofReal (by linarith [hθ.1]),ENNReal.toReal_ofReal (by positivity)]
      field_simp; ring
    · intro r ψ hr hψ
      rw [← wedge hθ hψ,Real.sin_add]
      change (0 < r*Real.cos ψ ∧ 0 < r*Real.cos ψ*Real.sin θ+r*Real.sin ψ*Real.cos θ) ↔ _
      rw [show r*Real.cos ψ*Real.sin θ+r*Real.sin ψ*Real.cos θ =
        r*(Real.sin ψ*Real.cos θ+Real.cos ψ*Real.sin θ) by ring,mul_pos_iff_of_pos_left hr,
        mul_pos_iff_of_pos_left hr]
  refine ⟨le,value,?_⟩
  rw [value]
  have six : (1/4+θ/(2*π) = 1/3) ↔ θ = π/6 := by
    have := Real.pi_pos
    constructor
    · intro h; field_simp at h; linarith
    · intro h; rw [h]; field_simp; norm_num
  rw [six]
  constructor
  · intro h; rw [← sθ,h,Real.sin_pi_div_six]
  · intro h
    simp only [θ]
    rw [h,← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
end
end Arche.Lessons.GaussianVectors.Quadrant
