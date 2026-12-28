import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Angles
import Arche.Lessons.VectorFields.Rotation
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Tilt
noncomputable section
open Set Filter Topology Arche.Lessons.VectorFields.Rotation
open scoped Real

lemma lift {a b : ℝ} (ha : a < 0) (hb : 1 < b) (v : ℝ → ℂ)
    (h : ∀ t ∈ Icc a b, DifferentiableAt ℝ v t ∧ v t ≠ 0) :
    ∃ θ, Angle v (Icc a b) θ ∧ ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ θ t := by
  obtain ⟨θ,c,e⟩ := pathAngle (c := v) (a := a) (b := b)
    (fun x hx => (h x hx).1.continuousAt.continuousWithinAt) (fun x hx => (h x hx).2)
  refine ⟨θ,⟨c,e⟩,?_⟩
  intro t ht
  have m : Icc a b ∈ 𝓝 t := Icc_mem_nhds (ha.trans_le ht.1) (ht.2.trans_lt hb)
  let f (x : ℝ) := v x / (‖v x‖ : ℂ) / Complex.exp (θ t * Complex.I)
  have rel (x) (hx : x ∈ Icc a b) :
      f x = Complex.exp (((θ x - θ t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub]
    have ne : (‖v x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (h x hx).2
    unfold f
    congr 1
    exact (div_eq_iff ne).mpr ((e x hx).trans (mul_comm _ _))
  have tt := mem_of_mem_nhds m
  obtain ⟨dv,nv⟩ := h t tt
  have df : DifferentiableAt ℝ f t :=
    (dv.div (Complex.ofRealCLM.differentiableAt.comp t (dv.norm ℂ nv))
      (by change (‖v t‖ : ℂ) ≠ 0; exact_mod_cast norm_ne_zero_iff.mpr nv)).div_const _
  have sl : f t ∈ Complex.slitPlane := by simp [rel t tt]
  have dl := (Complex.differentiableAt_log sl).restrictScalars ℝ
  have dc : DifferentiableAt ℝ (fun x => (Complex.log (f x)).im + θ t) t :=
    (Complex.imCLM.differentiableAt.comp t (dl.comp t df)).add_const _
  apply dc.congr_of_eventuallyEq
  have ct := (c.continuousAt m).sub_const (θ t)
  filter_upwards [m,ct.eventually (Ioo_mem_nhds
    (show -π < θ t - θ t by simp [Real.pi_pos]) (show θ t - θ t < π by simp [Real.pi_pos]))] with x hx hθ
  have im : (((θ x - θ t : ℝ) : ℂ) * Complex.I).im = θ x - θ t := by simp
  rw [rel x hx, Complex.log_exp (by rw [im]; exact hθ.1) (by rw [im]; exact hθ.2.le), im,sub_add_cancel]

/-- Almost every choice of a vertical direction works simultaneously. -/
theorem rotate {ι : Type} [Finite ι] {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    (v : ι → ℝ → ℂ) (h : ∀ i, ∀ t ∈ Icc a b, DifferentiableAt ℝ (v i) t ∧ v i t ≠ 0) :
    ∀ᵐ α : ℝ, ∀ i, {x ∈ Icc (0:ℝ) 1 |
      (Complex.I * (v i x / Complex.exp (α * Complex.I))).re = 0}.Finite := by
  choose θ e d using fun i => lift ha hb (v i) (h i)
  filter_upwards [Angles.directions θ d] with α hα
  intro i
  apply (hα i).subset
  rintro x ⟨hx,zero⟩
  refine ⟨hx,?_⟩
  have hm : x ∈ Icc a b := ⟨ha.le.trans hx.1,hx.2.trans hb.le⟩
  have eq : v i x / Complex.exp (α * Complex.I) =
      (‖v i x‖ : ℂ) * Complex.exp (((θ i x - α : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,← mul_div_assoc]
    exact congrArg (fun z => z / Complex.exp (α * Complex.I)) ((e i).2 x hm)
  rw [eq] at zero
  simp only [Complex.mul_re, Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub, neg_eq_zero, Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_im,add_zero] at zero
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp
    ((mul_eq_zero.mp zero).resolve_left (norm_ne_zero_iff.mpr (h i x hm).2))
  exact ⟨k, by linarith⟩
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Tilt
