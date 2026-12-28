import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RoundCharts

/-! Record a chosen chart circle by two smooth embedded semicircles. The endpoints are the only possible common points, and the two traces cover the entire rim. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RimArcs

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open Real (pi)
open Complex (I exp ofReal)
def direction (b : Bool) : ℝ := if b then 1 else -1
lemma dne (b) : direction b ≠ 0 := by cases b <;> simp [direction]

def z (r : ℝ) (b : Bool) (t : ℝ) : ℂ :=
  (r : ℂ) * exp ((↑(direction b * t) : ℂ) * I)
lemma length {r} (h : 0 < r) (b t) : ‖z r b t‖ = r := by
  rw [z,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg h.le]
lemma smooth (r b) : ContDiff ℝ ∞ (z r b) := by
  have cr : ContDiff ℝ ∞ (fun t : ℝ => (↑(direction b * t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (cr.mul contDiff_const).cexp

lemma regular {r} (h : 0 < r) (b t) : Injective (fderiv ℝ (z r b) t) := by
  let v := (r : ℂ) * (exp ((↑(direction b * t) : ℂ) * I) * ((direction b : ℂ) * I))
  have dv : HasDerivAt (z r b) v t := by
    simpa only [mul_one] using!
      (((((hasDerivAt_id' t).const_mul (direction b)).ofReal_comp.mul_const I).cexp).const_mul
        (r:ℂ))
  have v0 : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (mul_ne_zero
    (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (dne b)) Complex.I_ne_zero))
  rw [dv.hasFDerivAt.fderiv]
  intro a c e
  change a • v = c • v at e
  exact smul_left_injective ℝ v0 e

lemma re (r b t) : (z r b t).re = r * Real.cos t := by
  simp only [z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re]
  cases b <;> simp [direction]
lemma inj {r} (h : 0 < r) (b) : InjOn (z r b) (Icc 0 pi) := by
  intro t ht u hu e
  exact Real.strictAntiOn_cos.injOn ht hu (mul_left_cancel₀ h.ne'
    ((re r b t).symm.trans ((congrArg Complex.re e).trans (re r b u))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M] (D : Round M)

lemma in_chart (b t) : z D.r b t ∈ D.c.target :=
  D.sub (mem_closedBall_zero_iff.mpr (length D.pos _ _).le)

def arc (b : Bool) : Curve M where
  a := 0
  b := pi
  ab := Real.pi_pos
  f := D.c.symm ∘ z D.r b
  smooth _ _ := Eventually.of_forall fun t => VerticalEdges.lift D.c (in_chart D b t)
    (smooth _ _).contDiffAt (regular D.pos b t)
  inj := D.c.symm.injOn.comp (inj D.pos b) (fun _ _ => in_chart D _ _)

lemma on_rim (b : Bool) : (arc D b).trace ⊆ D.rim := by
  rintro _ ⟨t,_,rfl⟩
  refine ⟨mem_source _ (in_chart D b t),?_⟩
  change ‖D.c (D.c.symm (z D.r b t))‖ = D.r
  rw [right_inv _ (in_chart D b t),length D.pos]

lemma cover : D.rim = (arc D true).trace ∪ (arc D false).trace := by
  refine Subset.antisymm ?_ (union_subset (on_rim _ _) (on_rim _ _))
  rintro x ⟨h,e⟩
  let t := (D.c x).arg
  have angular {b u} (a : direction b * u = t) : (arc D b).f u = x := by
    change D.c.symm (z D.r b u) = _
    rw [z,a,← e,show t = (D.c x).arg from rfl,Complex.norm_mul_exp_arg_mul_I,left_inv _ h]
  rcases le_total 0 t with l|l
  · exact .inl ⟨t,⟨l,Complex.arg_le_pi _⟩,angular (by simp [direction])⟩
  · exact .inr ⟨-t,⟨neg_nonneg.mpr l,neg_le.mp (Complex.neg_pi_lt_arg _).le⟩,
      angular (by simp [direction])⟩

lemma common : ((arc D true).trace ∩ (arc D false).trace).Finite := by
  apply ((finite_singleton ((arc D true).f pi)).insert ((arc D true).f 0)).subset
  rintro _ ⟨⟨t,ht,rfl⟩,⟨u,hu,eq⟩⟩
  change t ∈ Icc 0 pi at ht
  change u ∈ Icc 0 pi at hu
  have a : z D.r false u = z D.r true t :=
    D.c.symm.injOn (in_chart D false u) (in_chart D true t) eq
  have ut : u = t := Real.strictAntiOn_cos.injOn hu ht (mul_left_cancel₀ D.pos.ne'
    ((re D.r false u).symm.trans ((congrArg Complex.re a).trans (re D.r true t))))
  subst u
  rcases ht.1.eq_or_lt with e|l
  · subst t; exact .inl rfl
  rcases ht.2.eq_or_lt with e|r
  · subst t; exact .inr rfl
  have y := congrArg Complex.im a
  simp only [z,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im] at y
  simp [direction] at y
  have := mul_pos D.pos (Real.sin_pos_of_pos_of_lt_pi l r)
  linarith

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RimArcs
