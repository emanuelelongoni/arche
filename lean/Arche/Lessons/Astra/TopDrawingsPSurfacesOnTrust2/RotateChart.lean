import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RoundCharts
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Tilt

/-! Step 3. Lift the tangent argument for each arc in its chart, select a common good direction, and postcompose the chart by that rotation. The discs and rims are unchanged. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RotateChart

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts ChartMetric Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open MeasureTheory
open Complex (I exp)

lemma extend {P : ℝ → Prop} (h : ∀ t ∈ J, ∀ᶠ u in 𝓝 t, P u) :
    ∃ a b : ℝ, a < 0 ∧ 1 < b ∧ ∀ t ∈ Icc a b, P t := by
  obtain ⟨l,r,⟨hl,hr⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨u,v,⟨hu,hv⟩,d⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h 1 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨a,la,al⟩ := exists_between hl
  obtain ⟨b,lb,bl⟩ := exists_between hv
  refine ⟨a,b,al,lb,fun t ht => ?_⟩
  rcases le_total t 0 with lt|lt
  · exact s ⟨la.trans_le ht.1,lt.trans_lt hr⟩
  rcases le_total 1 t with gt|gt
  · exact d ⟨hu.trans_le gt,ht.2.trans_lt bl⟩
  exact (h t ⟨lt,gt⟩).self_of_nhds

def rot (α : ℝ) : ℂ ≃L[ℝ] ℂ :=
  scale (div_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero ((α:ℂ)*I)))

lemma rot_apply (α : ℝ) (z : ℂ) : rot α z = I * (z / exp (α * I)) := by
  change I / exp (α * I) * z = _
  ring

lemma iso (α : ℝ) (z : ℂ) : ‖rot α z‖ = ‖z‖ := by
  rw [rot_apply,norm_mul,Complex.norm_I,one_mul,norm_div,Complex.norm_exp_ofReal_mul_I,div_one]

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

variable (D : Round M)

def turn (α : ℝ) : Round M where
  c := change D.c (rot α)
  r := D.r
  pos := D.pos
  sub := by
    intro z hz
    apply (target _ _ _).mpr
    apply D.sub
    rw [mem_closedBall_zero_iff,← iso α ((rot α).symm z),ContinuousLinearEquiv.apply_symm_apply]
    exact mem_closedBall_zero_iff.mp hz

lemma same (α) : (turn D α).disc = D.disc ∧ (turn D α).core = D.core ∧
    (turn D α).rim = D.rim := by
  have eq (x) : ‖(turn D α).c x‖ = ‖D.c x‖ := iso α _
  have s (x) : x ∈ (turn D α).c.source ↔ x ∈ D.c.source := source _ _ _
  have r : (turn D α).r = D.r := rfl
  refine ⟨?_,?_,?_⟩ <;> ext x <;> simp only [Round.disc,Round.core,Round.rim,mem_ofPred_eq,s,eq,r]

lemma diff (p : Curve M) {t} (ht : Regular p.unit t) (m : p.unit t ∈ D.c.source) :
    ContDiffAt ℝ ∞ (D.c ∘ p.unit) t ∧ deriv (D.c ∘ p.unit) t ≠ 0 := by
  have h := D.c.contMDiffOn.contMDiffAt (D.c.open_source.mem_nhds m)
  have c := (h.comp t ht.1).contDiffAt
  have inj : Injective (fderiv ℝ (D.c ∘ p.unit) t) := by
    have i : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,ℂ) (D.c ∘ p.unit) t) := by
      rw [mfderiv_comp _ (h.mdifferentiableAt (by simp))
        (ht.1.mdifferentiableAt (by simp))]
      exact fun _ _ e => ht.2 (d_inj _ m e)
    rw [mfderiv_eq_fderiv] at i
    exact i
  exact ⟨c,fun e => one_ne_zero (inj (show fderiv ℝ (D.c ∘ p.unit) t 1 = _
    from e.trans (map_zero _).symm))⟩

lemma atJ {p : Curve M} (h : p.trace ⊆ D.disc) {t} (ht : t ∈ J) :
    p.unit t ∈ D.disc := h (p.unit_image.subset (mem_image_of_mem _ ht))

def xcoord (p : Curve M) (t : ℝ) := (D.c (p.unit t)).re

lemma good {p : Curve M} (h : p.trace ⊆ D.disc) :
    ∀ᵐ α : ℝ, {t ∈ J | deriv (xcoord (turn D α) p) t = 0}.Finite := by
  let f := D.c ∘ p.unit
  have pr : ∀ t ∈ J, ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ (deriv f) u ∧ deriv f u ≠ 0 := by
    intro t ht
    have e := (p.smooth_unit ht).self_of_nhds.1.continuousAt
    filter_upwards [p.smooth_unit ht,e (D.c.open_source.mem_nhds (atJ D h ht).1)] with u hu m
    obtain ⟨c,n⟩ := diff D p hu m
    exact ⟨(c.derivWithin (m := ∞) (by simp)).differentiableAt (by simp),n⟩
  obtain ⟨a,b,ha,hb,z⟩ := extend pr
  filter_upwards [Tilt.rotate ha hb (fun _ : Unit => deriv f) (fun _ => z)] with α ok
  apply (ok ()).subset
  rintro t ⟨ht,g⟩
  have d : DifferentiableAt ℝ f t :=
    (diff D p (p.smooth_unit ht).self_of_nhds (atJ D h ht).1).1.differentiableAt (by simp)
  have der : HasDerivAt (xcoord (turn D α) p) (rot α (deriv f t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((rot α).hasFDerivAt.comp_hasDerivAt t d.hasDerivAt)
  rw [der.deriv,rot_apply] at g
  exact ⟨ht,g⟩

theorem choose {C : Set (Curve M)} (fin : C.Finite) (sub : ∀ p ∈ C, p.trace ⊆ D.disc) :
    ∃ E : Round M, E.disc = D.disc ∧ E.core = D.core ∧ E.rim = D.rim ∧
      ∀ p ∈ C, {t ∈ J | deriv (xcoord E p) t = 0}.Finite := by
  have := fin.to_subtype
  obtain ⟨α,h⟩ := (ae_all_iff.mpr (fun p : C => good D (sub _ p.2))).exists
  obtain ⟨s,t,u⟩ := same D α
  exact ⟨_,s,t,u,fun p hp => h ⟨p,hp⟩⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RotateChart
