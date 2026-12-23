import Mathlib

open Filter Set Metric Topology Complex MeasureTheory
noncomputable section
namespace Arche.Lessons.Conformal.Star

variable {U : Set ℂ} {c : ℂ} {f : ℂ → ℂ}

def form (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ :=
  StrongDual.smulRightL ℂ ℂ ℂ 1 (f z)

def ray (f : ℂ → ℂ) (c z : ℂ) := curveIntegral (form f) (Path.segment c z)

lemma triangle (d : DifferentiableOn ℂ f U) (s : StarConvex ℝ c U)
    {z w : ℂ} (h : segment ℝ z w ⊆ U) :
    ray f c z + ray f z w = ray f c w := by
  let T := convexHull ℝ ({c,z,w} : Set ℂ)
  have sub : T ⊆ U := by
    unfold T
    rw [convexHull_insert (insert_nonempty _ _),convexJoin_singleton_left,convexHull_pair]
    exact iUnion₂_subset fun x hx => s.segment_subset (h hx)
  have D := d.mono sub
  apply (convex_convexHull ℝ ({c,z,w} : Set ℂ)).curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
  · intro a ha
    exact (StrongDual.smulRightL ℂ ℂ ℂ 1).hasFDerivAt
      |>.comp_hasDerivWithinAt a (D a ha).hasDerivWithinAt |>.restrictScalars ℝ
  · rintro a ha x - y -
    simp [mul_left_comm]
  all_goals exact subset_convexHull ℝ _ (by simp)

lemma primitive (o : IsOpen U) (s : StarConvex ℝ c U) (d : DifferentiableOn ℂ f U)
    (z : ℂ) (hz : z ∈ U) : HasDerivAt (ray f c) (f z) z := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp o z hz
  have cont : ∀ᶠ w in 𝓝 z, ContinuousAt (form f) w := by
    filter_upwards [o.mem_nhds hz] with w hw
    exact (StrongDual.smulRightL ℂ ℂ ℂ 1).continuous.continuousAt.comp
      (d.differentiableAt (o.mem_nhds hw)).continuousAt
  have short : HasDerivAt (ray f z) (f z) z :=
    HasFDerivAt.curveIntegral_segment_source' cont
  apply (short.const_add (ray f c z)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact (triangle d s (((convex_ball z r).segment_subset (mem_ball_self hr) hw).trans h)).symm

lemma logarithm (o : IsOpen U) (hc : c ∈ U) (s : StarConvex ℝ c U)
    (d : DifferentiableOn ℂ f U) (nz : ∀ z ∈ U, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, f z = exp (g z) := by
  let g := ray (deriv f / f) c
  have dg : ∀ z ∈ U, HasDerivAt g (deriv f z / f z) z :=
    primitive o s ((d.deriv o).div d nz)
  let k := fun z => f z * exp (-g z)
  have dk (z : ℂ) (hz : z ∈ U) : HasDerivAt k 0 z := by
    have H := (d.differentiableAt (o.mem_nhds hz)).hasDerivAt.mul (dg z hz).neg.cexp
    convert H using 1
    have := nz z hz
    field_simp
    ring
  have fixed (z : ℂ) (hz : z ∈ U) : k z = k c :=
    o.is_const_of_deriv_eq_zero (s.isPathConnected hc).isConnected.isPreconnected
      (fun x hx => (dk x hx).differentiableAt.differentiableWithinAt)
      (fun {x} hx => (dk x hx).deriv) hz hc
  have kn : k c ≠ 0 := mul_ne_zero (nz c hc) (exp_ne_zero _)
  refine ⟨fun z => g z + log (k c),fun z hz =>
    ((dg z hz).add_const _).differentiableAt.differentiableWithinAt, ?_⟩
  intro z hz
  rw [exp_add,exp_log kn,← fixed z hz]
  unfold k
  rw [exp_neg]
  field_simp

/-- ana.conformal.star.proof. A segment primitive, then a logarithm and a square root. -/
theorem star (o : IsOpen U) (hc : c ∈ U) (s : StarConvex ℝ c U)
    (d : DifferentiableOn ℂ f U) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ ∀ z ∈ U, deriv F z = f z) ∧
    ((∀ z ∈ U, f z ≠ 0) → ∃ g h : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      DifferentiableOn ℂ h U ∧ ∀ z ∈ U, f z = exp (g z) ∧ f z = h z ^ 2) := by
  have D := primitive o s d
  refine ⟨⟨ray f c,fun z hz => (D z hz).differentiableAt.differentiableWithinAt,
    fun z hz => (D z hz).deriv⟩, ?_⟩
  intro nz
  obtain ⟨g,dg,hg⟩ := logarithm o hc s d nz
  refine ⟨g,fun z => exp (g z / 2),dg,(dg.div_const _).cexp,fun z hz => ⟨hg z hz,?_⟩⟩
  rw [hg z hz,← exp_natCast_mul]
  congr 1
  push_cast
  ring

end Arche.Lessons.Conformal.Star
