import Mathlib

namespace Arche.Lessons.Elliptic.Liouville

/-- ana.elliptic.liouville.proof (a). The range is the image of a compact
closed fundamental parallelogram, so complex Liouville applies. -/
theorem noPoles (L : PeriodPair) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (periods : ∀ z w, w ∈ L.lattice → f (z + w) = f z) :
    ∀ z, f z = f 0 := by
  have compact := IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous periods
  have bounded := compact.isBounded
  exact fun z => hf.apply_eq_apply_of_bounded bounded z 0

noncomputable section

-- Parameterize a side by z = a + t w. Negative signs in the boundary
-- integral account for the two sides traversed in reverse.
def side (f : ℂ → ℂ) (a w : ℂ) :=
  ∫ t : ℝ in (0)..1, f (a + t*w) * w

def boundary (f : ℂ → ℂ) (a u v : ℂ) :=
  side f a u + side f (a+u) v - side f (a+v) u - side f a v

lemma translate (f : ℂ → ℂ) (a u v : ℂ) (hp : Function.Periodic f v) :
    side f (a+v) u = side f a u := by
  unfold side
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [add_right_comm a v, hp _]

/-- ana.elliptic.liouville.proof, step 2. Opposite oriented sides cancel. -/
theorem cancel (L : PeriodPair) (f : ℂ → ℂ) (a : ℂ)
    (hp : ∀ z w, w ∈ L.lattice → f (z + w) = f z) :
    boundary f a L.ω₁ L.ω₂ = 0 := by
  unfold boundary
  rw [translate f a _ _ (fun z => hp z _ L.ω₁_mem_lattice),
    translate f a _ _ (fun z => hp z _ L.ω₂_mem_lattice)]
  ring

lemma weightedPair (f : ℂ → ℂ) (a u v : ℂ) (hp : Function.Periodic f v)
    (hc : ContinuousOn (fun t : ℝ => f (a+t*u)) (Set.uIcc 0 1)) :
    side (fun z => z * f z) a u - side (fun z => z * f z) (a+v) u = -v * side f a u := by
  have h : side (fun z => z * f z) (a+v) u =
      ∫ t : ℝ in (0)..1, (a+t*u+v) * f (a+t*u) * u := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [add_right_comm a v, hp _]
  rw [h, side, side, ← intervalIntegral.integral_sub,
    ← intervalIntegral.integral_const_mul]
  · apply intervalIntegral.integral_congr
    intro t _
    ring
  · exact ContinuousOn.intervalIntegrable (((Continuous.continuousOn (by fun_prop)).mul hc).mul continuousOn_const)
  · exact ContinuousOn.intervalIntegrable (((Continuous.continuousOn (by fun_prop)).mul hc).mul continuousOn_const)

/-- ana.elliptic.liouville.proof, step 4. Pair the horizontal and
vertical sides for the integrand z times a periodic function. -/
theorem weighted (L : PeriodPair) (f : ℂ → ℂ) (a : ℂ)
    (hp : ∀ z w, w ∈ L.lattice → f (z + w) = f z)
    (h₁ : ContinuousOn (fun t : ℝ => f (a+t*L.ω₁)) (Set.uIcc 0 1))
    (h₂ : ContinuousOn (fun t : ℝ => f (a+t*L.ω₂)) (Set.uIcc 0 1)) :
    boundary (fun z => z * f z) a L.ω₁ L.ω₂ =
      -L.ω₂ * side f a L.ω₁ + L.ω₁ * side f a L.ω₂ := by
  have first := weightedPair f a _ _ (fun z => hp z _ L.ω₂_mem_lattice) h₁
  have second := weightedPair f a _ _ (fun z => hp z _ L.ω₁_mem_lattice) h₂
  unfold boundary
  linear_combination first - second

open MeasureTheory Complex

/-- ana.elliptic.liouville.proof, step 4. Integrating the logarithmic
derivative gives the increment of a continuous logarithm along a closed side. -/
theorem logIncrement (p : ℝ → ℂ) (U : Set ℝ) (ho : IsOpen U)
    (hu : Set.uIcc (0 : ℝ) 1 ⊆ U) (hp : ∀ t ∈ U, DifferentiableAt ℝ p t)
    (hc : ∀ t ∈ U, ContinuousAt (deriv p) t) (hn : ∀ t ∈ U, p t ≠ 0)
    (loop : p 1 = p 0) :
    ∃ n : ℤ, (∫ t : ℝ in (0)..1, deriv p t / p t) = n * (2 * Real.pi * I) := by
  let g := fun t => deriv p t / p t
  let F := fun t => ∫ x in (0)..t, g x
  have cg : ∀ t ∈ U, ContinuousAt g t :=
    fun t ht => (hc t ht).div (hp t ht).continuousAt (hn t ht)
  have dF (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt F (g t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_
      (ContinuousAt.stronglyMeasurableAtFilter ho cg t (hu ht)) (cg t (hu ht))
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply cg x
    apply hu
    exact Set.uIcc_subset_uIcc_left ht hx
  have flat (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x => exp (F x) / p x) ((fun _ : ℝ => (0 : ℂ)) t) t := by
    have h := hn t (hu ht)
    convert (dF t ht).cexp.div (hp t (hu ht)).hasDerivAt h using 1
    dsimp [g]
    field_simp
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt flat
    (intervalIntegrable_const (μ := volume))
  have h0 := hn 0 (hu Set.left_mem_uIcc)
  have e : exp (F 1) / p 0 = 1 / p 0 := by
    simpa [loop, show F 0 = 0 by simp [F], sub_eq_zero] using eq.symm
  exact exp_eq_one_iff.mp ((div_left_inj₀ h0).mp e)

end
end Arche.Lessons.Elliptic.Liouville
