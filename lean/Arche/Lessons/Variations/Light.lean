import Mathlib
import Arche.Lessons.Variations.Energy
import Arche.Lessons.Variations.EulerLagrange
open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Light

def L (n v : ℝ) := n * √(1+v^2)

/-- x.ana.variations.light.solution, step 1. Compute momentum and energy
with inclination measured from the positive horizontal. -/
theorem energy (n v : ℝ) :
    HasDerivAt (L n) (n*cos (arctan v)*v) v ∧
    v * deriv (L n) v - L n v = -n*cos (arctan v) := by
  have p : 0 < 1+v^2 := by positivity
  have root : 0 < √(1+v^2) := by positivity
  have d : HasDerivAt (L n) (n*cos (arctan v)*v) v := by
    unfold L
    convert ((((hasDerivAt_id' v).pow 2).const_add 1).sqrt p.ne').const_mul n using 1
    simp only [cos_arctan, Pi.pow_apply]
    ring
  refine ⟨d,?_⟩
  rw [d.deriv,cos_arctan,L]
  field_simp
  nlinarith [congrArg (fun x => n*x) (sq_sqrt p.le)]

open Arche.Lessons.Variations
open EulerLagrange
variable {n : ℝ → ℝ}

def optic (n : ℝ → ℝ) (p : ℝ × ℝ) := L (n p.1) p.2

lemma smooth (h : ContDiff ℝ 1 n) : ContDiff ℝ 1 (optic n) := by
  unfold optic L
  exact (h.comp contDiff_fst).mul ((contDiff_const.add (contDiff_snd.pow 2)).sqrt
    (by intro x; positivity))

def auto (h : ContDiff ℝ 1 n) : Energy.Autonomous ℝ where
  F x := L (n x)
  D x v := ContinuousLinearMap.toSpanSingleton ℝ (n x*cos (arctan v)*v)
  cf := (smooth h).continuous
  cd := by
    change Continuous (fun p : ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (n p.1*cos (arctan p.2)*p.2))
    have := h.continuous
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
      (show Continuous (fun p : ℝ × ℝ => n p.1*cos (arctan p.2)*p.2) by fun_prop)
  diff x v := (energy (n x) v).1.hasFDerivAt

def density (h : ContDiff ℝ 1 n) {y v : ℝ → ℝ} (cy : Continuous y) (cv : Continuous v) :
    Density ℝ where
  F t z := optic n ((y t,v t)+z)
  D t z := fderiv ℝ (optic n) ((y t,v t)+z)
  cf := (smooth h).continuous.comp (show Continuous (fun p : ℝ × ℝ × ℝ =>
    (y p.1,v p.1)+p.2) by fun_prop)
  cd := ((smooth h).continuous_fderiv (by simp)).comp
    (show Continuous (fun p : ℝ × ℝ × ℝ => (y p.1,v p.1)+p.2) by fun_prop)
  diff t z := by
    have d := ((smooth h).differentiable (by simp) ((y t,v t)+z)).hasFDerivAt
    simpa [Function.comp_def] using d.comp z ((hasFDerivAt_id z).const_add (y t,v t))

lemma partials (h : ContDiff ℝ 1 n) {y v : ℝ → ℝ} (cy : Continuous y) (cv : Continuous v)
    (t : ℝ) :
    P (density h cy cv) t 1 = n (y t)*cos (arctan (v t))*v t ∧
    Q (density h cy cv) t 1 = deriv n (y t)*√(1+v t^2) := by
  have d := ((smooth h).differentiable (by simp) (y t,v t)).hasFDerivAt
  have dv := d.comp_hasDerivAt (v t)
    ((hasDerivAt_const (v t) (y t)).prodMk (hasDerivAt_id' (v t)))
  have dy := d.comp_hasDerivAt (y t)
    ((hasDerivAt_id' (y t)).prodMk (hasDerivAt_const (y t) (v t)))
  simp [P,Q,density]
  exact ⟨dv.unique (energy (n (y t)) (v t)).1,
    dy.unique (((h.differentiable (by simp) (y t)).hasDerivAt).mul_const (√(1+v t^2)))⟩

/-- x.ana.variations.light.solution. Conservation and the signed bending formula. -/
theorem law {a b : ℝ} (ab : a < b) (h : ContDiff ℝ 1 n) (pos : ∀ x, 0 < n x)
    {y v : ℝ → ℝ} (cy : Continuous y) (cv : Continuous v)
    (dy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t)
    (m : Energy.Minimum a b (auto h) y v 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc a b, n (y t)*cos (arctan (v t)) = c ∧
      HasDerivWithinAt v (deriv n (y t)*√(1+v t^2)/c) (Icc a b) t := by
  obtain ⟨k,hk⟩ := Energy.energy ab (auto h) cy cv dy zero_lt_one m
  have law' (t : ℝ) (ht : t ∈ Icc a b) : n (y t)*cos (arctan (v t)) = -k := by
    have e := (energy (n (y t)) (v t)).2
    rw [(energy (n (y t)) (v t)).1.deriv] at e
    have eq := hk t ht
    simp [auto] at eq
    linarith
  have cp : 0 < -k := by
    rw [← law' a (left_mem_Icc.mpr ab.le)]
    exact mul_pos (pos _) (cos_arctan_pos _)
  have st : Stationary a b (density h cy cv) := by
    apply euler ab _ zero_lt_one
    intro u hu
    have base : J a b (density h cy cv) 0 = Energy.J a b (auto h) y v := by
      simp [J,Energy.J,density,auto,optic]
    rw [base]
    apply m (fun t => y t + (u.z t).1) (fun t => v t + (u.z t).2)
      (cy.add u.cont.fst).continuousOn (cv.add u.cont.snd).continuousOn
      (fun t ht => (dy t ht).add (u.der t ht)) (by simp [u.left]) (by simp [u.right])
    intro t ht
    simpa [Prod.norm_def] using hu t ht
  refine ⟨-k,cp,fun t ht => ⟨law' t ht,?_⟩⟩
  have d := (st.2 t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) (1:ℝ))
  simp only [map_zero,add_zero,(partials h cy cv t).2] at d
  apply (d.div_const (-k)).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [(partials h cy cv x).1,law' x hx, mul_div_cancel_left₀ _ cp.ne']
  · simp only [(partials h cy cv t).1,law' t ht,mul_div_cancel_left₀ _ cp.ne']

/-- x.ana.variations.light.solution. The sign of the curvature term in law. -/
theorem bending {c : ℝ} (hc : 0 < c) (x v : ℝ) :
    (Monotone n → 0 ≤ deriv n x * √(1+v^2)/c) ∧
    (0 < deriv n x ↔ 0 < deriv n x * √(1+v^2)/c) := by
  have p : 0 < √(1+v^2) := by positivity
  exact ⟨fun m => div_nonneg (mul_nonneg m.deriv_nonneg p.le) hc.le,
    ⟨fun d => div_pos (mul_pos d p) hc,fun d =>
      pos_of_mul_pos_left ((div_pos_iff_of_pos_right hc).mp d) p.le⟩⟩
end Arche.Lessons.Variations.Light
