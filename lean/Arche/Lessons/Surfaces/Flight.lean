import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Surfaces.Flight

lemma constant {I : Set ℝ} (hI : Set.OrdConnected I) {f : ℝ → ℝ}
    (h : ∀ t ∈ I, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t := by
  have aux {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) : f b = f a := by
    have d := fun x hx => h x (hI.out ha hb hx)
    exact constant_of_has_deriv_right_zero
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt) b ⟨hab,le_rfl⟩
  rcases le_total s t with e|e
  · exact (aux hs ht e).symm
  · exact aux ht hs e

def momentum (x y : ℝ → ℝ) (t : ℝ) := x t * deriv y t - y t * deriv x t

lemma conservation {I : Set ℝ} (hI : Set.OrdConnected I) (x y : ℝ → ℝ)
    (dx : ∀ t ∈ I, DifferentiableAt ℝ x t)
    (dy : ∀ t ∈ I, DifferentiableAt ℝ y t)
    (ddx : ∀ t ∈ I, DifferentiableAt ℝ (deriv x) t)
    (ddy : ∀ t ∈ I, DifferentiableAt ℝ (deriv y) t)
    (normal : ∀ t ∈ I, -y t * deriv (deriv x) t + x t * deriv (deriv y) t = 0)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    momentum x y s = momentum x y t := by
  apply constant hI _ hs ht
  intro a ha
  have d := ((dx a ha).hasDerivAt.mul (ddy a ha).hasDerivAt).sub
    ((dy a ha).hasDerivAt.mul (ddx a ha).hasDerivAt)
  unfold momentum
  convert d using 1
  linear_combination -(normal a ha)



-- Unit sphere, initial longitude zero, signed heading measured from east.
def arc (a b t : ℝ) := a*cos t + b*sin t
lemma velocity (a b t : ℝ) :
    HasDerivAt (arc a b) (-a*sin t + b*cos t) t := by
  convert ((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b) using 1
  · rfl
  · ring

lemma radial (a b t : ℝ) : HasDerivAt (deriv (arc a b)) (-arc a b t) t := by
  rw [show deriv (arc a b) = fun s => -a*sin s + b*cos s from
    funext fun s => (velocity a b s).deriv]
  convert ((hasDerivAt_sin t).const_mul (-a)).add ((hasDerivAt_cos t).const_mul b) using 1
  unfold arc
  ring

def X (p α : ℝ) := arc (cos p) (-sin p*sin α)
def Y (α : ℝ) := arc 0 (cos α)
def Z (p α : ℝ) := arc (sin p) (cos p*sin α)

lemma east (p α t : ℝ) : momentum (X p α) (Y α) t = cos p*cos α := by
  have eq : momentum (X p α) (Y α) t = momentum (X p α) (Y α) 0 := by
    apply conservation (I := Set.univ) Set.ordConnected_univ _ _
      (fun a _ => (velocity _ _ a).differentiableAt)
      (fun a _ => (velocity _ _ a).differentiableAt)
      (fun a _ => (radial _ _ a).differentiableAt)
      (fun a _ => (radial _ _ a).differentiableAt) _ (Set.mem_univ _) (Set.mem_univ _)
    intro a _
    rw [(radial _ _ a).deriv,(radial _ _ a).deriv]
    ring
  rw [eq]
  unfold momentum X Y
  rw [(velocity _ _ 0).deriv,(velocity _ _ 0).deriv]
  simp [arc]

lemma peak (a b : ℝ) : ∃ t, ∀ s, arc a b s ≤ arc a b t := by
  have hp : 0 < 2*π := by positivity
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hp.le)
    (show ContinuousOn (arc a b) (Set.Icc 0 (2*π)) by unfold arc; fun_prop)
  refine ⟨t,fun s => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp s 0
  have e : arc a b (s - n • (2*π)) ≤ arc a b t := ht (show s - n • (2*π) ∈ Set.Icc 0 (2*π) from ⟨hn.1,by simpa using hn.2.le⟩)
  unfold arc at *
  rw [cos_periodic.sub_zsmul_eq n,sin_periodic.sub_zsmul_eq n] at e
  exact e

/-- x.geo.surfaces.flight.solution. At a maximum the vertical velocity vanishes,
including when the great circle passes through a pole. -/
theorem highest (p α : ℝ) (hp : p ∈ Set.Icc (-(π/2)) (π/2)) :
    ∃ t, (∀ s, Z p α s ≤ Z p α t) ∧ 0 ≤ arcsin (Z p α t) ∧
      cos (arcsin (Z p α t)) = cos p * |cos α| := by
  obtain ⟨t,ht⟩ := peak (sin p) (cos p*sin α)
  change ∀ s, Z p α s ≤ Z p α t at ht
  have maxZ : IsLocalMax (Z p α) t := Filter.Eventually.of_forall ht
  have zero := maxZ.deriv_eq_zero
  have pos : 0 ≤ Z p α t := by
    have a := ht 0
    have b := ht π
    simp [Z,arc] at a b ⊢
    linarith
  refine ⟨t,ht,arcsin_nonneg.mpr pos,?_⟩
  have tangent : momentum (X p α) (Y α) t ^ 2 = 1 - Z p α t ^ 2 := by
    have h : Z p α t ^ 2 + deriv (Z p α) t ^ 2 + momentum (X p α) (Y α) t ^ 2 = 1 := by
      rw [east]
      unfold Z
      rw [(velocity _ _ t).deriv]
      unfold arc
      linear_combination (sin p^2 + cos p^2*sin α^2) * sin_sq_add_cos_sq t +
        cos p^2 * sin_sq_add_cos_sq α + sin_sq_add_cos_sq p
    rw [zero] at h
    linarith
  rw [cos_arcsin,← tangent,sqrt_sq_eq_abs,east,abs_mul,abs_of_nonneg
    (cos_nonneg_of_mem_Icc hp)]

/-- x.geo.surfaces.flight.solution. The northern latitude for the given heading. -/
theorem exampleAngle (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (π/2))
    (h : cos φ = cos (π/4)*|cos (π/4)|) : φ = π/3 := by
  apply strictAntiOn_cos.injOn ⟨hφ.1,by linarith [hφ.2,pi_pos]⟩
    ⟨by positivity,by linarith [pi_pos]⟩
  rw [h,cos_pi_div_three,cos_pi_div_four,abs_of_nonneg (by positivity)]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end Arche.Lessons.Surfaces.Flight
