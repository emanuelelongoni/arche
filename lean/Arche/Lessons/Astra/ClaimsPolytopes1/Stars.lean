import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Stars

abbrev Space := EuclideanSpace ℝ (Fin 3)

def p (t : ℝ) : Space := !₂[t,t^2,t^3]

def c (s u : ℝ) : Space :=
  let e := s+u
  let m := s*u
  let b := 1+3*e^2-2*m
  !₂[e*m*b-e*m^2, (1-(e^2+2*m)*b+4*e^2*m-m^2)/2, e*b-e*(e^2+2*m)+e*m]

lemma identity (s u t : ℝ) :
    dist (c s u) (p t)^2 - dist (c s u) (p s)^2 =
    (t-s)^2 * (t-u)^2 * ((t+s+u)^2+1+s^2+u^2+(s+u)^2) := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Real.dist_eq, sq_abs, p, c]
  ring

/-- An open metric ball cut by the perpendicular bisector of two distinct sites. -/
theorem neighbours (S : Finset ℝ) (s u : ℝ) (_hs : s ∈ S) (_hu : u ∈ S) (hne : s ≠ u) :
    p s ≠ p u ∧ ∃ (x : Space) (r : ℝ), 0 < r ∧ dist x (p s) = dist x (p u) ∧
      ∀ y ∈ Metric.ball x r, dist y (p s) = dist y (p u) →
        ∀ t ∈ S, dist y (p s) ≤ dist y (p t) ∧ dist y (p u) ≤ dist y (p t) := by
  classical
  have h : ∀ᶠ y in 𝓝 (c s u), ∀ t ∈ S, t ≠ u → dist y (p s) ≤ dist y (p t) := by
    apply S.eventually_all.mpr
    intro t _
    by_cases ht : t = s
    · subst t
      exact Eventually.of_forall fun _ _ => le_rfl
    by_cases hv : t = u
    · exact Eventually.of_forall fun _ hn => (hn hv).elim
    have lt : dist (c s u) (p s) < dist (c s u) (p t) := by
      rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, ← sub_pos, identity]
      have h₁ := sub_ne_zero.mpr ht
      have h₂ := sub_ne_zero.mpr hv
      positivity
    filter_upwards [(isOpen_lt (f := fun y => dist y (p s)) (g := fun y => dist y (p t)) (by fun_prop) (by fun_prop)).mem_nhds lt] with y hy
    exact fun _ => hy.le
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨fun e => hne (by simpa [p] using congrArg (fun z : Space => z 0) e),
    c s u,r,hr,?_,?_⟩
  · have hu' := identity s u u
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
    linarith [show dist (c s u) (p u)^2 - dist (c s u) (p s)^2 = 0 by simpa using identity s u u]
  · intro y hy eq t ht
    by_cases hu'' : t = u
    · subst t
      exact ⟨eq.le,le_rfl⟩
    have hle := hb hy t ht hu''
    exact ⟨hle, eq ▸ hle⟩

end Arche.Lessons.Astra.ClaimsPolytopes1.Stars
