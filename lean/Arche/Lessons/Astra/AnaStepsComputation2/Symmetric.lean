import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation2.Symmetric

open Set Filter Asymptotics Metric
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local solution map. Only a neighbourhood of each initial condition at
time zero is required, so the vector field need not be complete. -/
def Solves (f : E → E) (φ : ℝ → E → E) : Prop :=
  (∀ x, φ 0 x = x) ∧ ∀ x, ∀ᶠ z : ℝ × E in 𝓝 (0,x),
    HasDerivAt (fun t => φ t z.2) (f (φ z.1 z.2)) z.1

private lemma unique {f : E → E} (hf : ContDiff ℝ 1 f)
    {u v : ℝ → E} {I : Set ℝ} (hi : IsOpen I) (hc : IsPreconnected I)
    (du : ∀ t ∈ I, HasDerivAt u (f (u t)) t)
    (dv : ∀ t ∈ I, HasDerivAt v (f (v t)) t)
    {s : ℝ} (hs : s ∈ I) (he : u s = v s) : EqOn u v I := by
  let A := {t ∈ I | u t = v t}
  let B := {t ∈ I | u t ≠ v t}
  have ha : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht,e⟩
    obtain ⟨K,U,hU,hL⟩ := (hf.contDiffAt (x := u t)).exists_lipschitzOnWith
    have hu := (du t ht).continuousAt
    have hv := (dv t ht).continuousAt
    have eq : u =ᶠ[𝓝 t] v := by
      refine ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => U)
        (Eventually.of_forall fun _ => hL) ?_ ?_ e
      · exact ((hi.eventually_mem ht).mono du).and (hu.eventually hU)
      · exact ((hi.eventually_mem ht).mono dv).and (hv.eventually (by rwa [← e]))
    exact (hi.eventually_mem ht).and eq
  have hb : IsOpen B := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht,e⟩
    exact (hi.eventually_mem ht).and
      (((du t ht).continuousAt.ne_iff_eventually_ne (dv t ht).continuousAt).mp e)
  have incl : I ⊆ A := hc.subset_left_of_subset_union ha hb
    (disjoint_left.mpr fun _ h k => k.2 h.2)
    (fun t ht => (eq_or_ne (u t) (v t)).imp (fun e => ⟨ht,e⟩) (fun e => ⟨ht,e⟩))
    ⟨s,hs,hs,he⟩
  exact fun _ ht => (incl ht).2

variable {f : E → E} {φ : ℝ → E → E}

private lemma Solves.at_zero (hs : Solves f φ) (x : E) :
    Tendsto (fun h => φ h x) (𝓝 0) (𝓝 x) := by
  have hc : ContinuousAt (fun h => φ h x) 0 := (hs.2 x).self_of_nhds.continuousAt
  simpa only [hs.1] using hc.tendsto

private lemma reverse (hf : ContDiff ℝ 1 f) (hs : Solves f φ) (x : E) :
    ∀ᶠ h : ℝ in 𝓝 0, φ (-h) (φ h x) = x := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (hs.2 x)
  filter_upwards [ball_mem_nhds (0 : ℝ) (half_pos hr),
    (hs.at_zero x) (ball_mem_nhds x hr)] with k hk hx
  have hk' : |k| < r/2 := by simpa [mem_ball,Real.dist_eq] using hk
  let I := Ioo (-(r/2)) (r/2)
  have hi : k ∈ I := abs_lt.mp hk'
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have h₁ (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun t => φ t x) (f (φ t x)) t := by
    apply h (t,x)
    simp only [mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨(abs_lt.mpr ht).trans (by linarith),hr⟩
  have h₂ (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun t => φ (t-k) (φ k x)) (f (φ (t-k) (φ k x))) t := by
    apply HasDerivAt.comp_sub_const t k
    apply h (t-k,φ k x)
    simp only [mem_ball,Prod.dist_eq,max_lt_iff]
    rw [Real.dist_eq, sub_zero]
    have ht' : |t| < r/2 := abs_lt.mpr ht
    exact ⟨(abs_sub t k).trans_lt (by linarith),hx⟩
  have e := unique hf isOpen_Ioo isPreconnected_Ioo h₁ h₂ hi (by simp [hs.1]) h0
  simpa [hs.1] using e.symm

