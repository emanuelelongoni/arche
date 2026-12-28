import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Plane
open Filter Topology

theorem read_the_plane (x v : ℝ → ℝ) (t : ℝ)
    (dx : HasDerivAt x (v t) t) (dv : HasDerivAt v (-x t) t)
    (hx : x t = 1) (hv : v t = -1) :
    HasDerivAt x (-1) t ∧ HasDerivAt v (-1) t ∧
    HasDerivAt (fun u => |v u|) 1 t ∧ deriv x t < 0 ∧
    0 < deriv (fun u => |v u|) t := by
  rw [hv] at dx
  rw [hx] at dv
  have e : (fun u => |v u|) =ᶠ[𝓝 t] -v := by
    filter_upwards [dv.continuousAt.eventually (gt_mem_nhds (show v t < 0 by linarith))] with u hu
    exact abs_of_neg hu
  have speed : HasDerivAt (fun u => |v u|) 1 t := by
    simpa using dv.neg.congr_of_eventuallyEq e
  exact ⟨dx, dv, speed, by rw [dx.deriv]; norm_num, by rw [speed.deriv]; norm_num⟩

open scoped NNReal
abbrev Config (b d : ℕ) := Fin b → Fin d → ℝ
abbrev State (b d : ℕ) := Config b d × Config b d

theorem numbers_for_a_state :
    Module.finrank ℝ (State 1 1) = 2 ∧
    Module.finrank ℝ (State 1 3) = 6 ∧
    Module.finrank ℝ (State 2 3) = 12 ∧
    ∀ (b d : ℕ) (K : ℝ≥0) (a : ℝ → State b d → Config b d),
      (∀ t, LipschitzWith K (a t)) →
      ∀ (x y : ℝ → State b d) (t₀ : ℝ),
      (∀ t, HasDerivAt x ((x t).2, a t (x t)) t) →
      (∀ t, HasDerivAt y ((y t).2, a t (y t)) t) →
      x t₀ = y t₀ → x = y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold State Config; norm_num [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  · unfold State Config; norm_num [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  · unfold State Config; norm_num [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  intro b d K a ha x y t₀ dx dy he
  have h (t : ℝ) : LipschitzWith (max 1 K) (fun z : State b d => (z.2, a t z)) :=
    LipschitzWith.prod_snd.prodMk (ha t)
  exact ODE_solution_unique_univ (s := fun _ => Set.univ)
    (v := fun t (z : State b d) => (z.2, a t z)) (fun t => (h t).lipschitzOnWith)
    (fun t => ⟨dx t, trivial⟩) (fun t => ⟨dy t, trivial⟩) he

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Plane
