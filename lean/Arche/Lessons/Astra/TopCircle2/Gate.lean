import Arche.Lessons.Next.N14Fixed.OnceAround
import Arche.Lessons.CircleMaps.Shared

namespace Arche.Lessons.Astra.TopCircle2.Gate
open Arche.Lessons.Next.N14Fixed.OnceAround Arche.Lessons.CircleMaps.Shared
open Filter Set
open scoped Topology

/-- All positive representatives up to one converge to the same endpoint.
Even without monotonicity no continuous degree-one renaming can work. -/
theorem false_factor :
    ∃ G : Lift, (∀ x : ℝ, G x = x + (1 - Real.cos (2 * Real.pi * x)) / 10) ∧
      G 0 = 0 ∧ G.rho = 0 ∧
      (∀ x ∈ Ioc (0:ℝ) 1, Tendsto (fun n : ℕ => G^[n] x) atTop (𝓝 1)) ∧
      ¬ ∃ h : ℝ → ℝ, Continuous h ∧ (∀ x, h (x+1) = h x + 1) ∧
        ∀ x, h (G x) = h x + G.rho := by
  let G := Lift.of F F_continuous F_strictMono F_add_one
  have fix : G 0 = 0 := (F_fixed_iff 0).mpr ⟨0, by simp⟩
  have hz := G.rho_of_fixed fix
  have lim (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      Tendsto (fun n : ℕ => G^[n] x) atTop (𝓝 1) := by
    rcases hx.2.eq_or_lt with rfl | lt
    · have h1 : G 1 = 1 := (F_fixed_iff 1).mpr ⟨1, by simp⟩
      simp only [Function.iterate_fixed h1]
      exact tendsto_const_nhds
    · exact orbit_tendsto hx.1 lt
  refine ⟨G, fun _ => rfl, fix, hz, lim, ?_⟩
  rintro ⟨h, hc, hp, he⟩
  have same : EqOn h (fun _ => h 1) (Ioc (0:ℝ) 1) := by
    intro x hx
    have it (n : ℕ) : h (G^[n] x) = h x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', he, hz, add_zero, ih]
    have t : Tendsto (fun n : ℕ => h (G^[n] x)) atTop (𝓝 (h 1)) :=
      (hc.tendsto 1).comp (lim x hx)
    simp only [it] at t
    exact tendsto_nhds_unique tendsto_const_nhds t
  have h0 : h 0 = h 1 := same.closure hc continuous_const
    (by rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]; exact left_mem_Icc.mpr zero_le_one)
  have := hp 0
  rw [zero_add] at this
  linarith

end Arche.Lessons.Astra.TopCircle2.Gate
