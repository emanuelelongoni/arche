import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Pin
import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Detect
import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Loops

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Winding
open Arche.Lessons.Singular Pairs Chains Homotopy Small Excision
open Set Function
open scoped ContinuousMap
noncomputable section

open Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Pairs
open Pin Real

variable {P : Set (Eu 2)}

lemma avoid (p : Eu 2) (hp : p ∈ P) : Pᶜ ⊆ {p}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hp)

def view (p : Eu 2) (hp : p ∈ P) := (pin p).comp (incl (avoid p hp))

/-- Polar angle of the displacement from the fixed point p to the loop. -/
def wind (u : C(Δ 2,↥Pᶜ)) (p : Eu 2) (hp : p ∈ P) : ℤ :=
  turns ((view p hp).comp u)

lemma increment (u : C(Δ 2,↥Pᶜ)) (hu : u (corner 0) = u (corner 1))
    (p : Eu 2) (hp : p ∈ P) (g : C(Δ 2,ℝ))
    (hg : lifts ((view p hp).comp u) g) :
    g (corner 1) - g (corner 0) = (wind u p hp : ℝ) * (2*π) := by
  have ee : Circle.exp (g (corner 1)) = Circle.exp (g (corner 0)) := by
    rw [hg, hg, ContinuousMap.comp_apply, ContinuousMap.comp_apply, hu]
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp ee
  have hf : ⌊g (corner 1)/(2*π)⌋ = ⌊g (corner 0)/(2*π)⌋ + m := by
    rw [hm,add_div,mul_div_cancel_right₀ _ (by positivity),Int.floor_add_intCast]
  rw [wind, turn_rule hg, deg, hf, add_sub_cancel_left, hm]
  ring

lemma wind_cl (u : C(Δ 2,↥Pᶜ)) (hu : u (corner 0) = u (corner 1))
    (p : Eu 2) (hp : p ∈ P) :
    winding (mapAbs ℤ (pin p) 1 (mapAbs ℤ (incl (avoid p hp)) 1 (Loops.cl u hu))) =
      wind u p hp := by
  rw [Loops.natural, Loops.natural]
  change count (Finsupp.single ((view p hp).comp u) 1) = _
  simp [count,wind]

theorem certificate (P : Set (Eu 2)) (hP : P.Finite) (u v : C(Δ 2,↥Pᶜ))
    (hu : u (corner 0) = u (corner 1)) (hv : v (corner 0) = v (corner 1)) :
    (∃ z, bd ℤ ↥Pᶜ 2 z = Finsupp.single u 1 - Finsupp.single v 1) ↔
      ∀ p : Eu 2, ∀ hp : p ∈ P, wind u p hp = wind v p hp := by
  rw [← Loops.border u v hu hv]
  constructor
  · intro e p hp
    rw [← wind_cl u hu, ← wind_cl v hv, e]
  · intro h
    apply sub_eq_zero.mp
    apply Detect.detect P hP
    intro p hf
    have hp : p ∈ P := by
      by_contra he
      exact hf he rfl
    have e := h p hp
    rw [← wind_cl u hu, ← wind_cl v hv] at e
    rw [map_sub]
    exact sub_eq_zero.mpr (pin_inj p (wind_inj e))

end
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Winding
