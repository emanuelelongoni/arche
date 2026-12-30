import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Spaces

/-! The constant component becomes a homogeneous quadratic. Linear and quadratic pieces have opposite parity. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Quadratics

open MvPolynomial Module
open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared (E S)

set_option maxHeartbeats 600000

open Spaces


def low : Submodule ℂ (S → ℂ) := (restrictTotalDegree (Fin 3) ℂ 2).map view
def pair : (H 1 × H 2) →ₗ[ℂ] S → ℂ :=
  (restrictH 1).comp (LinearMap.fst _ _ _) + (restrictH 2).comp (LinearMap.snd _ _ _)

lemma parity {p : Poly} {n : ℕ} (h : p.IsHomogeneous n) (x : S) :
    view p ⟨-x.val, by simp⟩ = (-1:ℂ)^n * view p x := by
  have he := on_ray h (-1) x
  simp only [neg_one_smul, Complex.ofReal_neg, Complex.ofReal_one] at he
  exact he

lemma independent : Function.Injective pair := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨p,q⟩ h
  have he (x : S) : view p.val x + view q.val x = 0 := congrFun h x
  have zero (x : S) : view p.val x = 0 ∧ view q.val x = 0 := by
    have hn := he ⟨-x.val, by simp⟩
    rw [parity (n := 1) p.property, parity (n := 2) q.property] at hn
    constructor
    · linear_combination (he x - hn) / 2
    · linear_combination (he x + hn) / 2
  exact Prod.ext (Subtype.ext (homogeneous_zero (n := 1) p.property (fun x => (zero x).1)))
    (Subtype.ext (homogeneous_zero (n := 2) q.property (fun x => (zero x).2)))

lemma split {p : Poly} (hp : p.totalDegree ≤ 2) :
    homogeneousComponent 0 p + homogeneousComponent 1 p + homogeneousComponent 2 p = p := by
  have e : (∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p) =
      ∑ i ∈ Finset.range 3, homogeneousComponent i p := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [sum_homogeneousComponent] at e
  simpa [Finset.sum_range_succ] using e.symm

theorem range : low = LinearMap.range pair := by
  ext f
  constructor
  · rintro ⟨p,hp,rfl⟩
    have d := (mem_restrictTotalDegree _ _ _).mp hp
    let a := homogeneousComponent 0 p
    let b := homogeneousComponent 1 p
    let c := homogeneousComponent 2 p
    refine ⟨(⟨b,homogeneousComponent_isHomogeneous _ _⟩,
      ⟨c + rr * a,(homogeneousComponent_isHomogeneous _ _).add
        (rr_h.mul (homogeneousComponent_isHomogeneous 0 p))⟩),?_⟩
    have eq : a + b + c = p := split d
    funext x
    change eval (coords x.val) b + eval (coords x.val) (c + rr * a) = eval (coords x.val) p
    rw [← eq, map_add, map_mul, rr_one, one_mul, map_add, map_add]
    ring
  · rintro ⟨⟨p,q⟩,rfl⟩
    refine ⟨p.val + q.val, (mem_restrictTotalDegree _ _ _).mpr ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le
        ((mem_homogeneousSubmodule _ _ |>.mp p.property).totalDegree_le.trans (by decide))
        (mem_homogeneousSubmodule _ _ |>.mp q.property).totalDegree_le)
    · rw [map_add]
      rfl

theorem count_low : finrank ℂ low = 9 := by
  rw [range, LinearMap.finrank_range_of_inj independent, Module.finrank_prod, count, count]
  decide

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Quadratics
