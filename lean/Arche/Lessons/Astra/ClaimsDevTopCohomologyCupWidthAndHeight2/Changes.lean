import Arche.Lessons.SimplicialCohomology.TorusProducts
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Changes
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology Shared CupFormula TorusProducts

abbrev e : 1 + 1 = 2 := rfl

def P {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
    (o : Directions K) (u v : (chains ℚ K).ZC 1) :=
  prod o e (Cx.ccl u) (Cx.ccl v)

theorem certificate {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
    (o o' : Directions K) (u v u' v' : (chains ℚ K).ZC 1)
    (hu : u'.val - u.val ∈ (chains ℚ K).BC 1)
    (hv : v'.val - v.val ∈ (chains ℚ K).BC 1) :
    P o u' v = P o u v ∧ P o u' v' = P o u v ∧
    P o (-u) (-v) = P o u v ∧ P o' u v = P o u v ∧
    P o v u = -P o u v ∧ P cyclic (g ℚ) (f ℚ) ≠ P cyclic (f ℚ) (g ℚ) := by
  have swap {W : Type} [Finite W] [LinearOrder W] {L : Complex W}
      (d : Directions L) (x y : (chains ℚ L).ZC 1) : P d y x = -P d x y := by
    have h := Cup.exchange d e e (Cx.ccl x) (Cx.ccl y)
    rw [mul_one,pow_one,neg_one_smul] at h
    exact h
  refine ⟨?_,?_,?_,?_,swap o u v,?_⟩
  · unfold P
    rw [(Cx.ccl_eq _ _).mpr hu]
  · unfold P
    rw [(Cx.ccl_eq _ _).mpr hu,(Cx.ccl_eq _ _).mpr hv]
  · change prod o e (-Cx.ccl u) (-Cx.ccl v) = prod o e (Cx.ccl u) (Cx.ccl v)
    simp
  · unfold P
    rw [Cup.independent o' o]
  · rw [swap]
    intro h
    have hz : (2:ℚ) • P cyclic (f ℚ) (g ℚ) = 0 := by
      rw [two_smul, ← sub_neg_eq_add, sub_eq_zero, h]
    exact product_torus (R:=ℚ) (by norm_num) cyclic ((smul_eq_zero.mp hz).resolve_left (by norm_num))

end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight2.Changes
