import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.ProductsFour
open Module Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def UniqueParts (f g : ℝ[X]) (T : End ℝ V) (v : V) : Prop :=
  ∃! z : V × V, aeval T f z.1 = 0 ∧ aeval T g z.2 = 0 ∧ z.1 + z.2 = v

def Always (f g : ℝ[X]) : Prop :=
  ∀ (W : Type*) [AddCommGroup W] [Module ℝ W] (T : End ℝ W),
    aeval T f * aeval T g = 0 → ∀ v, UniqueParts f g T v

private theorem coprime {f g : ℝ[X]} (h : IsCoprime f g) : Always f g := by
  intro W _ _ T hT v
  have hc : IsCompl (LinearMap.ker (aeval T f)) (LinearMap.ker (aeval T g)) := by
    refine ⟨disjoint_ker_aeval_of_isCoprime T h, codisjoint_iff.mpr ?_⟩
    rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime T h, map_mul, hT, LinearMap.ker_zero]
  obtain ⟨x, y, he, hu⟩ := Submodule.existsUnique_add_of_isCompl hc v
  refine ⟨(x.val, y.val), ⟨x.property, y.property, he⟩, ?_⟩
  rintro ⟨r,s⟩ ⟨hr,hs,eq⟩
  obtain ⟨e₁,e₂⟩ := hu ⟨r, hr⟩ ⟨s, hs⟩ eq
  exact Prod.ext (congrArg Subtype.val e₁) (congrArg Subtype.val e₂)

/-- Both kernels are the whole space, giving two distinct splittings of any nonzero vector. -/
private theorem failure {f g : ℝ[X]} (T : End ℝ V) (v : V) (hv : v ≠ 0)
    (hf : aeval T f = 0) (hg : aeval T g = 0) :
    aeval T f * aeval T g = 0 ∧ ¬ UniqueParts f g T v := by
  refine ⟨by rw [hf, zero_mul], fun hu => ?_⟩
  have e : (v, (0 : V)) = (0, v) := hu.unique (by simp [hf,hg]) (by simp [hf,hg])
  exact hv (congrArg Prod.fst e)

noncomputable def quarter : End ℝ (ℝ × ℝ) where
  toFun x := (-x.2, x.1)
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp

def FailsAt (f g : ℝ[X]) (T : End ℝ V) (v : V) : Prop :=
  aeval T f * aeval T g = 0 ∧ ¬ UniqueParts f g T v

theorem which_products_split :
    Always (X ^ 2) (X - 1) ∧
    Always (X ^ 2 - 1) (X ^ 2 + 1) ∧
    FailsAt (X - 1) ((X - 1) * (X + 1)) (1 : End ℝ ℝ) 1 ∧
    FailsAt (X ^ 2 + 1) (X ^ 3 + X) quarter (1, 0) ∧
    Always (X ^ 2 + X + 1) (X ^ 2 + X) := by
  refine ⟨coprime ⟨1, -(X + 1), by ring⟩, coprime ?_, ?_, ?_, coprime ⟨1, -1, by ring⟩⟩
  · refine ⟨C (-(1/2)), C (1/2), ?_⟩
    rw [map_neg]
    have h : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = 1 := by rw [← map_add]; norm_num
    linear_combination h
  · exact failure 1 1 one_ne_zero (by simp) (by simp)
  · have square : aeval quarter (X ^ 2 + 1 : ℝ[X]) = 0 := by
      rw [map_add, map_pow, aeval_X, map_one, pow_two]
      apply LinearMap.ext
      intro x
      ext <;> simp [quarter]
    apply failure quarter (1, 0) (by simp) square
    rw [show (X ^ 3 + X : ℝ[X]) = X * (X ^ 2 + 1) by ring, map_mul, square, mul_zero]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.ProductsFour
