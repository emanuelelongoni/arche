import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.RootsThatAdd.Claim4

open scoped TensorProduct ComplexConjugate
open Complex (I)

/-!
Certificate for the claim `m4` of `dev.lin.tensors.side.roots-that-add`, the problem "The complex
numbers, twice". The product on `ℂ ⊗[ℝ] ℂ` is the one of the problem,
`(x ⊗ y) (x' ⊗ y') = x x' ⊗ y y'`, and pairs are multiplied entry by entry.
-/

/-- The map `x ⊗ y ↦ (x y, x conj(y))`. It is linear over `ℝ` and respects products. -/
noncomputable def mu : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ × ℂ :=
  Algebra.TensorProduct.lift ((AlgHom.id ℝ ℂ).prod (AlgHom.id ℝ ℂ))
    ((AlgHom.id ℝ ℂ).prod (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)) fun _ _ => Commute.all _ _

/-- The values of `mu` on the products. -/
theorem mu_tmul (x y : ℂ) : mu (x ⊗ₜ y) = (x * y, x * conj y) := by
  simp [mu]

/-- Every pair is a value of `mu`. -/
theorem mu_surjective : Function.Surjective mu := by
  rintro ⟨z, w⟩
  refine ⟨(z / 2) ⊗ₜ 1 - (z / 2 * I) ⊗ₜ I + ((w / 2) ⊗ₜ 1 + (w / 2 * I) ⊗ₜ I), ?_⟩
  have h : I * I = -1 := Complex.I_mul_I
  simp only [map_add, map_sub, mu_tmul, Prod.mk_add_mk, Prod.mk_sub_mk, map_one, Complex.conj_I]
  refine Prod.ext ?_ ?_
  · change _ = z
    linear_combination (w / 2 - z / 2) * h
  · change _ = w
    linear_combination (z / 2 - w / 2) * h

/-- `mu` is bijective, because both spaces have the real dimension 4. -/
theorem mu_bijective : Function.Bijective mu := by
  have hd : Module.finrank ℝ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℝ (ℂ × ℂ) := by
    simp [Complex.finrank_real_complex]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := mu.toLinearMap) hd).2
    mu_surjective, mu_surjective⟩

/-- The claim `m4`. -/
theorem certificate :
    -- the isomorphism: it is one of rings, and linear over `ℝ`
    (∃ e : ℂ ⊗[ℝ] ℂ ≃ₐ[ℝ] ℂ × ℂ, ∀ x y : ℂ, e (x ⊗ₜ y) = (x * y, x * conj y)) ∧
    -- the product on the left is the one of the problem
    (∀ x y x' y' : ℂ, (x ⊗ₜ[ℝ] y) * (x' ⊗ₜ[ℝ] y') = (x * x') ⊗ₜ[ℝ] (y * y')) ∧
    -- two elements that are not 0 and have the product 0
    (I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] I) * (I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] I) = 0 ∧
    I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] I ≠ 0 ∧
    I ⊗ₜ[ℝ] (1 : ℂ) + (1 : ℂ) ⊗ₜ[ℝ] I ≠ 0 ∧
    -- the elements with the square `1 ⊗ 1`
    (∀ t : ℂ ⊗[ℝ] ℂ, t * t = (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) ↔
      t = (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) ∨ t = -((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) ∨
        t = I ⊗ₜ[ℝ] I ∨ t = -(I ⊗ₜ[ℝ] I)) ∧
    -- they are four different elements; in particular `i ⊗ i` is not `-(1 ⊗ 1)`
    I ⊗ₜ[ℝ] I ≠ -((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) ∧ I ⊗ₜ[ℝ] I ≠ (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) ∧
    (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) ≠ -((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) ∧ I ⊗ₜ[ℝ] I ≠ -(I ⊗ₜ[ℝ] I) := by
  have inj := mu_bijective.1
  have h11 : mu ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)) = (1, 1) := by simp [mu_tmul]
  have hII : mu (I ⊗ₜ[ℝ] I) = (-1, 1) := by simp [mu_tmul]
  have hI1 : mu (I ⊗ₜ[ℝ] (1 : ℂ)) = (I, I) := by simp [mu_tmul]
  have h1I : mu ((1 : ℂ) ⊗ₜ[ℝ] I) = (I, -I) := by simp [mu_tmul]
  have n1 : (1 : ℂ) ≠ -1 := by norm_num
  have n2 : (-1 : ℂ) ≠ 1 := by norm_num
  refine ⟨⟨AlgEquiv.ofBijective mu mu_bijective, mu_tmul⟩,
    fun _ _ _ _ => Algebra.TensorProduct.tmul_mul_tmul _ _ _ _, inj ?_, fun h => ?_, fun h => ?_,
    fun t => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [hI1, h1I]
  · have := congrArg (fun t => (mu t).2) h
    simp [hI1, h1I] at this
  · have := congrArg (fun t => (mu t).1) h
    simp [hI1, h1I] at this
  · rw [← inj.eq_iff, ← inj.eq_iff (b := (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ)), ← inj.eq_iff (b := I ⊗ₜ[ℝ] I),
      ← inj.eq_iff (b := -((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ))), ← inj.eq_iff (b := -(I ⊗ₜ[ℝ] I)),
      map_mul, map_neg, map_neg, h11, hII]
    generalize mu t = p
    obtain ⟨a, b⟩ := p
    simp only [Prod.mk_mul_mk, Prod.mk.injEq, Prod.neg_mk, mul_self_eq_one_iff, neg_neg]
    tauto
  · have := congrArg (fun t => (mu t).2) h
    simp only [map_neg, h11, hII] at this
    exact n1 this
  · have := congrArg (fun t => (mu t).1) h
    simp only [h11, hII] at this
    exact n2 this
  · have := congrArg (fun t => (mu t).1) h
    simp only [map_neg, h11] at this
    exact n1 this
  · have := congrArg (fun t => (mu t).2) h
    simp only [map_neg, hII] at this
    exact n1 this

end Arche.Developments.RootsThatAdd.Claim4
