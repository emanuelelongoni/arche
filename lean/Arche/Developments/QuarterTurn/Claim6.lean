import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.QuarterTurn.Claim6

open Module.End

/-!
Certificate for the claim `m6` of `dev.lin.invariant.field.quarter-turn`, stated in the problem
"Numbers in three dimensions". A product that is linear in each factor is a linear map
`B : K^n → (K^n → K^n)`, and `x · y` is `B x y`.
-/

/-- Parts (a) and (b) of the problem: if each operator on `K^n` has an eigenvalue and there is a
product without divisors of zero, then `n` is at most 1. -/
theorem le_one {K : Type*} [Field K] {n : ℕ}
    (hK : ∀ T : Module.End K (Fin n → K), ∃ c, HasEigenvalue T c)
    (B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (hB : ∀ x y, B x y = 0 → x = 0 ∨ y = 0) : n ≤ 1 := by
  by_contra! hn
  let a : Fin n → K := Pi.single ⟨0, by omega⟩ 1
  let b : Fin n → K := Pi.single ⟨1, hn⟩ 1
  have ha : a ≠ 0 := by simp [a]
  have hinj : Function.Injective (B a) :=
    (injective_iff_map_eq_zero _).2 fun y hy => (hB a y hy).resolve_left ha
  let L := LinearEquiv.ofInjectiveEndo (B a) hinj
  obtain ⟨c, hc⟩ := hK (L.symm.toLinearMap ∘ₗ B b)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have h1 : L.symm (B b v) = c • v := hv.apply_eq_smul
  have h2 : B b v = c • B a v := by
    rw [LinearEquiv.symm_apply_eq, map_smul] at h1
    exact h1
  have h3 : B (b - c • a) v = 0 := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h2, sub_self]
  have h4 := congrFun ((hB _ _ h3).resolve_right hv.2) ⟨1, hn⟩
  simp [a, b] at h4

/-- In odd dimension each real operator has an eigenvalue. -/
theorem exists_real {n : ℕ} (hn : Odd n) (T : Module.End ℝ (Fin n → ℝ)) :
    ∃ c, HasEigenvalue T c := by
  have h : Odd T.charpoly.natDegree := by
    rwa [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  obtain ⟨c, hc⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree h
  exact ⟨c, (hasEigenvalue_iff_isRoot_charpoly T c).2 hc⟩

/-- The multiplication of complex numbers, written on the real plane:
`(a, b) · (c, d) = (ac - bd, ad + bc)`. -/
def times : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ![x 0 * y 0 - x 1 * y 1, x 0 * y 1 + x 1 * y 0])
    (fun x x' y => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)
    (fun x y y' => by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y => by ext i; fin_cases i <;> simp <;> ring)

/-- The claim `m6`. -/
theorem certificate :
    -- over the real numbers: if `n` is odd, then `n = 1`
    (∀ n : ℕ, Odd n → ∀ B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      (∀ x y, B x y = 0 → x = 0 ∨ y = 0) → n = 1) ∧
    -- over the complex numbers: `n` is at most 1
    (∀ (n : ℕ) (B : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
      (∀ x y, B x y = 0 → x = 0 ∨ y = 0) → n ≤ 1) ∧
    -- on the real plane `times` is the multiplication of complex numbers, and it is such a product
    (∀ x y : Fin 2 → ℝ, (⟨times x y 0, times x y 1⟩ : ℂ) = ⟨x 0, x 1⟩ * ⟨y 0, y 1⟩) ∧
    (∀ x y : Fin 2 → ℝ, times x y = 0 → x = 0 ∨ y = 0) := by
  have mul : ∀ x y : Fin 2 → ℝ,
      (⟨times x y 0, times x y 1⟩ : ℂ) = ⟨x 0, x 1⟩ * ⟨y 0, y 1⟩ := fun x y => by
    apply Complex.ext <;> simp [times]
  have zero : ∀ x : Fin 2 → ℝ, (⟨x 0, x 1⟩ : ℂ) = 0 → x = 0 := fun x h => by
    ext i
    fin_cases i
    exacts [congrArg Complex.re h, congrArg Complex.im h]
  refine ⟨fun n hn B hB => ?_, fun n B hB => ?_, mul, fun x y h => ?_⟩
  · have h1 := le_one (exists_real hn) B hB
    have h2 := hn.pos
    omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le 1
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact le_one (fun T => exists_eigenvalue T) B hB
  · have h1 := mul x y
    rw [h] at h1
    exact (mul_eq_zero.1 h1.symm).imp (zero x) (zero y)

end Arche.Developments.QuarterTurn.Claim6
