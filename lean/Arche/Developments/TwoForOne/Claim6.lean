import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwoForOne.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.dimension.equal.two-for-one`,
stated in the problem "Dividing without a formula".
-/

open Polynomial

/-- The set `A` of all numbers `a + b r + c r^2` with rational `a`, `b`, `c`. -/
def A (r : ℝ) : Set ℝ := {x | ∃ a b c : ℚ, x = a + b * r + c * r ^ 2}

/-- The set `Q[t]` of all numbers `p(t)`, where `p` is a polynomial with rational coefficients. -/
def Qt (t : ℝ) : Set ℝ := {x | ∃ p : ℚ[X], x = aeval t p}

/-- `(a, b, c) ↦ a + b r + c r^2` as a linear map over the rational numbers. -/
noncomputable def comb (r : ℝ) : (Fin 3 → ℚ) →ₗ[ℚ] ℝ :=
  Fintype.linearCombination ℚ ![1, r, r ^ 2]

theorem mem_range_comb {r x : ℝ} : x ∈ LinearMap.range (comb r) ↔ x ∈ A r := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, v 2, by
      simp [comb, Fintype.linearCombination_apply, Fin.sum_univ_three, Rat.smul_def]⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨![a, b, c], by
      simp [comb, Fintype.linearCombination_apply, Fin.sum_univ_three, Rat.smul_def]⟩

theorem mul_mem {r : ℝ} (hr : r ^ 3 = 2) {x y : ℝ} (hx : x ∈ A r) (hy : y ∈ A r) :
    x * y ∈ A r := by
  obtain ⟨a, b, c, rfl⟩ := hx
  obtain ⟨a', b', c', rfl⟩ := hy
  refine ⟨a * a' + 2 * (b * c' + c * b'), a * b' + b * a' + 2 * (c * c'),
    a * c' + b * b' + c * a', ?_⟩
  push_cast
  linear_combination ((b : ℝ) * c' + c * b' + c * c' * r) * hr

/-- Multiplication by `s ≠ 0` is an injective linear map of the space `A`, which has finite
dimension over the rational numbers. So it is surjective and reaches 1. -/
theorem inv_mem {r : ℝ} (hr : r ^ 3 = 2) {s : ℝ} (hs : s ∈ A r) (h0 : s ≠ 0) : 1 / s ∈ A r := by
  let T : LinearMap.range (comb r) →ₗ[ℚ] LinearMap.range (comb r) :=
    (LinearMap.mulLeft ℚ s).restrict fun _ hx =>
      mem_range_comb.2 (mul_mem hr hs (mem_range_comb.1 hx))
  have hT : ∀ x, ((T x : LinearMap.range (comb r)) : ℝ) = s * x := fun _ => rfl
  have hinj : Function.Injective T := fun x y h => Subtype.ext <| mul_left_cancel₀ h0 <| by
    rw [← hT, ← hT, h]
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj
    ⟨1, mem_range_comb.2 ⟨1, 0, 0, by simp⟩⟩
  have hx' : s * (x : ℝ) = 1 := by rw [← hT, hx]
  rw [one_div, ← eq_inv_of_mul_eq_one_right hx']
  exact mem_range_comb.1 x.2

/-- There is exactly one real number with `r^3 = 2`. -/
theorem existsUnique_cbrt : ∃! r : ℝ, r ^ 3 = 2 := by
  refine ⟨(2 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num), ?_⟩
  intro r hr
  have h := Real.rpow_inv_natCast_pow (x := 2) (n := 3) (by norm_num) (by norm_num)
  have h3 : Odd 3 := by decide
  exact h3.strictMono_pow.injective (hr.trans h.symm)

/-- The claim `m6`. -/
theorem certificate :
    -- there is exactly one real number `r` with `r^3 = 2`
    (∃! r : ℝ, r ^ 3 = 2) ∧
    -- `A` is closed under sums and products, and under `1 / s` for `s` other than 0
    (∀ r : ℝ, r ^ 3 = 2 →
      (∀ x ∈ A r, ∀ y ∈ A r, x + y ∈ A r) ∧ (∀ x ∈ A r, ∀ y ∈ A r, x * y ∈ A r) ∧
      (∀ s ∈ A r, s ≠ 0 → 1 / s ∈ A r)) ∧
    -- if `t` is a root of no polynomial other than 0 with rational coefficients, then `t` is not 0,
    -- multiplication by `t` maps `Q[t]` to itself and is injective there, and `1 / t` is not in
    -- `Q[t]`
    (∀ t : ℝ, (∀ p : ℚ[X], p ≠ 0 → aeval t p ≠ 0) →
      t ≠ 0 ∧ (∀ x ∈ Qt t, t * x ∈ Qt t) ∧ Set.InjOn (fun x => t * x) (Qt t) ∧
      1 / t ∉ Qt t) ∧
    -- there is such a number `t`
    (∃ t : ℝ, ∀ p : ℚ[X], p ≠ 0 → aeval t p ≠ 0) := by
  refine ⟨existsUnique_cbrt, fun r hr => ⟨?_, fun x hx y hy => mul_mem hr hx hy,
    fun s hs h0 => inv_mem hr hs h0⟩, fun t ht => ?_, ?_⟩
  · intro x hx y hy
    exact mem_range_comb.1 (add_mem (mem_range_comb.2 hx) (mem_range_comb.2 hy))
  · have h0 : t ≠ 0 := by simpa using ht X X_ne_zero
    refine ⟨h0, ?_, fun x _ y _ h => mul_left_cancel₀ h0 h, ?_⟩
    · rintro x ⟨p, rfl⟩
      exact ⟨X * p, by simp⟩
    · rintro ⟨p, hp⟩
      refine ht (X * p - 1) (fun h => ?_) ?_
      · simpa using congrArg (eval 0) h
      · rw [map_sub, map_mul, aeval_X, ← hp, map_one, mul_one_div_cancel h0, sub_self]
  · have h : Transcendental ℚ (liouvilleNumber ((2 : ℕ) : ℝ)) :=
      fun h => transcendental_liouvilleNumber le_rfl
        ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h)
    exact ⟨_, fun p hp h' => h ⟨p, hp, h'⟩⟩

end Arche.Developments.TwoForOne.Claim6
