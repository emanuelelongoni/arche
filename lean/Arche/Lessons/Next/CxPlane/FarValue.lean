import Arche.Lessons.Next.CxPlane.RootsOfUnity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

/-!
Certificate for `x.ana.plane.far-value.solution`.

The polynomial of part (a) is a monic `p : ℂ[X]` of degree `n`. The pins of part (b) are the values
of a function `ζ : Fin n → ℂ` on the circle; two pins may stand at the same place. They are the
corners of a regular polygon if they are different and have the same `n`-th power.
-/

namespace Arche.Lessons.Next.CxPlane.FarValue

open Complex Polynomial Finset Metric
open Arche.Lessons.Next.CxPlane.RootsOfUnity

/-- The product of the distances from `z` to the pins. -/
noncomputable def product {n : ℕ} (ζ : Fin n → ℂ) (z : ℂ) : ℝ := ∏ i, dist z (ζ i)

/-- If `η ^ n = c₀`, the values at the `n` points `η ω` have the sum `2 n c₀`. -/
theorem sum_values {n : ℕ} (hn : 0 < n) {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree = n) {η : ℂ}
    (hη : η ^ n = p.coeff 0) : ∑ ω ∈ Ω n, p.eval (η * ω) = n * (2 * p.coeff 0) := by
  have e : ∑ ω ∈ Ω n, p.eval (η * ω) =
      ∑ k ∈ range (n + 1), p.coeff k * η ^ k * ∑ ω ∈ Ω n, ω ^ k := by
    simp_rw [eval_eq_sum_range, hd, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun ω _ => by ring
  have top : ∑ ω ∈ Ω n, ω ^ n = n := by
    rw [sum_congr rfl fun ω h => (mem_Ω hn ω).1 h]
    simp [card_Ω hn]
  have lead : p.coeff n = 1 := hd ▸ hp.coeff_natDegree
  rw [e, sum_range_succ, top, lead, hη, sum_eq_single_of_mem 0 (mem_range.2 hn)]
  · simp only [pow_zero, sum_const, card_Ω hn, nsmul_eq_mul]
    ring
  · intro k hk h₀
    have := sum_zpow hn (m := k) (abs_pos.2 (by omega)) (by
      rw [Nat.abs_cast]; exact_mod_cast mem_range.1 hk)
    simp only [zpow_natCast] at this
    rw [this, mul_zero]

/-- Part (a): one of the points with `z ^ n = c₀` will do. -/
theorem far {n : ℕ} (hn : 0 < n) {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree = n)
    (h₀ : ‖p.coeff 0‖ = 1) : ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ n = p.coeff 0 ∧ 2 ≤ ‖p.eval z‖ := by
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (p.coeff 0) hn
  have hs := sum_values hn hp hd hη
  obtain ⟨ω, hω, h⟩ : ∃ ω ∈ Ω n, 2 ≤ ‖p.eval (η * ω)‖ := by
    by_contra! hlt
    have ne : (Ω n).Nonempty := card_pos.1 (by rw [card_Ω hn]; exact hn)
    have h₁ := (norm_sum_le (Ω n) fun ω => p.eval (η * ω)).trans_lt (sum_lt_sum_of_nonempty ne hlt)
    rw [hs, norm_mul, norm_mul, h₀, sum_const, card_Ω hn, nsmul_eq_mul] at h₁
    simp at h₁
  have pw : (η * ω) ^ n = p.coeff 0 := by rw [mul_pow, hη, (mem_Ω hn ω).1 hω, mul_one]
  refine ⟨η * ω, ?_, pw, h⟩
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 ?_
  rw [← norm_pow, pw, h₀]

/-- The product of the distances is the absolute value of a monic polynomial. -/
theorem product_eq {n : ℕ} (ζ : Fin n → ℂ) (z : ℂ) :
    product ζ z = ‖(∏ i, (X - C (ζ i))).eval z‖ := by
  rw [eval_prod, norm_prod]
  simp [product, dist_eq_norm]

/-- Part (b), the first half. -/
theorem pins {n : ℕ} (hn : 0 < n) (ζ : Fin n → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ 2 ≤ product ζ z := by
  have h₀ : ‖(∏ i, (X - C (ζ i))).coeff 0‖ = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_prod, norm_prod]
    simp [hζ]
  obtain ⟨z, hz, -, h⟩ := far hn (monic_prod_X_sub_C ζ univ) (by simp) h₀
  exact ⟨z, hz, by rwa [product_eq]⟩

/-- For the corners of a regular polygon the polynomial is `z ^ n - u`. -/
theorem polygon_poly {n : ℕ} (hn : 0 < n) {ζ : Fin n → ℂ} (inj : Function.Injective ζ) {u : ℂ}
    (hu : ∀ i, ζ i ^ n = u) : ∏ i, (X - C (ζ i)) = X ^ n - C u := by
  have m₁ : (∏ i, (X - C (ζ i))).Monic := monic_prod_X_sub_C ζ univ
  have m₂ : (X ^ n - C u).Monic := monic_X_pow_sub_C u hn.ne'
  have d₁ : (∏ i, (X - C (ζ i))).degree = (n : WithBot ℕ) := by simp [degree_prod]
  have d₂ : (X ^ n - C u).degree = (n : WithBot ℕ) := degree_X_pow_sub_C hn u
  refine eq_of_degree_sub_lt_of_eval_index_eq univ inj.injOn ?_ fun i hi => ?_
  · have := degree_sub_lt_left (d₁.trans d₂.symm) m₁.ne_zero (by rw [m₁, m₂])
    rw [d₁] at this
    simpa using this
  · rw [eval_prod, prod_eq_zero hi (by simp)]
    simp [hu]

/-- Part (b), the second half: for a regular polygon the greatest product is `2`. -/
theorem polygon {n : ℕ} (hn : 0 < n) {ζ : Fin n → ℂ} (inj : Function.Injective ζ)
    (hζ : ∀ i, ‖ζ i‖ = 1) {u : ℂ} (hu : ∀ i, ζ i ^ n = u) :
    IsGreatest (product ζ '' sphere 0 1) 2 := by
  have nu : ‖u‖ = 1 := by rw [← hu ⟨0, hn⟩, norm_pow, hζ, one_pow]
  have le : ∀ z : ℂ, ‖z‖ = 1 → product ζ z ≤ 2 := by
    intro z hz
    rw [product_eq, polygon_poly hn inj hu]
    have := norm_sub_le (z ^ n) u
    rw [norm_pow, hz, one_pow, nu] at this
    simpa [one_add_one_eq_two] using this
  obtain ⟨z, hz, h⟩ := pins hn ζ hζ
  refine ⟨⟨z, by simpa using hz, le_antisymm (le z hz) h⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact le w (by simpa using hw)

/-- `x.ana.plane.far-value`, both parts. -/
theorem farValue (n : ℕ) (hn : 1 ≤ n) :
    -- (a)
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → ‖p.coeff 0‖ = 1 →
      ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ n = p.coeff 0 ∧ 2 ≤ ‖p.eval z‖) ∧
    -- (b) for all places of the pins
    (∀ ζ : Fin n → ℂ, (∀ i, ‖ζ i‖ = 1) → ∃ z : ℂ, ‖z‖ = 1 ∧ 2 ≤ ∏ i, dist z (ζ i)) ∧
    -- (b) for the corners of a regular polygon
    (∀ ζ : Fin n → ℂ, Function.Injective ζ → (∀ i, ‖ζ i‖ = 1) → (∃ u : ℂ, ∀ i, ζ i ^ n = u) →
      IsGreatest ((fun z => ∏ i, dist z (ζ i)) '' sphere 0 1) 2) ∧
    -- such places exist
    ∃ ζ : Fin n → ℂ, Function.Injective ζ ∧ (∀ i, ‖ζ i‖ = 1) ∧ ∀ i, ζ i ^ n = 1 := by
  refine ⟨fun p hp hd h₀ => far hn hp hd h₀, fun ζ hζ => pins hn ζ hζ,
    fun ζ inj hζ ⟨u, hu⟩ => polygon hn inj hζ hu, ?_⟩
  have prim : IsPrimitiveRoot (exp (2 * Real.pi * I / n)) n := isPrimitiveRoot_exp n (Nat.one_le_iff_ne_zero.1 hn)
  set ζ : ℂ := exp (2 * Real.pi * I / n)
  have pw : ∀ i : Fin n, (ζ ^ (i : ℕ)) ^ n = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, prim.pow_eq_one, one_pow]
  exact ⟨fun i => ζ ^ (i : ℕ),
    fun i j h => Fin.ext (prim.pow_inj i.2 j.2 h),
    fun i => norm_eq_one_of_pow_eq_one (pw i) (Nat.one_le_iff_ne_zero.1 hn), pw⟩

end Arche.Lessons.Next.CxPlane.FarValue
