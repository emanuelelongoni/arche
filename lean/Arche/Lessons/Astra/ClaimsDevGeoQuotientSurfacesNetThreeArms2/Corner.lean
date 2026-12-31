import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Corner

open Filter Topology Finset

/-- Lines are indexed as in the chain theorem. A crossing is indexed by
the smaller of two consecutive indices, since there are no triple points. -/
theorem six :
    (Icc 1 (6 - 1 : ℕ)).card = 5 ∧
    ((Icc 1 (6 - 1 : ℕ)).filter fun k => k + 1 ∈ Icc 1 (6 - 1 : ℕ)).card = 4 ∧
    (∀ t : ℂ, t ≠ 0 → (2 * t^2)^2 / t^4 = 4) ∧
    Tendsto (fun t : ℂ => (2 * t^2)^2 / t^4) (𝓝[≠] 0) (𝓝 4) := by
  have eq (t : ℂ) (ht : t ≠ 0) : (2 * t^2)^2 / t^4 = 4 := by
    field_simp
    ring
  refine ⟨by decide, by decide, eq, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (eq t ht).symm

/-- The first three assertions hold throughout each scalar orbit.
The fourth fails already at (1,1). -/
theorem notInverse :
    let η := Complex.exp (2 * Real.pi * Complex.I / 3)
    let values := fun s t : ℂ => (s^3, s^2*t, s*t^2, t^3)
    (∀ (j : ℕ) (s t : ℂ), values (η^j*s) (η^j*t) = values s t) ∧
    values 0 0 = (0,0,0,0) ∧
    (∀ (j : ℕ) (s t : ℂ), s ≠ 0 → (η^j*t)/(η^j*s) = t/s) ∧
    (∀ s t : ℂ, (η*s)/(η*t)^2 = η⁻¹ * (s/t^2)) ∧
    ¬ (∀ s t : ℂ, t ≠ 0 → (η*s)/(η*t)^2 = s/t^2) := by
  intro η values
  have hp : IsPrimitiveRoot η 3 := by
    simpa [η] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hn := hp.ne_zero (by decide)
  refine ⟨?_, by norm_num [values], ?_, ?_, ?_⟩
  · intro j s t
    have e : (η^j)^3 = 1 := by rw [pow_right_comm, hp.pow_eq_one, one_pow]
    simp only [values, mul_pow, e, one_mul, Prod.mk.injEq, true_and, and_true]
    constructor
    · linear_combination s^2*t * e
    · linear_combination s*t^2 * e
  · intro j s t _
    exact mul_div_mul_left _ _ (pow_ne_zero _ hn)
  · intro s t
    rw [mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv, ← inv_pow]
    have h : η * η⁻¹ = 1 := mul_inv_cancel₀ hn
    linear_combination s * η⁻¹ * (t^2)⁻¹ * h
  · intro h
    have e := h 1 1 one_ne_zero
    simp only [mul_one, one_pow, div_one] at e
    have h1 := (div_eq_one_iff_eq (pow_ne_zero 2 hn)).mp e
    have : η = 1 := mul_left_cancel₀ hn (by rw [mul_one, ← sq, ← h1])
    exact hp.ne_one (by decide) this

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Corner

