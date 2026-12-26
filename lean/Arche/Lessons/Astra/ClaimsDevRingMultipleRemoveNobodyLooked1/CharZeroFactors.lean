import Arche.Lessons.Rings.SimpleRoots
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.CharZeroFactors

open Polynomial UniqueFactorizationMonoid EuclideanDomain
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

/-- The factor left after removing g^(m-1) from the derivative is prime to g. -/
theorem derivative_order {g u : K[X]} (hg : Irreducible g) (hu : ¬ g ∣ u)
    {m : ℕ} (hm : 1 ≤ m) :
    g ^ (m - 1) ∣ derivative (g ^ m * u) ∧ ¬ g ^ m ∣ derivative (g ^ m * u) ∧
    multiplicity g (derivative (g ^ m * u)) = m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let w := C ((k + 1 : ℕ) : K) * (derivative g * u) + g * derivative u
  have eq : derivative (g ^ (k + 1) * u) = g ^ k * w := by
    rw [derivative_mul, derivative_pow, Nat.add_sub_cancel]
    unfold w
    ring
  have hn : ¬ g ∣ w := by
    unfold w
    rw [dvd_add_left (dvd_mul_right _ _)]
    have unit : IsUnit (C ((k + 1 : ℕ) : K)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr k.succ_ne_zero))
    intro h
    have d := (hg.prime.dvd_or_dvd (unit.dvd_mul_left.mp h)).resolve_right hu
    exact (degree_derivative_lt hg.ne_zero).not_ge
      (degree_le_of_dvd d (derivative_ne_zero.mpr hg.natDegree_pos.ne'))
  rw [eq, Nat.add_sub_cancel]
  have yes := dvd_mul_right (g ^ k) w
  have no : ¬ g ^ (k + 1) ∣ g ^ k * w := by
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hg.ne_zero)]
    exact hn
  exact ⟨yes, no, multiplicity_eq_of_dvd_of_not_dvd yes no⟩

/-- In characteristic zero every irreducible loses one copy on differentiation.
Dividing by any gcd leaves the product of the distinct normalized factors up to a unit. -/
theorem certificate :
    (∀ (g u : K[X]) (m : ℕ), Irreducible g → ¬ g ∣ u → 1 ≤ m →
      g ^ (m - 1) ∣ derivative (g ^ m * u) ∧ ¬ g ^ m ∣ derivative (g ^ m * u) ∧
      multiplicity g (derivative (g ^ m * u)) = m - 1) ∧
    ∀ f D : K[X], f ≠ 0 → Arche.Multiple.Greatest D f → Associated (f / D) (radical f) := by
  refine ⟨fun _ _ _ hg hu hm => derivative_order hg hu hm, ?_⟩
  intro f D hf hd
  have D0 := ne_zero_of_dvd_ne_zero hf hd.1
  have eq : D * (f / D) = f := EuclideanDomain.mul_div_cancel' D0 hd.1
  have q0 : f / D ≠ 0 := right_ne_zero_of_mul (eq ▸ hf)
  apply associated_of_dvd_dvd
  · have h := hd.2.2 _ (divRadical_dvd_self f) (divRadical_dvd_derivative f)
    apply (mul_dvd_mul_iff_left (ne_zero_of_dvd_ne_zero hf (divRadical_dvd_self f))).mp
    rw [divRadical_mul_radical]
    apply dvd_trans _ (dvd_of_eq eq)
    exact mul_dvd_mul h dvd_rfl
  · rw [radical_dvd_iff_primeFactors_subset q0]
    intro g hg
    rw [mem_primeFactors, mem_normalizedFactors_iff' hf] at hg
    rw [mem_primeFactors, mem_normalizedFactors_iff' q0]
    obtain ⟨irr, norm, dv⟩ := hg
    refine ⟨irr, norm, ?_⟩
    obtain ⟨u, e, hu⟩ :=
      (irr.prime.finiteMultiplicity_iff_ne_zero.mpr hf).exists_eq_pow_mul_and_not_dvd
    have pos : 1 ≤ multiplicity g f := Nat.pos_of_ne_zero fun hz => by
      rw [hz, pow_zero, one_mul] at e
      exact hu (e ▸ dv)
    by_contra h
    have cop := irr.coprime_iff_not_dvd.mpr h
    have pow : g ^ multiplicity g f ∣ D :=
      cop.pow_left.dvd_of_dvd_mul_right (by rw [eq]; exact ⟨u, e⟩)
    exact (derivative_order irr hu pos).2.1 (by rw [← e]; exact pow.trans hd.2.1)

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.CharZeroFactors
