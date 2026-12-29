import Mathlib

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Machine
open PowerSeries
noncomputable section

-- An arbitrary sequence is represented by its formal power series.
abbrev V := PowerSeries ℂ
abbrev Operator := V →ₗ[ℂ] V
def Clockless (T : Operator) := ∀ u : V, T (X*u) = X*T u

lemma split (u : V) :
    u = X * mk (fun i => coeff (i+1) u) + (coeff 0 u) • (1:V) := by
  rw [coeff_zero_eq_constantCoeff_apply, Algebra.smul_def, mul_one]
  exact eq_X_mul_shift_add_const u

-- Peel off a term at a time. After n+1 delays the tail cannot affect coefficient n.
lemma response (T : Operator) (h : Clockless T) (u : V) : T u = u * T 1 := by
  apply PowerSeries.ext
  intro n
  induction n generalizing u with
  | zero =>
    rw [split u, map_add, h, map_smul, add_mul, mul_assoc, smul_mul_assoc, one_mul]
    simp
  | succ n ih =>
    rw [split u, map_add, h, map_smul, add_mul, mul_assoc, smul_mul_assoc, one_mul,
      map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih]

def times (k : V) : Operator where
  toFun u := u*k
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

lemma clock (k : V) : Clockless (times k) := fun u => mul_assoc X u k

theorem certificate (T : Operator) (h : Clockless T) :
    (∀ u : ℕ → ℂ, ∀ n, coeff n (T (mk u)) =
      ∑ j ∈ Finset.range (n+1), coeff (n-j) (T 1) * u j) ∧
    T = times (T 1) ∧
    (∀ k : V, ∃ S : Operator, Clockless S ∧ S 1 = k) ∧
    (∀ S : Operator, Clockless S → ∀ u, T (S u) = S (T u)) ∧
    (Function.Bijective T ↔ coeff 0 (T 1) ≠ 0) ∧
    (coeff 0 (T 1) ≠ 0 → ∃ S : Operator, Clockless S ∧
      Function.LeftInverse S T ∧ Function.RightInverse S T) := by
  have inverse (hn : coeff 0 (T 1) ≠ 0) :
      ∃ S : Operator, Clockless S ∧ Function.LeftInverse S T ∧ Function.RightInverse S T := by
    have hu : IsUnit (T 1) := isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (by rwa [← coeff_zero_eq_constantCoeff_apply]))
    obtain ⟨k,hk⟩ := hu
    refine ⟨times ↑k⁻¹,clock _,?_,?_⟩
    · intro u
      change T u * ↑k⁻¹ = u
      rw [response T h, ← hk, mul_assoc, Units.mul_inv, mul_one]
    · intro u
      change T (u * ↑k⁻¹) = u
      rw [response T h, ← hk, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨?_,LinearMap.ext (response T h),fun k => ⟨times k,clock k,one_mul k⟩,?_,?_,inverse⟩
  · intro u n
    rw [response T h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (mk u) * coeff j (T 1))]
    simp only [coeff_mk,mul_comm]
  · intro S hs u
    rw [response T h (S u), response S hs (T u), response S hs u, response T h u]
    ring
  · constructor
    · intro hb hz
      obtain ⟨u,hu⟩ := hb.2 1
      rw [coeff_zero_eq_constantCoeff_apply] at hz
      rw [response T h] at hu
      have hh := congrArg (constantCoeff (R := ℂ)) hu
      simp [hz] at hh
    · intro hn
      obtain ⟨S,_,l,r⟩ := inverse hn
      exact ⟨l.injective,r.surjective⟩
end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Machine
