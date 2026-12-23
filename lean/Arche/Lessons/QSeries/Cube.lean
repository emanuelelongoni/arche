import Mathlib
import Arche.Lessons.QSeries.Shared

namespace Arche.Lessons.QSeries.Cube
open PowerSeries PowerSeries.WithPiTopology Finset Shared
open Arche.Lessons.Partitions.Recursion (E)
open LaurentPolynomial (T T_add T_zero)
noncomputable section

/-- The coefficient ring `ℤ[z, z⁻¹]`, with the discrete topology; `T n` is `z^n`. -/
abbrev L := LaurentPolynomial ℤ
instance : TopologicalSpace L := ⊥
instance : DiscreteTopology L := ⟨rfl⟩

lemma signed (n : ℤ) :
    (-T 1 : L)^n.toNat * (-T (-1))^(-n).toNat = (-1)^n.natAbs * T n := by
  rw [neg_pow (T 1 : L), neg_pow (T (-1) : L), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    mul_mul_mul_comm, ← pow_add, ← T_add]
  congr 2 <;> omega

/-- Step 1. The triple product after `q ↦ q^(1/2)` and `z ↦ -z q^(1/2)`. -/
theorem special :
    HasSum (fun n : ℤ => PowerSeries.C ((-1)^n.natAbs * T n : L) * X^tri n)
      ((∏' i : ℕ, (1 - PowerSeries.C (T 1 : L)*X^(i+1))) *
        (∏' i : ℕ, (1 - PowerSeries.C (T (-1) : L)*X^i)) * ∏' i : ℕ, (1 - (X : L⟦X⟧)^(i+1))) := by
  have h := triangular (-T 1 : L) (-T (-1)) (by rw [neg_mul_neg, ← T_add]; simp)
  have e : triTerm (-T 1 : L) (-T (-1)) =
      fun n : ℤ => PowerSeries.C ((-1)^n.natAbs * T n : L) * X^tri n :=
    funext fun n => by rw [triTerm, signed]
  rw [e] at h
  simp only [map_neg, neg_mul, ← sub_eq_add_neg] at h
  exact h

/-- `1 - z⁻¹` times a sum of consecutive powers telescopes. -/
lemma telescope (n : ℤ) (m : ℕ) :
    (1 - T (-1) : L) * ∑ i ∈ range m, T (n-i) = T n - T (n-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← T_add,
      show -1+(n-m) = n-((m+1:ℕ):ℤ) by push_cast; ring]
    ring

/-- The quotient `(-1)^n (z^n + z^(n-1) + ⋯ + z^(-n))` of the `n`-th pair by `1 - z⁻¹`. -/
def quotient (n : ℕ) : L⟦X⟧ :=
  PowerSeries.C ((-1)^n * ∑ i ∈ range (2*n+1), T ((n:ℤ)-i) : L) * X^tri n

/-- The terms for `n` and `-n-1` have the same power of `q` and opposite signs. -/
lemma pair (n : ℕ) :
    PowerSeries.C ((-1)^(n:ℤ).natAbs * T n : L) * X^tri n +
      PowerSeries.C ((-1)^(-((n:ℤ)+1)).natAbs * T (-((n:ℤ)+1)) : L) * X^tri (-((n:ℤ)+1)) =
    PowerSeries.C (1 - T (-1) : L) * quotient n := by
  have t := telescope n (2*n+1)
  rw [show (n:ℤ)-((2*n+1:ℕ):ℤ) = -((n:ℤ)+1) by push_cast; ring] at t
  rw [tri_symm, ← add_mul, ← map_add, quotient, ← mul_assoc, ← map_mul]
  congr 2
  rw [show (n:ℤ).natAbs = n by simp, show (-((n:ℤ)+1)).natAbs = n+1 by omega, pow_succ]
  linear_combination -(-1 : L)^n * t

lemma quotient_summable : Summable quotient := by
  apply summable_of_low
  intro i j h
  have : i ≤ i*(i+1)/2 + 0 := by
    have : i*2 ≤ i*(i+1) := by nlinarith
    omega
  rw [quotient, tri_nat, coeff_mul_X_pow', ite_eq_right (by omega)]

/-- Step 2, division by the factor `1 - z⁻¹`, which vanishes at `z = 1`. -/
theorem divided :
    HasSum quotient
      ((∏' i : ℕ, (1 - PowerSeries.C (T 1 : L)*X^(i+1))) *
        (∏' i : ℕ, (1 - PowerSeries.C (T (-1) : L)*X^(i+1))) *
        ∏' i : ℕ, (1 - (X : L⟦X⟧)^(i+1))) := by
  have first : ∏' i : ℕ, (1 - PowerSeries.C (T (-1) : L)*X^i) =
      PowerSeries.C (1 - T (-1) : L) * ∏' i : ℕ, (1 - PowerSeries.C (T (-1) : L)*X^(i+1)) := by
    rw [tprod_eq_zero_mul']
    · simp
    · simpa only [neg_mul, ← sub_eq_add_neg] using
        converge (-PowerSeries.C (T (-1) : L)) (fun i => i+1) (fun i => by omega)
  have paired := special.nat_add_neg_add_one
  simp only [pair, first] at paired
  have factor := (quotient_summable.hasSum.mul_left (PowerSeries.C (1 - T (-1) : L))).unique paired
  have nonzero : PowerSeries.C (1 - T (-1) : L) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ PowerSeries.C_injective, sub_eq_zero]
    intro h
    have := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) h
    norm_num at this
  rw [show ∀ a b c d : L⟦X⟧, a*(b*c)*d = b*(a*c*d) by intros; ring] at factor
  rw [← mul_left_cancel₀ nonzero factor]
  exact quotient_summable.hasSum

/-- The value at `z = 1`. -/
def one : L →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

lemma one_T (n : ℤ) : one (T n) = 1 := by simp [one]

/-- The product with `z^e` in its factors becomes Euler's product at `z = 1`. -/
lemma product_at_one (c : L) (hc : one c = 1) :
    PowerSeries.map one (∏' i : ℕ, (1 - PowerSeries.C c*X^(i+1))) = E := by
  have m : Multipliable fun i : ℕ => 1 - PowerSeries.C c*X^(i+1) := by
    simpa only [neg_mul, ← sub_eq_add_neg] using
      converge (-PowerSeries.C c) (fun i => i+1) (fun i => by omega)
  rw [m.map_tprod _ (continuous_map one)]
  simp [E, hc]

/-- The formula for the cube of `E = ∏ (1 - q^m)`. -/
theorem formula : HasSum (fun n : ℕ => PowerSeries.C ((-1)^n * (2*n+1) : ℤ) * X^(n*(n+1)/2))
    (E^3) := by
  have h := divided.map (PowerSeries.map one) (continuous_map one)
  have last := product_at_one 1 (map_one _)
  simp only [map_one, one_mul] at last
  rw [map_mul, map_mul, product_at_one _ (one_T _), product_at_one _ (one_T _), last,
    show E*E*E = E^3 by ring] at h
  convert h using 1
  funext n
  simp [quotient, one_T, tri_nat]

lemma triangles : StrictMono fun s : ℕ => s*(s+1)/2 := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [show (s+1)*(s+1+1) = s*(s+1)+(s+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide)]
  omega

/-- The coefficient at a triangular number. -/
theorem at_triangle (s : ℕ) : coeff (s*(s+1)/2) (E^3) = ((-1)^s * (2*s+1) : ℤ) := by
  have h := hasSum_iff_hasSum_coeff ℤ |>.mp formula (s*(s+1)/2)
  have g := hasSum_single (f := fun n : ℕ => coeff (s*(s+1)/2)
    (PowerSeries.C ((-1)^n * (2*n+1) : ℤ) * X^(n*(n+1)/2))) s (by
      intro n hn
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (fun e => hn (triangles.injective e).symm), mul_zero])
  rw [h.unique g, coeff_C_mul, coeff_X_pow_self, mul_one]

/-- The other coefficients vanish. -/
theorem off_triangles (e : ℕ) (h : ∀ s : ℕ, s*(s+1)/2 ≠ e) : coeff e (E^3) = 0 := by
  refine (hasSum_iff_hasSum_coeff ℤ |>.mp formula e).unique ?_
  convert hasSum_zero using 1
  funext n
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (h n).symm, mul_zero]

/-- nt.q-series.cube.proof. Jacobi's formula for `∏ (1 - q^m)^3`, with convergence of both sides
and the first coefficients. -/
theorem cube :
    Multipliable (fun m : ℕ => (1 - (X : ℤ⟦X⟧)^(m+1))^3) ∧
    HasSum (fun n : ℕ => PowerSeries.C ((-1)^n * (2*n+1) : ℤ) * X^(n*(n+1)/2))
      (∏' m : ℕ, (1 - (X : ℤ⟦X⟧)^(m+1))^3) ∧
    ∀ j < 15, coeff j (∏' m : ℕ, (1 - (X : ℤ⟦X⟧)^(m+1))^3) =
      coeff j (1 - 3*X + 5*X^3 - 7*X^6 + 9*X^10 : ℤ⟦X⟧) := by
  have m := multipliable_one_sub_X_pow ℤ
  have e : ∏' m : ℕ, (1 - (X : ℤ⟦X⟧)^(m+1))^3 = E^3 := (m.hasProd.pow 3).tprod_eq
  rw [e]
  refine ⟨(m.hasProd.pow 3).multipliable, formula, fun j hj => ?_⟩
  have h := hasSum_iff_hasSum_coeff ℤ |>.mp formula j
  refine (h.unique (hasSum_sum_of_ne_finset_zero (s := range 5) fun n hn => ?_)).trans ?_
  · have := triangles.monotone (show 5 ≤ n by simpa using hn)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
  rw [← map_sum]
  congr 1
  simp only [sum_range_succ, sum_range_zero]
  norm_num [map_ofNat]
  ring

end
end Arche.Lessons.QSeries.Cube
