import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Nat.GCD.Basic

/-! The numerical hinge of Aluffi VII.5.14, following VII.5.12 and VII.5.13.
The class equation in the final statement is an explicit input. -/

namespace Arche.Witt
open Polynomial

theorem lostFour :
    0 < (4 : ℤ) ∧ 0 < (2 : ℤ) ∧ 0 < (12 : ℤ) ∧
    (4 : ℤ) ∣ 12 ∧ (2 : ℤ) ∣ 12 ∧ (12 : ℤ) / 2 = 6 ∧ ¬(4 : ℤ) ∣ (12 : ℤ) / 2 := by
  decide

theorem shareTwo :
    (cyclotomic 1 ℤ).eval 3 = 2 ∧ (cyclotomic 2 ℤ).eval 3 = 4 ∧
    (2 : ℤ) ∣ (cyclotomic 1 ℤ).eval 3 ∧ (2 : ℤ) ∣ (cyclotomic 2 ℤ).eval 3 := by
  rw [cyclotomic_one, cyclotomic_two]
  norm_num

variable {a d n : ℕ}

/-- The integer direction of V.2.13, quoted in VII.5.13. -/
theorem readExponents (ha : 1 < a) (divides : (a : ℤ)^d - 1 ∣ (a : ℤ)^n - 1) :
    d ∣ n := by
  apply (Nat.pow_sub_one_dvd_pow_sub_one_iff ha).mp
  have lower (k : ℕ) : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub (lower d), Nat.cast_sub (lower n)]
  simpa only [Nat.cast_pow, Nat.cast_one] using divides

/-- Separate exactly the denominator indices before evaluation. -/
theorem setAside (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) :
    X ^ n - 1 = ((X : ℤ[X]) ^ d - 1) * ∏ j ∈ n.divisors \ d.divisors, cyclotomic j ℤ := by
  have subset := Nat.divisors_subset_of_dvd hn.ne' h
  rw [← prod_cyclotomic_eq_X_pow_sub_one hn, ← prod_cyclotomic_eq_X_pow_sub_one hd,
    mul_comm, Finset.prod_sdiff subset]

theorem keepTop (hlt : d < n) :
    cyclotomic n ℤ ∣ ∏ j ∈ n.divisors \ d.divisors, cyclotomic j ℤ := by
  apply Finset.dvd_prod_of_mem
  exact Finset.mem_sdiff.mpr ⟨n.mem_divisors_self hlt.ne_bot, fun hj =>
    hlt.not_ge (Nat.divisor_le hj)⟩

/-- VII.5.13, with integer divisibility and exact integer quotient. -/
theorem quotientFactor (ha : 1 < a) (hd : 0 < d) (hlt : d < n)
    (divides : (a : ℤ)^d - 1 ∣ (a : ℤ)^n - 1) :
    (cyclotomic n ℤ).eval ↑a ∣ ((a : ℤ)^n - 1) / ((a : ℤ)^d - 1) := by
  have h := readExponents ha divides
  have split := setAside hd (hd.trans hlt) h
  have top := keepTop hlt
  have eq := congrArg (eval (a : ℤ)) split
  simp only [eval_sub, eval_X_pow, eval_one, eval_mul] at eq
  have positive : 0 < (a : ℤ)^d - 1 := sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast ha) hd.ne')
  rw [eq, Int.mul_ediv_cancel_left _ positive.ne']
  exact eval_dvd top

/-- VII.5.12. To attain the near end of the reverse triangle inequality
a primitive root would have to be on the positive real ray. -/
theorem farther (hn : 1 < n) (ha : 1 < a) (z : ℂ) (hz : IsPrimitiveRoot z n) :
    (a : ℝ) - 1 < ‖(a : ℂ) - z‖ := by
  have hn0 : n ≠ 0 := by omega
  have ha0 : 0 < (a : ℝ) := by positivity
  have off : ¬ SameRay ℝ ((a : ℝ) : ℂ) z := by
    rw [Complex.sameRay_iff]
    push Not
    refine ⟨by exact_mod_cast ha0.ne', hz.ne_zero hn0, ?_⟩
    rw [Complex.arg_ofReal_of_nonneg ha0.le, Ne, eq_comm, hz.arg_eq_zero_iff hn0]
    intro h
    subst z
    exact hn.ne' (hz.unique IsPrimitiveRoot.one)
  simpa only [Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ha0.le, hz.norm'_eq_one hn0,
    Complex.ofReal_natCast] using lt_norm_sub_of_not_sameRay off

theorem productBound (hn : 1 < n) (ha : 1 < a) :
    a - 1 < ((cyclotomic n ℤ).eval ↑a).natAbs := by
  have hn0 := zero_lt_one.trans hn
  have ha1 : 1 < (a : ℝ) := by exact_mod_cast ha
  have root := Complex.isPrimitiveRoot_exp n hn0.ne'
  have existsRoot : (primitiveRoots n ℂ).Nonempty :=
    ⟨_, (mem_primitiveRoots hn0).mpr root⟩
  have strict : (∏ _z ∈ primitiveRoots n ℂ, ((a : ℝ) - 1)) <
      ∏ z ∈ primitiveRoots n ℂ, ‖(a : ℂ) - z‖ :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => sub_pos.mpr ha1)
      (fun z hz => farther hn ha z ((mem_primitiveRoots hn0).mp hz)) existsRoot
  have lower : (a : ℝ) - 1 ≤ ∏ _z ∈ primitiveRoots n ℂ, ((a : ℝ) - 1) := by
    rw [Finset.prod_const]
    have h : (1 : ℝ) ≤ a - 1 := by
      have h' : (2 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    simpa using pow_le_pow_right₀ h (Finset.card_pos.mpr existsRoot)
  have bound : (a : ℝ) - 1 < ‖(cyclotomic n ℂ).eval ↑a‖ := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots root, eval_prod, norm_prod]
    simpa only [eval_sub, eval_X, eval_C] using lower.trans_lt strict
  have transport := cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom ℂ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at transport
  rw [transport, Complex.norm_intCast] at bound
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub ha.le, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
  exact bound

theorem smallDivisor (hn : 0 < n) (ha : 1 < a)
    (divides : (cyclotomic n ℤ).eval ↑a ∣ (a : ℤ) - 1) : n = 1 := by
  by_contra h
  have upper := Int.natAbs_dvd_natAbs.mpr divides
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub ha.le, Int.natAbs_natCast] at upper
  exact (productBound (by omega : 1 < n) ha).not_ge (Nat.le_of_dvd (by omega) upper)

/-- VII.5.14(iv). Fin r allows repeated dimensions and an empty sum. -/
theorem classEquation {q n r : ℕ} (hq : 1 < q) (hn : 0 < n) (d : Fin r → ℕ)
    (bounds : ∀ i, 0 < d i ∧ d i < n)
    (exactDiv : ∀ i, (q : ℤ) ^ d i - 1 ∣ (q : ℤ) ^ n - 1)
    (eq : (q : ℤ) ^ n - 1 = ((q : ℤ) - 1) +
      ∑ i, ((q : ℤ) ^ n - 1) / ((q : ℤ) ^ d i - 1)) :
    (cyclotomic n ℤ).eval ↑q ∣ (q : ℤ) - 1 ∧ n = 1 := by
  have total : (cyclotomic n ℤ).eval ↑q ∣ (q : ℤ) ^ n - 1 := by
    simpa only [eval_sub, eval_X_pow, eval_one] using
      eval_dvd (cyclotomic.dvd_X_pow_sub_one n ℤ) (x := (q : ℤ))
  have classes : (cyclotomic n ℤ).eval ↑q ∣ ∑ i, ((q : ℤ) ^ n - 1) / ((q : ℤ) ^ d i - 1) :=
    Finset.dvd_sum fun i _ => quotientFactor hq (bounds i).1 (bounds i).2 (exactDiv i)
  rw [eq, Int.dvd_add_left classes] at total
  exact ⟨total, smallDivisor hn hq total⟩

theorem newBase :
    (4 : ℤ)^1 - 1 = 3 ∧ (4 : ℤ)^3 - 1 = 63 ∧
    (4 : ℤ)^1 - 1 ∣ (4 : ℤ)^3 - 1 ∧
    ((4 : ℤ)^3 - 1) / ((4 : ℤ)^1 - 1) = 21 ∧
    (cyclotomic 3 ℤ).eval 4 = 21 ∧
    (cyclotomic 3 ℤ).eval 4 ∣ ((4 : ℤ)^3 - 1) / ((4 : ℤ)^1 - 1) := by
  have h : (4 : ℤ)^1 - 1 ∣ (4 : ℤ)^3 - 1 := by decide
  refine ⟨by decide, by decide, h, by decide, ?_, quotientFactor (a := 4) (by decide) (by decide) (by decide) h⟩
  rw [cyclotomic_three]
  norm_num

theorem equalIndices :
    1 < (4 : ℕ) ∧ 0 < (3 : ℕ) ∧ 3 ≤ (3 : ℕ) ∧
    (4 : ℤ)^3 - 1 ∣ (4 : ℤ)^3 - 1 ∧
    ((4 : ℤ)^3 - 1) / ((4 : ℤ)^3 - 1) = 1 ∧
    ¬ (cyclotomic 3 ℤ).eval 4 ∣ ((4 : ℤ)^3 - 1) / ((4 : ℤ)^3 - 1) := by
  rw [newBase.2.2.2.2.1]
  decide

end Arche.Witt
