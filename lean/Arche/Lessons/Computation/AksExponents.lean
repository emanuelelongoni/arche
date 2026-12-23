import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
Certificate for `nt.computation.aks-exponents`: the exponents that can be moved inside a polynomial
with coefficients in the prime field, at the `r`-th roots of unity of a field of characteristic `p`.
-/

namespace Arche.Lessons.Computation.AksExponents

open Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] {r : ℕ}

/-- The integer `m ≥ 1` is good for `f`: `f(η) ^ m = f(η ^ m)` for all `η ∈ K` with `η ^ r = 1`.
The structure of an algebra over `ZMod p` says that `K` has characteristic `p`. -/
def Good (K : Type*) [Field K] [Algebra (ZMod p) K] (r m : ℕ) (f : (ZMod p)[X]) : Prop :=
  1 ≤ m ∧ ∀ η : K, η ^ r = 1 → (aeval η f) ^ m = aeval (η ^ m) f

/-- The powers of an element of `μ` are in `μ`. -/
lemma pow_mem {η : K} (h : η ^ r = 1) (m : ℕ) : (η ^ m) ^ r = 1 := by
  rw [pow_right_comm, h, one_pow]

/-- Step 1, part (a). -/
theorem good_mul {f : (ZMod p)[X]} {m m' : ℕ} (h : Good K r m f) (h' : Good K r m' f) :
    Good K r (m * m') f := by
  refine ⟨Nat.mul_pos h.1 h'.1, fun η hη => ?_⟩
  rw [pow_mul, h.2 η hη, h'.2 _ (pow_mem hη m), ← pow_mul]

/-- Step 2, part (b). -/
theorem good_product {f g : (ZMod p)[X]} {m : ℕ} (hf : Good K r m f) (hg : Good K r m g) :
    Good K r m (f * g) :=
  ⟨hf.1, fun η hη => by rw [map_mul, mul_pow, hf.2 η hη, hg.2 η hη, map_mul]⟩

/-- Step 3. At every element of `K` the exponent `p` can be moved inside. The `p`-th power is
additive, and it fixes the coefficients. -/
theorem step_three (f : (ZMod p)[X]) (η : K) : (aeval η f) ^ p = aeval (η ^ p) f := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card, pow_right_comm]

/-- Part (c). -/
theorem good_char (f : (ZMod p)[X]) : Good K r p f :=
  ⟨(Fact.out : p.Prime).one_le, fun η _ => step_three f η⟩

/-- Step 4, part (d). -/
theorem good_div {f : (ZMod p)[X]} {m : ℕ} (h : Good K r (p * m) f) : Good K r m f := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  refine ⟨Nat.pos_of_ne_zero fun h0 => by have := h.1; simp [h0] at this, fun η hη => ?_⟩
  have powers : ((aeval η f) ^ m) ^ p = (aeval (η ^ m) f) ^ p := by
    rw [← pow_mul, mul_comm m p, h.2 η hη, step_three, ← pow_mul, mul_comm m p]
  have difference : ((aeval η f) ^ m - aeval (η ^ m) f) ^ p = 0 := by
    rw [sub_pow_char, powers, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 difference)

/-- Step 5, part (e). -/
theorem good_of_congruence (hr : 1 ≤ r) {n : ℕ} (hn : 2 ≤ n) (hpn : p ∣ n) (a : ℤ)
    (h : ((X + C (a : ZMod n)) ^ n) %ₘ (X ^ r - 1 : (ZMod n)[X])
      = (X ^ n + C (a : ZMod n)) %ₘ (X ^ r - 1)) :
    Good K r n (X + C (a : ZMod p)) := by
  have monic : (X ^ r - 1 : (ZMod n)[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  have multiple : (X ^ r - 1 : (ZMod n)[X]) ∣
      (X + C (a : ZMod n)) ^ n - (X ^ n + C (a : ZMod n)) := by
    rw [← modByMonic_eq_zero_iff_dvd monic, sub_modByMonic, h, sub_self]
  obtain ⟨g, hg⟩ := multiple
  -- reduce the coefficients modulo `p`
  have reduced := congrArg (Polynomial.map (ZMod.castHom hpn (ZMod p))) hg
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
    map_X, map_intCast, Polynomial.map_one] at reduced
  refine ⟨by omega, fun η hη => ?_⟩
  -- insert `η`
  have inserted := congrArg (aeval η) reduced
  simp only [map_sub, map_pow, map_add, map_mul, aeval_X, map_one, hη,
    sub_self, zero_mul] at inserted
  simpa using sub_eq_zero.1 inserted

/-- `nt.computation.aks-exponents.proof`: the five parts. -/
theorem aks_exponents (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]
    (r : ℕ) (hr : 1 ≤ r) (f g : (ZMod p)[X]) :
    (∀ m m', Good K r m f → Good K r m' f → Good K r (m * m') f) ∧
    (∀ m, Good K r m f → Good K r m g → Good K r m (f * g)) ∧
    Good K r p f ∧
    (∀ m, Good K r (p * m) f → Good K r m f) ∧
    (∀ n, 2 ≤ n → p ∣ n → ∀ a : ℤ,
      ((X + C (a : ZMod n)) ^ n) %ₘ (X ^ r - 1 : (ZMod n)[X])
        = (X ^ n + C (a : ZMod n)) %ₘ (X ^ r - 1) →
      Good K r n (X + C (a : ZMod p))) :=
  ⟨fun _ _ => good_mul, fun _ => good_product, good_char f, fun _ => good_div,
    fun _ hn hpn a h => good_of_congruence hr hn hpn a h⟩

end Arche.Lessons.Computation.AksExponents
