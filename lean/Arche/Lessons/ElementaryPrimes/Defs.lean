import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-! Shared notation and finite rearrangements for the elementary theory of primes.

The functions `ψ` and `ϑ` are Mathlib's `Chebyshev.psi` and `Chebyshev.theta`, that is, sums over
`Finset.Ioc 0 ⌊x⌋₊`; `Λ` and `μ` are `ArithmeticFunction.vonMangoldt` and `moebius`. -/

namespace Arche.Lessons.ElementaryPrimes.Defs
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Chebyshev

/-- The sum of the Möbius function over the positive integers up to `x`. -/
noncomputable def M (x : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ)

lemma mem_upTo {x : ℝ} {n : ℕ} (hn : n ∈ Ioc 0 ⌊x⌋₊) : 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x := by
  obtain ⟨h, k⟩ := mem_Ioc.mp hn
  refine ⟨by exact_mod_cast h, ?_⟩
  exact (Nat.le_floor_iff' h.ne').mp k

lemma one_le_div {x : ℝ} {n : ℕ} (hn : n ∈ Ioc 0 ⌊x⌋₊) : 1 ≤ x / n := by
  obtain ⟨h, k⟩ := mem_upTo hn
  rwa [_root_.one_le_div (by linarith)]

/-- Collect the pairs `(d, k)` with `d * k ≤ N` by their product. -/
lemma pairsNat {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → ℕ → A) :
    ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, f d (m / d) =
      ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N / d), f d k := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2, p.1 / p.2⟩) (fun p _ => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hm, mN⟩, dm, -⟩ := h
    have hd := Nat.pos_of_dvd_of_pos dm hm
    exact ⟨⟨hd, (Nat.le_of_dvd hm dm).trans mN⟩, Nat.div_pos (Nat.le_of_dvd hm dm) hd,
      Nat.div_le_div_right mN⟩
  · rintro ⟨d, k⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hd, -⟩, hk, kN⟩ := h
    have := (Nat.le_div_iff_mul_le hd).mp kN
    exact ⟨⟨Nat.mul_pos hd hk, by rwa [mul_comm]⟩, dvd_mul_right _ _, (Nat.mul_pos hd hk).ne'⟩
  · rintro ⟨m, d⟩ h
    simp only [mem_sigma, mem_Ioc, Nat.mem_divisors] at h
    simp [Nat.mul_div_cancel' h.2.1]
  · rintro ⟨d, k⟩ h
    simp only [mem_sigma, mem_Ioc] at h
    simp [Nat.mul_div_cancel_left k h.1.1]
  · intro p _; rfl

/-- The same rearrangement with a real bound. -/
lemma pairs {A : Type*} [AddCommMonoid A] (x : ℝ) (f : ℕ → ℕ → A) :
    ∑ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ m.divisors, f d (m / d) =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, ∑ k ∈ Ioc 0 ⌊x / d⌋₊, f d k := by
  simp_rw [Nat.floor_div_natCast]
  exact pairsNat _ f

/-- Exchange the order in a sum over the pairs with product at most `x`. -/
lemma swapPairs {A : Type*} [AddCommMonoid A] (x : ℝ) (f : ℕ → ℕ → A) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, ∑ k ∈ Ioc 0 ⌊x / d⌋₊, f d k =
      ∑ k ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ Ioc 0 ⌊x / k⌋₊, f d k := by
  rw [← pairs x f, ← pairs x (fun k d => f d k)]
  refine sum_congr rfl fun m hm => ?_
  rw [← Nat.sum_div_divisors m (fun d => f d (m / d))]
  refine sum_congr rfl fun d hd => ?_
  have := Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (mem_Ioc.mp hm).1.ne'
  rw [this]

/-- Step 2, first part: `log = Λ * 1` summed up to `x`. -/
lemma sum_psi_div (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, ψ (x / n) = ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n := by
  simp_rw [← ArithmeticFunction.vonMangoldt_sum, Chebyshev.psi]
  rw [← swapPairs x (fun d _ => Λ d), ← pairs x (fun d _ => Λ d)]

/-- The integer `d` has `⌊x / d⌋₊` multiples up to `x`. -/
lemma sum_log_eq_floor (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  simp_rw [← ArithmeticFunction.vonMangoldt_sum]
  rw [pairs x (fun d _ => Λ d)]
  simp [mul_comm]

end Arche.Lessons.ElementaryPrimes.Defs
