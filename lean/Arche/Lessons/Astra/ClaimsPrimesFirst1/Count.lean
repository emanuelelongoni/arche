import Arche.Lessons.Astra.ClaimsPrimesFirst1.Binary
import Arche.Lessons.ArithmeticFunctions.IrreducibleCount

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Count

open Arche.Lessons.Astra.ClaimsPrimesFirst1.Binary
open Arche.Lessons.ArithmeticFunctions.IrreducibleCount
open Finset

def words (d : ℕ) := {p : Word | IsWordPrime p ∧ p.natDegree = d}

noncomputable def number (d : ℕ) := (words d).ncard

lemma howMany (d : ℕ) : (words d).Finite ∧ number d = N (ZMod 2) d := by
  have e : words d =
      {p : Word | (p.Monic ∧ p.natDegree = d) ∧ Irreducible p} := by
    ext p
    simp only [words, Set.mem_ofPred_eq, prime_iff]
    exact ⟨fun h => ⟨⟨monic h.1.ne_zero,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  unfold number
  rw [e]
  exact ⟨(finiteI (ZMod 2) d).1, (finiteI (ZMod 2) d).2.symm⟩

lemma exactBill (n : ℕ) :
    (n:ℚ) = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, (d:ℚ) * number d / 2^m := by
  have h := total (ZMod 2) n
  simp only [ZMod.card, s, ← (howMany _).2] at h
  have hq : (n:ℚ)*2^n =
      ∑ m ∈ Icc 1 n, (∑ d ∈ m.divisors, (d:ℚ)*number d) * 2^(n-m) := by
    exact_mod_cast h
  apply mul_right_cancel₀ (show (2:ℚ)^n ≠ 0 by positivity)
  rw [hq, sum_mul]
  apply sum_congr rfl
  intro m hm
  rw [← sum_div, pow_sub₀ _ (by norm_num : (2:ℚ) ≠ 0) (mem_Icc.mp hm).2]
  ring

theorem certificate :
    (∀ d, (words d).Finite) ∧
    (∀ n : ℕ, (n:ℚ) = ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, (d:ℚ) * number d / 2^m) ∧
    ∀ n : ℕ, 1 ≤ n → (∑ d ∈ n.divisors, d * number d) = 2^n := by
  refine ⟨fun d => (howMany d).1, exactBill, ?_⟩
  intro n hn
  simpa only [ZMod.card, ← (howMany _).2] using divisorCount (ZMod 2) n hn

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Count
