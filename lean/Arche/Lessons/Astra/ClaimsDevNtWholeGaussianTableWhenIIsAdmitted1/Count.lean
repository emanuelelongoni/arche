import Arche.Lessons.Next.N5SquareSums.GaussianFactors
import Arche.Lessons.Astra.ClaimsDevNtWholeGaussianTableWhenIIsAdmitted1.Orbits

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtWholeGaussianTableWhenIIsAdmitted1.Count

open Finset Arche.Lessons.Next.N5SquareSums.GaussianFactors
open Arche.Lessons.Next.N5SquareSums.SharedA

theorem count (s : Finset ℕ) (hs : s.Nonempty)
    (hp : ∀ p ∈ s, Nat.Prime p) (hm : ∀ p ∈ s, p % 4 = 1) :
    let n := ∏ p ∈ s, p
    Nat.card {v : ℤ × ℤ // v.1^2 + v.2^2 = (n:ℤ)} = 4 * 2 ^ s.card ∧
    ∀ x y : ℤ, x ^ 2 + y ^ 2 = (n:ℤ) → x ≠ 0 ∧ y ≠ 0 ∧ |x| ≠ |y| := by
  intro n
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  have fac (p : ℕ) (h : p ∈ s) : n.factorization p = 1 := by
    simpa [n] using exponents hp (fun _ => 1) h
  constructor
  · have eq := signs n hn
    rw [show n.primeFactors = s from Nat.primeFactors_prod hp,
      ite_eq_left (by intro q h e; have := hm q h; omega),
      show one s = s from filter_true_of_mem hm] at eq
    have pr : (∏ p ∈ s, (n.factorization p + 1)) = 2 ^ s.card := by
      rw [prod_congr rfl (g := fun _ => 2) (fun p h => by rw [fac p h]), prod_const]
    rw [pr] at eq
    unfold D χ at eq
    rw [sum_signs fun d a b => by omega] at eq
    have c := (two_squares n (by omega)).2
    rw [eq] at c
    exact_mod_cast c
  · obtain ⟨p, h⟩ := hs
    have odd : ¬ 2 ∣ n := by
      intro hd
      have hh := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
      rw [show n.primeFactors = s from Nat.primeFactors_prod hp] at hh
      have := hm 2 hh
      omega
    have ns (z : ℤ) (e : z^2 = (n:ℤ)) : False := by
      have he := congrArg Int.natAbs e
      simp only [Int.natAbs_pow, Int.natAbs_natCast] at he
      have f := fac p h
      rw [← he, Nat.factorization_pow, smul_apply, smul_eq_mul] at f
      omega
    intro x y he
    refine ⟨fun hx => ns y (by simpa [hx] using he), fun hy => ns x (by simpa [hy] using he), ?_⟩
    intro ha
    have eq : x ^ 2 = y ^ 2 := by rw [← sq_abs x, ha, sq_abs]
    have hn' : (2 : ℤ) ∣ (n : ℤ) := ⟨y^2, by linarith⟩
    exact odd (by exact_mod_cast hn')

theorem certificate (s : Finset ℕ) (hs : s.Nonempty)
    (hp : ∀ p ∈ s, Nat.Prime p) (hm : ∀ p ∈ s, p % 4 = 1) :
    let n := ∏ p ∈ s, p
    Nat.card {v : ℤ × ℤ // v.1 ≥ v.2 ∧ v.2 ≥ 0 ∧ v.1^2 + v.2^2 = (n:ℤ)} =
      2 ^ (s.card - 1) := by
  intro n
  obtain ⟨c, h⟩ := count s hs hp hm
  rw [Orbits.eight n h] at c
  have pos := Finset.card_pos.mpr hs
  have e : 2 ^ s.card = 2 ^ (s.card - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel pos]
  rw [e] at c
  omega

end Arche.Lessons.Astra.ClaimsDevNtWholeGaussianTableWhenIIsAdmitted1.Count
