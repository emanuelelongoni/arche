import Arche.Lessons.ArithmeticFunctions.ChebyshevOrder
import Arche.Lessons.Reciprocity.Squares
import Arche.Lessons.SieveMethods.LargeArithmetic

namespace Arche.Lessons.SieveMethods.Squares
open Finset
open Arche.Lessons.SieveMethods.LargeArithmetic

/-- For an odd prime `(p-1)/2` classes consist of nonresidues. -/
lemma avoidsHalf {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (Z : Finset ℤ)
    (hZ : ∀ n ∈ Z, IsSquare (n : ZMod p)) : Avoids Z p ((p - 1) / 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two h2
  let U := (univ : Finset (ZMod p)).erase 0
  refine ⟨U.filter fun x => ¬ IsSquare x, ?_, fun n hn h => (mem_filter.mp h).2 (hZ n hn)⟩
  have hs : (U.filter IsSquare).card = (p - 1) / 2 := by
    rw [← (Reciprocity.Squares.half (p := p) ho).1]
    congr 1
  have hU : U.card = p - 1 := by simp [U, ZMod.card]
  have := card_filter_add_card_filter_not (s := U) IsSquare
  have := Nat.odd_iff.mp ho
  omega

/-- The large sieve for a set of integers that are squares modulo each prime of a set `E` of odd
primes up to `Q`: each of these primes contributes at least `1/2` to `L`. -/
theorem residues (Z : Finset ℤ) (M : ℤ) (N : ℕ) (hZ : Z ⊆ Ioc M (M + N)) {Q : ℝ} (hQ : 1 ≤ Q)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime ∧ p ≠ 2 ∧ (p:ℝ) ≤ Q)
    (hsq : ∀ p ∈ E, ∀ n ∈ Z, IsSquare (n : ZMod p)) :
    (Z.card : ℝ) * (1 + E.card / 2) ≤ Real.pi * N + Q ^ 2 := by
  classical
  let ν : ℕ → ℕ := fun p => if p ∈ E then (p - 1) / 2 else 0
  have hν : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ν p < p ∧ Avoids Z p (ν p) := by
    intro p hp _
    have := hp.two_le
    simp only [ν]
    split_ifs with h
    · exact ⟨by omega, avoidsHalf hp (hE p h).2.1 Z (hsq p h)⟩
    · exact ⟨by omega, ∅, rfl, fun _ _ => notMem_empty _⟩
  have hν1 := fun p h1 h2 => (hν p h1 h2).1
  have main := largeArithmetic Z M N hZ hQ ν hν
  change _ ≤ _ / L ν Q at main
  have hL0 := one_le_L hQ hν1
  rw [le_div_iff₀ (by linarith)] at main
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) main
  -- keep the terms for `q = 1` and for the primes of `E`
  have h1E : 1 ∉ E := fun h => Nat.not_prime_one (hE 1 h).1
  have hsub : insert 1 E ⊆ (Icc 1 ⌊Q⌋₊).filter Squarefree := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hQ)⟩, squarefree_one⟩
    · obtain ⟨a, _, c⟩ := hE q hq
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a.pos, Nat.le_floor c⟩, a.squarefree⟩
  have hterm : ∀ p ∈ E, 1/2 ≤ w ν p := by
    intro p hp
    obtain ⟨a, b, _⟩ := hE p hp
    obtain ⟨k, hk⟩ := a.odd_of_ne_two b
    have hk1 : 1 ≤ k := by have := a.two_le; omega
    have : ν p = k := by simp only [ν, ite_eq_left hp]; omega
    have hk1' : (1:ℝ) ≤ k := by exact_mod_cast hk1
    rw [w, a.primeFactors, prod_singleton, this, hk]
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  calc 1 + (E.card : ℝ) / 2 = w ν 1 + ∑ _p ∈ E, (1/2 : ℝ) := by simp [w]; ring
    _ ≤ w ν 1 + ∑ p ∈ E, w ν p := by gcongr with p hp; exact hterm p hp
    _ = ∑ q ∈ insert 1 E, w ν q := (sum_insert h1E).symm
    _ ≤ L ν Q := sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => w_nonneg hν1
        ((Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hq).1).2)

/-- x.nt.sieves.squares.solution, step 1. -/
theorem bound {N : ℕ} (hN : 4 ≤ N) (Z : Finset ℤ) (M : ℤ) (hZ : Z ⊆ Ioc M (M + N))
    (hsq : ∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℝ) ≤ √N → ∀ n ∈ Z, IsSquare (n : ZMod p)) :
    (Z.card : ℝ) ≤ 6 * (Real.pi + 1) * (√N * Real.log N) := by
  have hN4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) ≤ N := by linarith
  have hQ : 2 ≤ √(N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hfl : 2 ≤ ⌊√(N:ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  let E := (Nat.primesLE ⌊√(N:ℝ)⌋₊).erase 2
  have hE : ∀ p ∈ E, p.Prime ∧ p ≠ 2 ∧ (p:ℝ) ≤ √N := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_erase.mp hp
    obtain ⟨h3, h4⟩ := Nat.mem_primesLE.mp h2
    exact ⟨h4, h1, (Nat.le_floor_iff (by linarith)).mp h3⟩
  have key := residues Z M N hZ (by linarith : 1 ≤ √(N:ℝ)) E hE fun p hp n hn =>
    hsq p (hE p hp).1 (hE p hp).2.1 (hE p hp).2.2 n hn
  have hcard : (E.card : ℝ) + 1 = Nat.primeCounting ⌊√(N:ℝ)⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast card_erase_add_one (Nat.mem_primesLE.mpr ⟨hfl, Nat.prime_two⟩)
  have cheb := (ArithmeticFunctions.ChebyshevOrder.chebyshevOrder _ hQ).1
  rw [Real.log_sqrt hN0, ← hcard] at cheb
  rw [Real.sq_sqrt hN0] at key
  have hs0 : 0 < √(N:ℝ) := by linarith
  -- `L ≥ π(Q) / 2 ≥ √N / (6 ln N)`
  have hL : √(N:ℝ) / (6 * Real.log N) ≤ 1 + E.card / 2 := by
    have : 1/6 * (√(N:ℝ) / (Real.log N / 2)) = 2 * (√N / (6 * Real.log N)) := by field_simp
    rw [this] at cheb; linarith
  have h2 := (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg Z.card)).trans key
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h2
  have h3 : (Real.pi * N + N) * (6 * Real.log N) =
      6 * (Real.pi + 1) * (√N * Real.log N) * √N := by
    linear_combination (-6 * (Real.pi + 1) * Real.log N) * Real.mul_self_sqrt hN0
  rw [h3] at h2
  exact le_of_mul_le_mul_right h2 hs0

/-- x.nt.sieves.squares.solution, step 2: the squares up to `N`. -/
theorem squaresExample {N : ℕ} (hN : 1 ≤ N) : ∃ Z : Finset ℤ, Z ⊆ Ioc 0 (0 + (N:ℤ)) ∧
    (∀ p : ℕ, ∀ n ∈ Z, IsSquare (n : ZMod p)) ∧ Z.card = ⌊√(N:ℝ)⌋₊ ∧ 1/2 * √N ≤ (Z.card : ℝ) := by
  have hcard : ((Icc 1 N.sqrt).image fun k : ℕ => (k:ℤ)^2).card = N.sqrt := by
    rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro a _ b _ h
    have : a ^ 2 = b ^ 2 := by simp only at h; exact_mod_cast h
    exact Nat.pow_left_injective two_ne_zero this
  refine ⟨(Icc 1 N.sqrt).image fun k : ℕ => (k:ℤ)^2, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    have h3 : k ^ 2 ≤ N := Nat.le_sqrt'.mp h2
    have h4 : 0 < k ^ 2 := by positivity
    rw [mem_Ioc, zero_add]
    exact ⟨by exact_mod_cast h4, by exact_mod_cast h3⟩
  · intro p n hn
    obtain ⟨k, _, rfl⟩ := mem_image.mp hn
    exact ⟨(k : ZMod p), by push_cast; ring⟩
  · rw [hcard, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  · rw [hcard]
    have h1 : 1 ≤ N.sqrt := Nat.le_sqrt'.mpr (by simpa using hN)
    have h1' : (1:ℝ) ≤ N.sqrt := by exact_mod_cast h1
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
    linarith

/-- x.nt.sieves.squares.solution. The bound with `C = 6 (π + 1)`, and every bound `f N` for all
such sets is at least `√N / 2`. -/
theorem solution :
    (∃ C : ℝ, ∀ N : ℕ, 4 ≤ N → ∀ (Z : Finset ℤ) (M : ℤ), Z ⊆ Ioc M (M + N) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℝ) ≤ √N → ∀ n ∈ Z, IsSquare (n : ZMod p)) →
      (Z.card : ℝ) ≤ C * (√N * Real.log N)) ∧
    ∀ (N : ℕ) (f : ℝ), 4 ≤ N → (∀ (Z : Finset ℤ) (M : ℤ), Z ⊆ Ioc M (M + N) →
      (∀ p : ℕ, p.Prime → p ≠ 2 → (p:ℝ) ≤ √N → ∀ n ∈ Z, IsSquare (n : ZMod p)) →
      (Z.card : ℝ) ≤ f) → 1/2 * √N ≤ f := by
  refine ⟨⟨_, fun N hN Z M hZ h => bound hN Z M hZ h⟩, fun N f hN h => ?_⟩
  obtain ⟨Z, h1, h2, -, h4⟩ := squaresExample (by omega : 1 ≤ N)
  exact h4.trans (h Z 0 h1 fun p _ _ _ => h2 p)

end Arche.Lessons.SieveMethods.Squares
