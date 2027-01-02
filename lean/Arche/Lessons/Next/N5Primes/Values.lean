import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Primes that divide the values of a polynomial

Euclid's argument for the values of a polynomial: the constant term is taken out as a factor.
The polynomial `1 + X + ⋯ + X ^ (q - 1)` then gives infinitely many primes that are `1` modulo `q`.
-/

namespace Arche.Lessons.Next.N5Primes.Values
open Polynomial

/-- A polynomial that is not constant takes each value only finitely often. -/
lemma finite_value {f : ℤ[X]} (hf : 0 < f.natDegree) (a : ℤ) : {n : ℤ | f.eval n = a}.Finite := by
  have ne : f - C a ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, natDegree_C] at hf
    exact lt_irrefl _ hf
  refine (f - C a).roots.toFinset.finite_toSet.subset fun n hn => ?_
  have hn : f.eval n = a := hn
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots ne, IsRoot.def, eval_sub, eval_C, hn, sub_self]

/-- Step 1. If the constant term is `0`, every prime divides a value that is not `0`. -/
lemma every_prime {f : ℤ[X]} (hf : 0 < f.natDegree) (c : f.eval 0 = 0) {p : ℕ} (hp : p.Prime) :
    ∃ n : ℤ, f.eval n ≠ 0 ∧ (p : ℤ) ∣ f.eval n := by
  -- `n` divides `f n`.
  have div (n : ℤ) : n ∣ f.eval n := by simpa [c] using f.sub_dvd_eval_sub n 0
  -- One of the numbers `p ^ (k + 1)` is not a root.
  have inj : Function.Injective fun k : ℕ => (p : ℤ) ^ (k + 1) := by
    intro a b h
    have h : (p : ℤ) ^ (a + 1) = (p : ℤ) ^ (b + 1) := h
    have h : p ^ (a + 1) = p ^ (b + 1) := by exact_mod_cast h
    simpa using Nat.pow_right_injective hp.two_le h
  obtain ⟨n, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finite
    (finite_value hf 0)
  exact ⟨_, hk, (dvd_pow_self _ k.succ_ne_zero).trans (div _)⟩

/-- Step 2. With `c = f 0 ≠ 0` and `Q ≠ 0` one has `f (c Q t) = c (1 + Q h(t))` with
`h = ∑ aᵢ cⁱ⁻¹ Qⁱ⁻¹ tⁱ`, summed over `1 ≤ i ≤ d`, which is not constant. -/
lemma take_out {f : ℤ[X]} (hf : 0 < f.natDegree) (hc : f.eval 0 ≠ 0) {Q : ℤ} (hQ : Q ≠ 0) :
    ∃ h : ℤ[X], 0 < h.natDegree ∧
      ∀ t : ℤ, f.eval (f.eval 0 * Q * t) = f.eval 0 * (1 + Q * h.eval t) := by
  set c := f.eval 0 with hcdef
  set d := f.natDegree with hd
  let h : ℤ[X] := ∑ i ∈ Finset.range d, C (f.coeff (i + 1) * c ^ i * Q ^ i) * X ^ (i + 1)
  -- The coefficient of degree `d` is `a_d c ^ (d - 1) Q ^ (d - 1)`.
  have lead : h.coeff d ≠ 0 := by
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have : h.coeff d = f.coeff d * c ^ e * Q ^ e := by
      simp only [h, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single e (fun i _ hi => by rw [ite_eq_right (by omega), mul_zero])
        (fun hn => absurd (Finset.mem_range.mpr (by omega)) hn), ite_eq_left he, mul_one, he]
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hc)) (pow_ne_zero _ hQ)
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hf)
  refine ⟨h, hf.trans_le (le_natDegree_of_ne_zero lead), fun t => ?_⟩
  have zero : f.coeff 0 = c := coeff_zero_eq_eval_zero f
  rw [eval_eq_sum_range, Finset.sum_range_succ', zero]
  simp only [h, eval_finsetSum, eval_mul, eval_C, eval_X_pow, mul_add, Finset.mul_sum]
  rw [pow_zero, mul_one, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Step 3. If the constant term is not `0`, then outside each finite list of primes there is
a prime that divides a value different from `0`. -/
lemma new_prime {f : ℤ[X]} (hf : 0 < f.natDegree) (hc : f.eval 0 ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∃ p, p.Prime ∧ p ∉ s ∧ ∃ n : ℤ, f.eval n ≠ 0 ∧ (p : ℤ) ∣ f.eval n := by
  set Q := ∏ p ∈ s, p with hQdef
  have hQ : (Q : ℤ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun p hp => (hs p hp).pos).ne'
  obtain ⟨h, hh, ht⟩ := take_out hf hc hQ
  -- `w = 1 + Q h` is not constant, so some value is none of `0`, `1`, `-1`.
  let w : ℤ[X] := C 1 + C (Q : ℤ) * h
  have hw : 0 < w.natDegree := by
    rwa [natDegree_C_add, natDegree_C_mul hQ]
  have ev (t : ℤ) : w.eval t = 1 + Q * h.eval t := by simp [w]
  obtain ⟨t, -, hbad⟩ := (Set.infinite_univ (α := ℤ)).exists_notMem_finite
    (((finite_value hw 0).union (finite_value hw 1)).union (finite_value hw (-1)))
  have h0 : w.eval t ≠ 0 := fun e => hbad (.inl (.inl e))
  have h1 : w.eval t ≠ 1 := fun e => hbad (.inl (.inr e))
  have h2 : w.eval t ≠ -1 := fun e => hbad (.inr e)
  obtain ⟨p, hp, hd⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ w.eval t := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := (w.eval t).natAbs) (by omega)
    exact ⟨p, hp, Int.natCast_dvd.mpr hd⟩
  refine ⟨p, hp, fun mem => ?_, f.eval 0 * Q * t, ?_, ?_⟩
  · -- A prime in the list divides `Q`, and so it does not divide `w`.
    have dQ : (p : ℤ) ∣ Q * h.eval t :=
      (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ mem)).mul_right _
    rw [ev] at hd
    have : (p : ℤ) ∣ 1 := (dvd_add_left dQ).mp hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast this))
  · rw [ht, ← ev]; exact mul_ne_zero hc h0
  · rw [ht, ← ev]; exact hd.mul_left _

/-- Certifies `nt.spread.values.proof`. For a polynomial `f` with integer coefficients that is not
constant there are infinitely many primes that divide a value `f n ≠ 0` at an integer `n`. -/
theorem primes_of_values (f : ℤ[X]) (hf : ∀ a : ℤ, f ≠ C a) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, f.eval n ≠ 0 ∧ (p : ℤ) ∣ f.eval n}.Infinite := by
  have hf : 0 < f.natDegree := by
    by_contra h
    exact hf _ (eq_C_of_natDegree_eq_zero (by omega))
  by_cases c : f.eval 0 = 0
  · exact Nat.infinite_setOfPred_prime.mono fun p hp => ⟨hp, every_prime hf c hp⟩
  · intro fin
    obtain ⟨p, hp, new, hn⟩ := new_prime hf c fin.toFinset fun p hp => (fin.mem_toFinset.mp hp).1
    exact new (fin.mem_toFinset.mpr ⟨hp, hn⟩)

/-! ### A cycle of prime length -/

/-- Step 1. If `p` divides `s x = 1 + x + ⋯ + x ^ (q - 1)`, then `x ^ q = 1` modulo `p`. -/
lemma pow_eq_one {p q : ℕ} {x : ℤ} (h : (p : ℤ) ∣ ∑ i ∈ Finset.range q, x ^ i) :
    (x : ZMod p) ^ q = 1 := by
  have e : (x - 1) * ∑ i ∈ Finset.range q, x ^ i = x ^ q - 1 := mul_geom_sum x q
  have : (p : ℤ) ∣ x ^ q - 1 := e ▸ h.mul_left _
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr this
  push_cast at this
  exact sub_eq_zero.mp this

/-- Step 2, part (a). -/
lemma divisor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x : ℤ}
    (h : (p : ℤ) ∣ ∑ i ∈ Finset.range q, x ^ i) : p = q ∨ p ≡ 1 [MOD q] := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hd : q ∣ p - 1
  · exact .inr ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hd).symm
  left
  have xq := pow_eq_one h
  -- `p` does not divide `x`, so the class of `x` is a unit.
  have x0 : (x : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hq.ne_zero] at xq
    exact zero_ne_one xq
  have fermat : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one x0
  -- Integers with `q u + (p - 1) v = 1`.
  obtain ⟨u, v, uv⟩ : ∃ u v : ℤ, (q : ℤ) * u + ((p - 1 : ℕ) : ℤ) * v = 1 :=
    ⟨_, _, by rw [← Nat.gcd_eq_gcd_ab, (hq.coprime_iff_not_dvd.mpr hd).gcd_eq_one, Nat.cast_one]⟩
  have x1 : (x : ZMod p) = 1 := by
    calc (x : ZMod p) = (x : ZMod p) ^ ((q : ℤ) * u + ((p - 1 : ℕ) : ℤ) * v) := by
          rw [uv, zpow_one]
      _ = 1 := by
          rw [zpow_add₀ x0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, xq, fermat,
            one_zpow, one_zpow, one_mul]
  -- Then `s x = q` modulo `p`.
  have sq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at sq
  simp only [x1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at sq
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp sq)

/-- Certifies `nt.spread.prime-order.proof`. For a prime `q`: (a) a prime `p` that divides
`1 + x + ⋯ + x ^ (q - 1)` for an integer `x` is `q` or is `1` modulo `q`; (b) infinitely many primes
are `1` modulo `q`. The last part is the table for `q = 5` and `x = 2, 3, 4, 5, 6`, with
factorisations into primes. -/
theorem primes_one_mod_prime :
    (∀ q : ℕ, q.Prime →
      (∀ (x : ℤ) (p : ℕ), p.Prime → (p : ℤ) ∣ ∑ i ∈ Finset.range q, x ^ i →
        p = q ∨ p ≡ 1 [MOD q]) ∧
      {p : ℕ | p.Prime ∧ p ≡ 1 [MOD q]}.Infinite) ∧
    ((∑ i ∈ Finset.range 5, 2 ^ i = 31 ∧ ∑ i ∈ Finset.range 5, 3 ^ i = 11 ^ 2 ∧
      ∑ i ∈ Finset.range 5, 4 ^ i = 11 * 31 ∧ ∑ i ∈ Finset.range 5, 5 ^ i = 11 * 71 ∧
      ∑ i ∈ Finset.range 5, 6 ^ i = 5 * 311) ∧
      Nat.Prime 31 ∧ Nat.Prime 11 ∧ Nat.Prime 71 ∧ Nat.Prime 311 ∧
      ∀ p : ℕ, p.Prime → p ≠ 5 → ∀ x ∈ ({2, 3, 4, 5, 6} : Finset ℕ),
        p ∣ ∑ i ∈ Finset.range 5, x ^ i → p % 10 = 1) := by
  refine ⟨fun q hq => ⟨fun x p hp h => divisor hp hq h, ?_⟩, by decide, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  · -- Step 3. The polynomial `1 + X + ⋯ + X ^ (q - 1)` is not constant.
    let S : ℤ[X] := ∑ i ∈ Finset.range q, X ^ i
    have ev (n : ℤ) : S.eval n = ∑ i ∈ Finset.range q, n ^ i := by
      simp [S, eval_finsetSum]
    have hS (a : ℤ) : S ≠ C a := by
      intro e
      have c1 : S.coeff 1 = 1 := by
        simp [S, coeff_X_pow, hq.one_lt]
      rw [e, coeff_C_succ] at c1
      exact zero_ne_one c1
    refine ((primes_of_values S hS).sdiff (Set.finite_singleton q)).mono ?_
    rintro p ⟨⟨hp, n, -, hn⟩, ne⟩
    rw [ev] at hn
    exact ⟨hp, (divisor hp hq hn).resolve_left ne⟩
  · intro p hp h5 x hx hd
    have two (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (h : p ∣ a * b) : p = a ∨ p = b :=
      (hp.dvd_mul.mp h).imp (Nat.prime_dvd_prime_iff_eq hp ha).mp
        (Nat.prime_dvd_prime_iff_eq hp hb).mp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have := two 31 31 (by norm_num) (by norm_num) (hd.trans (by decide)); omega
    · have := two 11 11 (by norm_num) (by norm_num) (hd.trans (by decide)); omega
    · have := two 11 31 (by norm_num) (by norm_num) (hd.trans (by decide)); omega
    · have := two 11 71 (by norm_num) (by norm_num) (hd.trans (by decide)); omega
    · have := two 5 311 (by norm_num) (by norm_num) (hd.trans (by decide)); omega

end Arche.Lessons.Next.N5Primes.Values
