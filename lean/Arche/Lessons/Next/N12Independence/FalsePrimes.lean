import Arche.Lessons.Next.N12Independence.Subgroups

/-! Divisibility by two different prime numbers, for a uniform number among `1, ..., N`. -/

noncomputable section
namespace Arche.Lessons.Next.N12Independence.FalsePrimes
open Finset Arche.Lessons.FiniteChance.Space Arche.Lessons.Next.N12Independence.FiniteShared
open scoped Classical

variable {N : ℕ}

/-- `d` divides the chosen number. The outcome `i = 0, ..., N - 1` stands for the number `i + 1`. -/
def Div (d : ℕ) (i : Fin N) : Prop := d ∣ i.val + 1

/-- The refuted claim. -/
def Claim : Prop := ∀ (N : ℕ) [NeZero N] (p q : ℕ), p.Prime → q.Prime → p ≠ q →
  IndepEvents (uniform (Fin N)) (Div p) (Div q)

/-- Among `1, ..., N` there are `N / d` multiples of `d`, rounded down. -/
lemma multiples (N d : ℕ) : #{i : Fin N | Div d i} = N / d := by
  rw [← Nat.card_multiples N d, card_filter, card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if d ∣ i + 1 then 1 else 0) N]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : d ∣ i.val + 1 <;> simp [Div, h]

/-- The multiples of both prime numbers are the multiples of the product. -/
lemma both {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) (N : ℕ) :
    #{i : Fin N | Div p i ∧ Div q i} = N / (p * q) := by
  rw [← multiples]
  congr 1
  ext i
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, Div]
  exact ⟨fun d => ((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd d.1 d.2,
    fun d => ⟨dvd_of_mul_right_dvd d, dvd_of_mul_left_dvd d⟩⟩

lemma chance (N d : ℕ) [NeZero N] : P (uniform (Fin N)) (Div d) = ((N / d : ℕ) : ℝ) / N := by
  rw [P_uniform, multiples, Fintype.card_fin]

lemma chance_both {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) (N : ℕ) [NeZero N] :
    P (uniform (Fin N)) (fun i => Div p i ∧ Div q i) = ((N / (p * q) : ℕ) : ℝ) / N := by
  rw [P_uniform, both hp hq h, Fintype.card_fin]

/-- `N = 4`, `p = 2`, `q = 3`: the chances are `1/2`, `1/4` and `0`, and not `1/8`. -/
theorem one_to_four :
    P (uniform (Fin 4)) (Div 2) = 1 / 2 ∧ P (uniform (Fin 4)) (Div 3) = 1 / 4 ∧
    P (uniform (Fin 4)) (fun i => Div 2 i ∧ Div 3 i) = 0 ∧
    ¬ IndepEvents (uniform (Fin 4)) (Div 2) (Div 3) := by
  have a : P (uniform (Fin 4)) (Div 2) = 1 / 2 := by rw [chance]; norm_num
  have b : P (uniform (Fin 4)) (Div 3) = 1 / 4 := by rw [chance]; norm_num
  have c : P (uniform (Fin 4)) (fun i => Div 2 i ∧ Div 3 i) = 0 := by
    rw [chance_both Nat.prime_two Nat.prime_three (by norm_num)]; norm_num
  refine ⟨a, b, c, ?_⟩
  rw [indepEvents_iff, a, b, c]
  norm_num

/-- What is true: if `N` is a multiple of `pq`, exactly `N / (pq)` of the numbers are multiples of
both, and the events are independent. -/
theorem fits {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) [NeZero N] (d : p * q ∣ N) :
    p * q * #{i : Fin N | Div p i ∧ Div q i} = N ∧
      IndepEvents (uniform (Fin N)) (Div p) (Div q) := by
  obtain ⟨m, rfl⟩ := d
  have hb : p * q * m / (p * q) = m := Nat.mul_div_cancel_left m (Nat.mul_pos hp.pos hq.pos)
  refine ⟨by rw [both hp hq h, hb], ?_⟩
  rw [indep_uniform, both hp hq h, multiples, multiples, hb, Fintype.card_fin,
    show p * q * m = p * (q * m) by ring, Nat.mul_div_cancel_left _ hp.pos,
    show p * (q * m) = q * (p * m) by ring, Nat.mul_div_cancel_left _ hq.pos]
  ring

/-- The multiples of `d` among the remainders modulo `N`, as a subgroup. -/
def Multiples (N d : ℕ) : Subgroup (Multiplicative (ZMod N)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (d : ZMod N))

/-- For a divisor `d` of `N` these are the remainders which `d` divides, and the index is `d`. -/
lemma multiples_subgroup [NeZero N] {d : ℕ} (h : d ∣ N) :
    (∀ x : ZMod N, Multiplicative.ofAdd x ∈ Multiples N d ↔ d ∣ x.val) ∧
      (Multiples N d).index = d := by
  have N0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  constructor
  · intro x
    have mem : Multiplicative.ofAdd x ∈ Multiples N d ↔ ∃ k : ℤ, k • (d : ZMod N) = x :=
      Subgroup.mem_zpowers_iff
    rw [mem]
    constructor
    · rintro ⟨k, hk⟩
      have zero : ZMod.castHom h (ZMod d) x = 0 := by
        rw [← hk, map_zsmul, map_natCast, ZMod.natCast_self, smul_zero]
      rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_val]
      exact zero
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← ZMod.natCast_zmod_val x, hc]
      push_cast
      rw [zsmul_eq_mul, mul_comm]
      simp
  · have size : Nat.card (Multiples N d) = N / d := by
      rw [Multiples, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe d N0.ne',
        Nat.gcd_eq_right h]
    have all := (Multiples N d).card_mul_index
    rw [size, show Nat.card (Multiplicative (ZMod N)) = N from Nat.card_zmod N] at all
    have pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd N0 h) (Nat.pos_of_dvd_of_pos h N0)
    exact Nat.eq_of_mul_eq_mul_left pos (all.trans (Nat.div_mul_cancel h).symm)

/-- The other way to see it: the multiples of `p` and of `q` among the remainders modulo `N` are
subgroups whose indices `p` and `q` have no common divisor. -/
theorem by_subgroups {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) [NeZero N]
    (d : p * q ∣ N) : IndepEvents (uniform (Multiplicative (ZMod N)))
      (· ∈ Multiples N p) (· ∈ Multiples N q) := by
  apply Subgroups.coprime_indices
  rw [(multiples_subgroup (dvd_of_mul_right_dvd d)).2,
    (multiples_subgroup (dvd_of_mul_left_dvd d)).2]
  exact (Nat.coprime_primes hp hq).mpr h

/-- A prime number `q > 2` in the upper half of the list. Bertrand's postulate gives it for `N ≥ 4`;
for `N = 3` it is `3`. -/
lemma upper_half (hN : 3 ≤ N) : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ N < 2 * q ∧ q ≤ N := by
  by_cases three : N = 3
  · exact ⟨3, Nat.prime_three, by omega, by omega, by omega⟩
  obtain ⟨q, hq, low, high⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) (by omega)
  exact ⟨q, hq, by omega, by omega, by omega⟩

/-- For no `N ≥ 3` are the events independent for all pairs of prime numbers up to `N`: those for `2`
and a prime number `q` in the upper half have positive chances and exclude each other. -/
theorem never_all [NeZero N] (hN : 3 ≤ N) : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ (N : ℝ) / 2 < q ∧ q ≤ N ∧
    (∀ i : Fin N, Div q i → i.val + 1 = q) ∧
    0 < P (uniform (Fin N)) (Div 2) ∧ 0 < P (uniform (Fin N)) (Div q) ∧
    (∀ i : Fin N, ¬ (Div 2 i ∧ Div q i)) ∧
    ¬ IndepEvents (uniform (Fin N)) (Div 2) (Div q) := by
  obtain ⟨q, hq, two, half, le⟩ := upper_half hN
  -- the only multiple of `q` in the list is `q`
  have only (i : Fin N) (d : Div q i) : i.val + 1 = q := by
    obtain ⟨c, hc⟩ := d
    have := i.isLt
    have c1 : c < 2 := by
      by_contra h
      have := Nat.mul_le_mul_left q (not_lt.mp h)
      omega
    interval_cases c <;> omega
  -- which is odd
  have apart (i : Fin N) : ¬ (Div 2 i ∧ Div q i) := by
    rintro ⟨e, d⟩
    rw [Div, only i d] at e
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp e) (by omega)
  have positive (d : ℕ) (d0 : 0 < d) (dN : d ≤ N) : 0 < P (uniform (Fin N)) (Div d) := by
    rw [chance]
    have : 0 < N / d := Nat.div_pos dN d0
    have : 0 < N := by omega
    positivity
  have p2 := positive 2 (by omega) (by omega)
  have pq := positive q hq.pos le
  refine ⟨q, hq, two, ?_, le, only, p2, pq, apart, ?_⟩
  · have : (N : ℝ) < 2 * q := by exact_mod_cast half
    linarith
  · rw [indepEvents_iff]
    simp only [apart, P_none]
    exact (mul_pos p2 pq).ne

/-- prob.independence.false-primes.witness. The claim fails for `N = 4`; it holds if `pq` divides `N`;
for no `N ≥ 3` does it hold for all prime numbers up to `N`. -/
theorem falsePrimes :
    ¬ Claim ∧
    (P (uniform (Fin 4)) (Div 2) = 1 / 2 ∧ P (uniform (Fin 4)) (Div 3) = 1 / 4 ∧
      P (uniform (Fin 4)) (fun i => Div 2 i ∧ Div 3 i) = 0 ∧
      ¬ IndepEvents (uniform (Fin 4)) (Div 2) (Div 3)) ∧
    (∀ (N : ℕ) [NeZero N] (p q : ℕ), p.Prime → q.Prime → p ≠ q → p * q ∣ N →
      p * q * #{i : Fin N | Div p i ∧ Div q i} = N ∧
        IndepEvents (uniform (Fin N)) (Div p) (Div q) ∧
        IndepEvents (uniform (Multiplicative (ZMod N)))
          (· ∈ Multiples N p) (· ∈ Multiples N q)) ∧
    ∀ (N : ℕ) [NeZero N], 3 ≤ N → ¬ ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ≤ N → q ≤ N →
      IndepEvents (uniform (Fin N)) (Div p) (Div q) := by
  refine ⟨fun h => one_to_four.2.2.2 (h 4 2 3 Nat.prime_two Nat.prime_three (by norm_num)),
    one_to_four, fun N _ p q hp hq h d =>
      ⟨(fits hp hq h d).1, (fits hp hq h d).2, by_subgroups hp hq h d⟩, fun N _ hN all => ?_⟩
  obtain ⟨q, hq, two, _, le, _, _, _, _, no⟩ := never_all hN
  exact no (all 2 q Nat.prime_two hq (by omega) (by omega) le)

end Arche.Lessons.Next.N12Independence.FalsePrimes
