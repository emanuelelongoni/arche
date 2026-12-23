import Arche.Lessons.PadicAnalysis.LogarithmTerms
import Mathlib.NumberTheory.Bernoulli

/-! Parts (a) and (b) of nt.padic-analysis.von-staudt: sums of powers over all remainders modulo a
power of `p` give the Bernoulli numbers and their denominators. -/

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.BernoulliSums
open Shared

/-- `S_n(m) = ∑_{0 ≤ j < m} j^n`. -/
def S (n m : ℕ) : ℤ := ∑ j ∈ range m, (j:ℤ)^n

/-- `S_n(m) = ∑_i (n choose i) B_{n-i} m^(i+1) / (i+1)`, the known formula in the order of the
text. -/
lemma formula (n m : ℕ) : (S n m : ℚ) =
    ∑ i ∈ range (n+1), n.choose i * bernoulli (n-i) / (i+1) * (m:ℚ)^(i+1) := by
  have := sum_range_pow m n
  rw [S, Int.cast_sum]
  push_cast
  rw [this, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n+1-1-i = n-i by omega, show n+1-(n-i) = i+1 by omega]
  have c : ((n+1).choose (n-i) : ℚ) * (i+1) = (n+1) * n.choose i := by
    have := Nat.add_one_mul_choose_eq n i
    rw [← Nat.choose_symm (show i+1 ≤ n+1 by omega), show n+1-(i+1) = n-i by omega] at this
    exact_mod_cast this.symm
  have a : (n:ℚ)+1 ≠ 0 := by positivity
  have b : (i:ℚ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination (bernoulli (n-i) * (m:ℚ)^(i+1)) * c

section prime
variable {p : ℕ} [hp : Fact p.Prime]

lemma p_ne : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero

lemma pow_tendsto : Tendsto (fun k : ℕ => (p:ℚ_[p])^k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one

/-- Step 1, part (a). In the formula for `S_n(p^k) / p^k` only the member with `i = 0` does not tend
to zero. -/
theorem limit (n : ℕ) :
    Tendsto (fun k => (S n (p^k) : ℚ_[p]) / p^k) atTop (𝓝 (bernoulli n : ℚ)) := by
  have e (k : ℕ) : (S n (p^k) : ℚ_[p]) / p^k = ∑ i ∈ range (n+1),
      ((n.choose i * bernoulli (n-i) / (i+1) : ℚ) : ℚ_[p]) * ((p:ℚ_[p])^k)^i := by
    have := congrArg (Rat.cast (K := ℚ_[p])) (formula n (p^k))
    rw [Rat.cast_intCast, Rat.cast_sum] at this
    rw [this, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Rat.cast_mul, mul_div_assoc]
    congr 1
    push_cast
    rw [pow_succ, mul_div_cancel_right₀ _ (pow_ne_zero _ p_ne)]
  simp only [e]
  have : ((bernoulli n : ℚ) : ℚ_[p]) = ∑ i ∈ range (n+1),
      ((n.choose i * bernoulli (n-i) / (i+1) : ℚ) : ℚ_[p]) * 0^i := by
    rw [sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero]) (by simp)]
    simp
  rw [this]
  exact tendsto_finsetSum _ fun i _ => (pow_tendsto.pow i).const_mul _

omit hp in
/-- Write `j = i + m l` with `0 ≤ i < m` and `0 ≤ l < q`. -/
lemma split (f : ℕ → ℤ) (m q : ℕ) :
    ∑ j ∈ range (m*q), f j = ∑ l ∈ range q, ∑ i ∈ range m, f (i + m*l) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add_one, sum_range_add, ih, sum_range_succ]
    simp only [add_comm]

omit hp in
/-- Step 2. The expansion of `S_n(p^(k+1))` modulo `p^(2k)`. -/
lemma expansion (n k : ℕ) : ∃ t : ℤ, S n (p^(k+1)) =
    p * S n (p^k) + n * p^k * S (n-1) (p^k) * (∑ l ∈ range p, l : ℕ) + p^(2*k) * t := by
  have term (i l : ℕ) : ∃ t : ℤ,
      ((i + p^k*l : ℕ) : ℤ)^n = i^n + n * i^(n-1) * (p^k*l) + p^(2*k) * t := by
    obtain ⟨t, ht⟩ := add_pow_expansion (i:ℤ) (p^k*l) n
    refine ⟨t * l^2, ?_⟩
    push_cast
    rw [ht]
    ring
  choose t ht using term
  refine ⟨∑ l ∈ range p, ∑ i ∈ range (p^k), t i l, ?_⟩
  rw [S, pow_succ, split]
  simp only [ht, sum_add_distrib, ← mul_sum]
  rw [sum_const, card_range, nsmul_eq_mul, S, S]
  push_cast
  congr 2
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

/-- Step 2. `p` divides `n p (p-1)/2`: for odd `p` this holds for every `n`, and for `p = 2` since
`n` is even. -/
lemma dvd_middle {n : ℕ} (even : Even n) : (p:ℤ) ∣ n * (∑ l ∈ range p, l : ℕ) := by
  have two := sum_range_id_mul_two p
  rcases hp.out.eq_two_or_odd' with rfl | odd
  · obtain ⟨m, rfl⟩ := even
    exact Dvd.dvd.mul_right (by push_cast; exact ⟨m, by ring⟩) _
  · refine Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr ?_) _
    have : p ∣ (∑ l ∈ range p, l) * 2 := ⟨p-1, two⟩
    refine (Nat.Coprime.dvd_mul_right ?_).mp this
    exact (Nat.coprime_primes hp.out Nat.prime_two).mpr fun e => by subst e; revert odd; decide

/-- Step 2. `S_n(p^(k+1)) / p^(k+1) - S_n(p^k) / p^k` is a `p`-adic integer for `k ≥ 1`. -/
lemma difference {n : ℕ} (even : Even n) {k : ℕ} (hk : 1 ≤ k) :
    ‖(S n (p^(k+1)) : ℚ_[p]) / p^(k+1) - (S n (p^k) : ℚ_[p]) / p^k‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := expansion (p := p) n k
  obtain ⟨s, hs⟩ := dvd_middle (p := p) even
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have : (S n (p^(j+1+1)) : ℚ_[p]) / p^(j+1+1) - (S n (p^(j+1)) : ℚ_[p]) / p^(j+1) =
      ((S (n-1) (p^(j+1)) * s + p^j * t : ℤ) : ℚ_[p]) := by
    have p0 := p_ne (p := p)
    have hs := congrArg (Int.cast (R := ℚ_[p])) hs
    rw [ht]
    push_cast at hs ⊢
    field_simp
    linear_combination (p:ℚ_[p])^2 * (p^j)^2 * S (n-1) (p^(j+1)) * hs
  rw [this]
  exact Padic.norm_int_le_one _

/-- Step 2. In the limit `B_n - S_n(p)/p` is a `p`-adic integer. -/
lemma limit_close {n : ℕ} (even : Even n) :
    ‖((bernoulli n : ℚ) : ℚ_[p]) - (S n p : ℚ_[p]) / p‖ ≤ 1 := by
  have close (k : ℕ) : ‖(S n (p^(k+1)) : ℚ_[p]) / p^(k+1) - (S n p : ℚ_[p]) / p‖ ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := Shared.norm_add_le (difference (p := p) even (show 1 ≤ k+1 by omega)) ih
      rwa [sub_add_sub_cancel] at this
  exact le_of_tendsto (((tendsto_add_atTop_iff_nat 1).mpr (limit n)).sub_const _).norm
    (.of_forall close)

/-- Step 2. `S_n(p)` is `-1` modulo `p` if `p-1` divides `n`, and `0` otherwise, since the nonzero
remainders form a cyclic group. -/
lemma residue {n : ℕ} (hn : n ≠ 0) :
    ((S n p : ℤ) : ZMod p) = if p-1 ∣ n then -1 else 0 := by
  have all : ((S n p : ℤ) : ZMod p) = ∑ x : ZMod p, x^n := by
    rw [S, Int.cast_sum]
    refine sum_bij' (fun j _ => (j : ZMod p)) (fun x _ => x.val) (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun j hj => ?_) (fun x _ => by simp)
      (fun j _ => by push_cast; rfl)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)]
  have units := FiniteField.sum_pow_units (ZMod p) n
  rw [ZMod.card] at units
  rw [all, ← units]
  refine (sum_erase univ (a := 0) (f := fun x : ZMod p => x^n) (zero_pow hn)).symm.trans ?_
  symm
  refine sum_bij (fun u _ => (u : ZMod p)) (fun u _ => mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩)
    (fun u _ v _ e => Units.ext e) (fun x hx => ?_) (fun u _ => rfl)
  exact ⟨Units.mk0 x (ne_of_mem_erase hx), mem_univ _, rfl⟩

/-- Step 2. `B_n + 1/p` or `B_n` is a `p`-adic integer. -/
lemma local_integer {n : ℕ} (even : Even n) (hn : n ≠ 0) :
    ‖((bernoulli n : ℚ) : ℚ_[p]) + if p-1 ∣ n then (p:ℚ_[p])⁻¹ else 0‖ ≤ 1 := by
  have dvd : (p:ℤ) ∣ S n p + if p-1 ∣ n then 1 else 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, residue hn]
    split_ifs <;> simp
  obtain ⟨s, hs⟩ := dvd
  have hs := congrArg (Int.cast (R := ℚ_[p])) hs
  have p0 := p_ne (p := p)
  have : (S n p : ℚ_[p]) / p + (if p-1 ∣ n then (p:ℚ_[p])⁻¹ else 0) = s := by
    split_ifs at hs ⊢ <;> push_cast at hs <;> field_simp <;> linear_combination hs
  have := Shared.norm_add_le (limit_close (p := p) even)
    (this ▸ Padic.norm_int_le_one s : ‖(S n p : ℚ_[p]) / p + _‖ ≤ 1)
  rwa [← add_assoc, sub_add_cancel] at this

end prime

/-- A rational number that is a `p`-adic integer for every prime `p` is an integer. -/
lemma integer {x : ℚ} (h : ∀ (p : ℕ) [Fact p.Prime], ‖(x : ℚ_[p])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra ne
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd ne
  have : Fact p.Prime := ⟨prime⟩
  have unit := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den x (h p))
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := p) x.den).mpr (by exact_mod_cast dvd)
  rw [Int.cast_natCast, unit] at this
  exact lt_irrefl _ this

/-- Step 2, part (b) (von Staudt and Clausen). The primes `q` for which `q-1` divides `n` are at most
`n+1`. -/
theorem vonStaudtClausen {n : ℕ} (even : Even n) (hn : n ≠ 0) :
    ∃ z : ℤ, bernoulli n + ∑ q ∈ range (n+2) with q.Prime ∧ q-1 ∣ n, (1:ℚ)/q = z := by
  refine integer fun p _ => ?_
  have prime : p.Prime := Fact.out
  -- the members with `q ≠ p` are `p`-adic integers
  have other (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ p) :
      ‖((∑ q ∈ T, (1:ℚ)/q : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [Rat.cast_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q hq => ?_
    refine Padic.norm_rat_le_one fun d => ?_
    rw [one_div, Rat.inv_natCast_den_of_pos (hT q hq).1.pos] at d
    exact (hT q hq).2 (((Nat.prime_dvd_prime_iff_eq prime (hT q hq).1).mp d).symm)
  have loc := local_integer (p := p) even hn
  by_cases d : p-1 ∣ n
  · have mem : p ∈ (range (n+2)).filter fun q => q.Prime ∧ q-1 ∣ n := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), prime, d⟩
    rw [ite_eq_left d] at loc
    have := Shared.norm_add_le loc (other (((range (n+2)).filter fun q => q.Prime ∧ q-1 ∣ n).erase p)
      fun q hq => ⟨(mem_filter.mp (mem_of_mem_erase hq)).2.1, ne_of_mem_erase hq⟩)
    rw [← add_sum_erase _ _ mem, ← add_assoc, Rat.cast_add, Rat.cast_add (bernoulli n)]
    simpa using this
  · rw [ite_eq_right d, add_zero] at loc
    rw [Rat.cast_add]
    refine Shared.norm_add_le loc (other _ fun q hq => ⟨(mem_filter.mp hq).2.1, ?_⟩)
    rintro rfl
    exact d (mem_filter.mp hq).2.2

end Arche.Lessons.PadicAnalysis.BernoulliSums
