import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Totient
import Arche.Lessons.SieveMethods.LargeDifferentiation

namespace Arche.Lessons.SieveMethods.LargeArithmetic
open Finset
open Arche.Lessons.SieveMethods.Shared

/-- `S(t) = ∑ e (n t)` over the elements `n` of `Z`. -/
noncomputable def S (Z : Finset ℤ) (t : ℝ) : ℂ := ∑ n ∈ Z, e (n * t)

/-- `Z` avoids (at least) `k` of the classes modulo `p`. -/
def Avoids (Z : Finset ℤ) (p k : ℕ) : Prop :=
  ∃ B : Finset (ZMod p), B.card = k ∧ ∀ n ∈ Z, (n : ZMod p) ∉ B

/-- The factor `∏ p ∣ q, ν p / (p - ν p)`. -/
noncomputable def w (ν : ℕ → ℕ) (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, (ν p : ℝ) / (p - ν p)

/-- The denominator `L`, a sum over the squarefree `q ≤ Q`. -/
noncomputable def L (ν : ℕ → ℕ) (Q : ℝ) : ℝ := ∑ q ∈ Icc 1 ⌊Q⌋₊ with Squarefree q, w ν q

/-- The numerators `a < q` that are coprime to `q`. -/
def num (q : ℕ) : Finset ℕ := (range q).filter fun a => a.Coprime q

lemma S_add_int (Z : Finset ℤ) (t : ℝ) (k : ℤ) : S Z (t + k) = S Z t := by
  refine sum_congr rfl fun n _ => ?_
  rw [mul_add, ← Int.cast_mul, e_add_int]

/-- The orthogonality of the roots of unity. -/
lemma roots {p : ℕ} (hp : 0 < p) (k : ℤ) :
    ∑ a ∈ range p, e (a * (k / p)) = if (k : ZMod p) = 0 then (p : ℂ) else 0 := by
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  simp_rw [e_nat_mul]
  have hpow : e ((k:ℝ) / p) ^ p = 1 := by
    rw [← e_nat_mul, mul_div_cancel₀ _ hp0, e_int]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h
    have : (((p:ℤ) * m : ℤ) : ℝ) / p = m := by push_cast; field_simp
    rw [this, e_int]; simp
  · have hne : e ((k:ℝ) / p) ≠ 1 := by
      intro h1
      rw [e, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2 : ((2 * Real.pi * (k / p) : ℝ) : ℂ) = ((2 * Real.pi * m : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero; rw [hm]; push_cast; ring
      have h3 : (k:ℝ) / p = m := mul_left_cancel₀ (by positivity) (Complex.ofReal_injective h2)
      have h4 : k = p * m := by rw [div_eq_iff hp0] at h3; exact_mod_cast h3.trans (mul_comm _ _)
      exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr ⟨m, h4⟩)
    have := mul_neg_geom_sum (e ((k:ℝ) / p)) p
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

/-- The part of the sum over the class `b`. -/
noncomputable def part (Z : Finset ℤ) (p : ℕ) (t : ℝ) (b : ZMod p) : ℂ :=
  ∑ n ∈ Z.filter (fun n : ℤ => (n : ZMod p) = b), e (n * t)

/-- The mean square over the points `β + a/p` is the sum of the squares of the parts. -/
lemma meanSquare (Z : Finset ℤ) {p : ℕ} [NeZero p] (β : ℝ) :
    ∑ a ∈ range p, ‖S Z (β + a / p)‖ ^ 2 = p * ∑ b : ZMod p, ‖part Z p β b‖ ^ 2 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ a ∈ range p, (‖S Z (β + a / p)‖ : ℂ) ^ 2 =
      ∑ m ∈ Z, ∑ n ∈ Z, e (m * β) * (starRingEnd ℂ) (e (n * β)) * e (a * ((m - n : ℤ) / p)) := by
    intro a _
    have := norm_sq_sum Z (fun n : ℤ => e (n * β)) (fun n => n * (a / p))
    simp only [← e_add, ← mul_add] at this
    rw [S]
    push_cast at this ⊢
    rw [this]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    congr 2; ring
  have h2 : ∀ b : ZMod p, (‖part Z p β b‖ : ℂ) ^ 2 = ∑ m ∈ Z, ∑ n ∈ Z,
      if (m : ZMod p) = b ∧ (n : ZMod p) = b then e (m * β) * (starRingEnd ℂ) (e (n * β)) else 0 := by
    intro b
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, part, map_sum,
      sum_mul_sum, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rw [sum_filter]; simp [h]
    · simp [h]
  rw [sum_congr rfl h1, sum_congr rfl fun b _ => h2 b, sum_comm, sum_comm (s := univ), mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm, sum_comm (s := univ), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum, roots hp]
  have : ∀ b : ZMod p, ((m : ZMod p) = b ∧ (n : ZMod p) = b) ↔ (b = m ∧ (m : ZMod p) = n) := fun b =>
    ⟨fun h => ⟨h.1.symm, h.1.trans h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm.trans h.1.symm⟩⟩
  simp only [this, Int.cast_sub, sub_eq_zero]
  by_cases h : (m : ZMod p) = n
  · simp [h]; ring
  · simp [h]

/-- nt.sieves.large-arithmetic.proof, step 1. -/
theorem onePrime (Z : Finset ℤ) {p k : ℕ} (hk : k < p) (hZ : Avoids Z p k) (β : ℝ) :
    (k : ℝ) / (p - k) * ‖S Z β‖ ^ 2 ≤ ∑ a ∈ Ico 1 p, ‖S Z (β + a / p)‖ ^ 2 := by
  classical
  have : NeZero p := ⟨by omega⟩
  have hkp : (0:ℝ) < p - k := sub_pos.mpr (by exact_mod_cast hk)
  obtain ⟨B, hB, hav⟩ := hZ
  have h0 : ∀ b ∈ B, part Z p β b = 0 := fun b hb =>
    sum_eq_zero fun n hn => absurd ((mem_filter.mp hn).2 ▸ hb) (hav n (mem_filter.mp hn).1)
  -- at most `p - k` of the parts are not 0
  have hsum : S Z β = ∑ b ∈ Bᶜ, part Z p β b := by
    have h : S Z β = ∑ b, part Z p β b :=
      (sum_fiberwise Z (fun n : ℤ => (n : ZMod p)) fun n => e (n * β)).symm
    rw [h, ← sum_compl_add_sum B, sum_eq_zero (s := B) h0, add_zero]
  have hcard : (Bᶜ.card : ℝ) = p - k := by
    rw [card_compl, ZMod.card, hB, Nat.cast_sub hk.le]
  have hcs : ‖S Z β‖ ^ 2 ≤ (p - k) * ∑ b : ZMod p, ‖part Z p β b‖ ^ 2 := by
    rw [hsum]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [hcard]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _) hkp.le
  have hms := meanSquare Z (p := p) β
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at hms
  simp only [Nat.cast_zero, zero_div, add_zero, zero_add] at hms
  rw [div_mul_eq_mul_div, div_le_iff₀ hkp]
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have := mul_le_mul_of_nonneg_left hcs hp0
  linear_combination this - (p - k : ℝ) * hms

/-- For a prime all numerators from 1 to `p - 1` are coprime to `p`. -/
lemma num_prime {p : ℕ} (hp : p.Prime) : num p = Ico 1 p := by
  ext a
  rw [num, mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Nat.pos_of_ne_zero ?_, h1⟩
    rintro rfl
    exact hp.ne_one (by simpa using h2)
  · rintro ⟨h1, h2⟩
    exact ⟨h2, ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) h2)).symm)⟩

/-- By the Chinese remainder theorem the fractions with the denominator `q * p` are, modulo 1, the
sums of the fractions with the denominators `q` and `p`. -/
lemma split (f : ℝ → ℝ) (hf : ∀ (t : ℝ) (k : ℤ), f (t + k) = f t) {q p : ℕ} (hq : 0 < q)
    (hp : 0 < p) (hqp : q.Coprime p) :
    ∑ a ∈ num (q * p), f (a / (q * p : ℕ)) = ∑ a ∈ num q, ∑ b ∈ num p, f (a / q + b / p) := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have hp0 : (p:ℝ) ≠ 0 := by positivity
  rw [← sum_product']
  let g : ℕ × ℕ → ℕ := fun x => (x.1 * p + x.2 * q) % (q * p)
  have hmem : ∀ x ∈ num q ×ˢ num p, g x ∈ num (q * p) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨a1, a2⟩ := mem_filter.mp h1
    obtain ⟨b1, b2⟩ := mem_filter.mp h2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq hp)), ?_⟩
    rw [Nat.Coprime, (Nat.mod_modEq _ _).gcd_eq]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_add_mul_right_left]; exact a2.mul_left hqp.symm
    · rw [add_comm, Nat.coprime_add_mul_right_left]; exact b2.mul_left hqp
  have hinj : Set.InjOn g (num q ×ˢ num p : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨h3, h4⟩ := mem_product.mp hy
    have a1 := mem_range.mp (mem_filter.mp h1).1
    have a2 := mem_range.mp (mem_filter.mp h2).1
    have a3 := mem_range.mp (mem_filter.mp h3).1
    have a4 := mem_range.mp (mem_filter.mp h4).1
    have hm : x.1 * p + x.2 * q ≡ y.1 * p + y.2 * q [MOD q * p] := hxy
    have m1 : x.1 * p ≡ y.1 * p [MOD q] := by
      have := hm.of_mul_right p
      simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this
    have m2 : x.2 * q ≡ y.2 * q [MOD p] := by
      have := hm.of_mul_left q
      simpa [Nat.ModEq, add_comm (_ * p), Nat.add_mul_mod_self_right] using this
    exact Prod.ext ((Nat.ModEq.cancel_right_of_coprime hqp m1).eq_of_lt_of_lt a1 a3)
      ((Nat.ModEq.cancel_right_of_coprime hqp.symm m2).eq_of_lt_of_lt a2 a4)
  have himg : (num q ×ˢ num p).image g = num (q * p) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr hmem) (le_of_eq ?_)
    have hc : ∀ n, (num n).card = n.totient := fun n => by
      rw [num, Nat.totient_eq_card_coprime]
      exact congrArg card (filter_congr fun a _ => Nat.coprime_comm)
    rw [card_image_of_injOn hinj, card_product, hc, hc, hc, Nat.totient_mul hqp]
  rw [← himg, sum_image hinj]
  refine sum_congr rfl fun x _ => ?_
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div (x.1 * p + x.2 * q) (q * p))
  rw [← hf _ (((x.1 * p + x.2 * q) / (q * p) : ℕ) : ℤ), Int.cast_natCast]
  congr 1
  push_cast at h ⊢
  field_simp
  push_cast [g]
  linarith

/-- nt.sieves.large-arithmetic.proof, step 2. -/
theorem squarefreeModuli (Z : Finset ℤ) (ν : ℕ → ℕ) {Q : ℝ}
    (hν : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ν p < p ∧ Avoids Z p (ν p)) (q : ℕ) (hq : Squarefree q)
    (hqQ : (q:ℝ) ≤ Q) :
    (Z.card : ℝ) ^ 2 * w ν q ≤ ∑ a ∈ num q, ‖S Z (a / q)‖ ^ 2 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases eq_or_ne q 1 with rfl | h1
    · have : num 1 = {0} := by decide
      simp [this, w, S, e_zero]
    · obtain ⟨p, hp, r, hr⟩ := Nat.exists_prime_and_dvd h1
      rw [mul_comm] at hr
      subst hr
      have hr0 : 0 < r := Nat.pos_of_ne_zero (left_ne_zero_of_mul hq.ne_zero)
      have hc : r.Coprime p := Nat.coprime_of_squarefree_mul hq
      have hrQ : (r:ℝ) ≤ Q := le_trans (by exact_mod_cast Nat.le_mul_of_pos_right r hp.pos) hqQ
      have hpQ : (p:ℝ) ≤ Q := le_trans (by exact_mod_cast Nat.le_mul_of_pos_left p hr0) hqQ
      obtain ⟨n1, n2⟩ := hν p hp hpQ
      have hkp : (0:ℝ) < p - ν p := sub_pos.mpr (by exact_mod_cast n1)
      have IH := ih r (lt_mul_of_one_lt_right hr0 hp.one_lt) hq.of_mul_left hrQ
      rw [split (fun t => ‖S Z t‖ ^ 2) (fun t k => by simp only [S_add_int]) hr0 hp.pos hc,
        num_prime hp]
      have hw : w ν (r * p) = w ν r * ((ν p : ℝ) / (p - ν p)) := by
        rw [w, hc.primeFactors_mul, prod_union hc.disjoint_primeFactors, hp.primeFactors,
          prod_singleton, w]
      calc (Z.card : ℝ) ^ 2 * w ν (r * p)
          = (ν p : ℝ) / (p - ν p) * ((Z.card : ℝ) ^ 2 * w ν r) := by rw [hw]; ring
        _ ≤ (ν p : ℝ) / (p - ν p) * ∑ a ∈ num r, ‖S Z (a / r)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left IH (by positivity)
        _ ≤ _ := by
            rw [mul_sum]
            exact sum_le_sum fun a _ => onePrime Z n1 n2 _

/-- Two different fractions with denominators up to `Q` differ by at least `Q⁻²` modulo 1. -/
lemma spacing {q r a b : ℕ} (ha : a ∈ num q) (hb : b ∈ num r) (h : (q, a) ≠ (r, b)) {Q : ℝ}
    (hq : (q:ℝ) ≤ Q) (hr : (r:ℝ) ≤ Q) (k : ℤ) :
    (Q ^ 2)⁻¹ ≤ |(a:ℝ) / q - b / r - k| := by
  obtain ⟨a1, a2⟩ := mem_filter.mp ha
  obtain ⟨b1, b2⟩ := mem_filter.mp hb
  have a1 := mem_range.mp a1
  have b1 := mem_range.mp b1
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hne : (a:ℤ) * r - b * q - k * (q * r) ≠ 0 := by
    intro h0
    have d1 : q ∣ r := by
      have : (q:ℤ) ∣ a * r := ⟨b + k * r, by linear_combination h0⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left a2.symm (by exact_mod_cast this))
    have d2 : r ∣ q := by
      have : (r:ℤ) ∣ b * q := ⟨a - k * q, by linear_combination -h0⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left b2.symm (by exact_mod_cast this))
    obtain rfl := Nat.dvd_antisymm d1 d2
    have h1 : (a:ℤ) - b = q * k := by
      have hz : (q:ℤ) ≠ 0 := by omega
      apply mul_right_cancel₀ hz; linear_combination h0
    have h2 : (a:ℤ) - b = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ⟨k, h1⟩ ?_
      rw [abs_lt]; constructor <;> omega
    exact h (by rw [show a = b by omega])
  have e1 : (a:ℝ) / q - b / r - k = ((a * r - b * q - k * (q * r) : ℤ) : ℝ) / (q * r) := by
    push_cast; field_simp
  have h1 : (1:ℝ) ≤ |((a * r - b * q - k * (q * r) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [e1, abs_div, abs_of_pos (mul_pos hq0 hr0), inv_eq_one_div]
  refine div_le_div₀ (abs_nonneg _) h1 (mul_pos hq0 hr0) ?_
  rw [sq]; exact mul_le_mul hq hr hr0.le (hq0.le.trans hq)

lemma w_nonneg {ν : ℕ → ℕ} {Q : ℝ} (hν : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ν p < p) {q : ℕ}
    (hq : (q:ℝ) ≤ Q) : 0 ≤ w ν q := prod_nonneg fun p hp => by
  have hpq : (p:ℝ) ≤ q := by exact_mod_cast Nat.le_of_mem_primeFactors hp
  have : (ν p : ℝ) < p := by
    exact_mod_cast hν p (Nat.prime_of_mem_primeFactors hp) (hpq.trans hq)
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

/-- The term for `q = 1` is 1. -/
lemma one_le_L {ν : ℕ → ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (hν : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ν p < p) :
    1 ≤ L ν Q := by
  have h1 : 1 ∈ (Icc 1 ⌊Q⌋₊).filter Squarefree :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hQ)⟩, squarefree_one⟩
  calc (1:ℝ) = w ν 1 := by simp [w]
    _ ≤ _ := single_le_sum (f := w ν) (fun q hq => w_nonneg hν
      ((Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hq).1).2)) h1

/-- nt.sieves.large-arithmetic.proof, step 3. The large sieve for a set in an interval with `N`
integers. -/
theorem largeArithmetic (Z : Finset ℤ) (M : ℤ) (N : ℕ) (hZ : Z ⊆ Ioc M (M + N)) {Q : ℝ}
    (hQ : 1 ≤ Q) (ν : ℕ → ℕ)
    (hν : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ν p < p ∧ Avoids Z p (ν p)) :
    (Z.card : ℝ) ≤ (Real.pi * N + Q ^ 2) / ∑ q ∈ Icc 1 ⌊Q⌋₊ with Squarefree q,
      ∏ p ∈ q.primeFactors, (ν p : ℝ) / (p - ν p) := by
  classical
  change _ ≤ _ / L ν Q
  have hν1 : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Q → ν p < p := fun p h1 h2 => (hν p h1 h2).1
  have hL := one_le_L hQ hν1
  rw [le_div_iff₀ (by linarith)]
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
  have hZ0 : (0:ℝ) < Z.card := by exact_mod_cast hne.card_pos
  have hcN : Z.card ≤ N := by simpa using card_le_card hZ
  have hN : 1 ≤ N := hne.card_pos.trans_le hcN
  have hQ0 : 0 ≤ Q := by linarith
  have hfl : ∀ q ∈ Icc 1 ⌊Q⌋₊, (q:ℝ) ≤ Q := fun q hq =>
    (Nat.le_floor_iff hQ0).mp (mem_Icc.mp hq).2
  -- the second step: a lower bound for the sum over all fractions
  have lower : L ν Q * (Z.card : ℝ) ^ 2 ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ num q, ‖S Z (a / q)‖ ^ 2 := by
    rw [L, sum_mul]
    refine (sum_le_sum fun q hq => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    rw [mul_comm]
    exact squarefreeModuli Z ν hν q h2 (hfl q h1)
  -- the large sieve inequality: an upper bound
  have upper : ∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ num q, ‖S Z (a / q)‖ ^ 2 ≤ (Real.pi * N + Q ^ 2) * Z.card := by
    rcases lt_or_ge Q 2 with hQ2 | hQ2
    · have : ⌊Q⌋₊ = 1 := (Nat.floor_eq_iff hQ0).mpr ⟨by simpa using hQ, by norm_num; exact hQ2⟩
      have h1 : num 1 = {0} := by decide
      rw [this, Icc_self, sum_singleton, h1, sum_singleton]
      have : S Z ((0:ℕ) / (1:ℕ)) = Z.card := by simp [S, e_zero]
      rw [this, Complex.norm_natCast, sq]
      refine mul_le_mul_of_nonneg_right ?_ hZ0.le
      have : (Z.card : ℝ) ≤ N := by exact_mod_cast hcN
      nlinarith [Real.two_le_pi, sq_nonneg Q, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    · let a : ℤ → ℂ := fun n => if n ∈ Z then 1 else 0
      have hS : ∀ t, trig M N a t = S Z t := fun t => by
        simp only [trig, a, ite_mul, one_mul, zero_mul]
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ]; rfl
      have hA : ∑ n ∈ Ioc M (M+N), ‖a n‖ ^ 2 = Z.card := by
        have : ∀ n, ‖a n‖ ^ 2 = if n ∈ Z then (1:ℝ) else 0 := fun n => by
          simp only [a]; split_ifs <;> simp
        simp_rw [this]
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZ]; simp
      have hsep : Separated ((Icc 1 ⌊Q⌋₊).sigma fun q => num q)
          (fun x => (x.2 : ℝ) / x.1) (Q ^ 2)⁻¹ := by
        intro x hx y hy hxy
        obtain ⟨x1, x2⟩ := mem_sigma.mp hx
        obtain ⟨y1, y2⟩ := mem_sigma.mp hy
        refine spacing x2 y2 (fun h => hxy ?_) (hfl _ x1) (hfl _ y1) _
        obtain ⟨u, v⟩ := x
        obtain ⟨u', v'⟩ := y
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl
      have hδ : (Q ^ 2)⁻¹ ≤ 1/2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le two_pos (by nlinarith)
      have := (LargeDifferentiation.large _ _ (by positivity) hδ hsep M hN a).1
      rw [hA, inv_inv, sum_sigma] at this
      simpa only [hS] using this
  have := lower.trans upper
  rw [mul_comm]
  refine le_of_mul_le_mul_right ?_ hZ0
  linarith

end Arche.Lessons.SieveMethods.LargeArithmetic
