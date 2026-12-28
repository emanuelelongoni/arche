import Arche.Lessons.Astra.NtProgressions1.Theta
import Arche.Developments.Treatises.Primes

namespace Arche.Lessons.Astra.NtProgressions1.Counting

noncomputable section
open Filter Topology Finset Real
variable {q : ℕ} 
def primes (a : ZMod q) (x : ℝ) :=
  (range (⌊x⌋₊+1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a
def number (a : ZMod q) (x : ℝ) : ℝ := (primes a x).card
def weight (a : ZMod q) (x : ℝ) := ∑ p ∈ primes a x, log p

lemma isPrime {a : ZMod q} {x : ℝ} {p : ℕ} (hp : p ∈ primes a x) :
    p.Prime ∧ p ≤ ⌊x⌋₊ :=
  ⟨(mem_filter.mp hp).2.1, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)⟩

lemma squeeze (a : ZMod q) {x e : ℝ} (hx : 1 < x) (_he : 0 < e) (he' : e < 1) :
    weight a x ≤ number a x * log x ∧
    number a x * log x / x ≤ (1/(1-e)) * (weight a x / x) + log x / x^e := by
  have h : 0 < x := one_pos.trans hx
  have l := log_pos hx
  have u (p : ℕ) (hp : p ∈ primes a x) : log p ≤ log x :=
    log_le_log (by exact_mod_cast (isPrime hp).1.pos) ((Nat.le_floor_iff h.le).mp (isPrime hp).2)
  constructor
  · simpa [weight,number] using (sum_le_sum u)
  let y := x ^ (1-e)
  have hy : 0 < y := by unfold y; positivity
  let t := (primes a x).filter (fun p => p ≤ ⌊y⌋₊)
  have count : (t.card : ℝ) ≤ y := by
    have s : t ⊆ Ioc 0 ⌊y⌋₊ := fun p hp =>
      mem_Ioc.mpr ⟨(isPrime (mem_filter.mp hp).1).1.pos,(mem_filter.mp hp).2⟩
    exact le_trans (Nat.cast_le.mpr (by simpa using card_le_card s)) (Nat.floor_le hy.le)
  have per (p : ℕ) (hp : p ∈ primes a x) :
      (1-e) * log x ≤ log p + if p ∈ t then (1-e)*log x else 0 := by
    split
    · have z : 0 ≤ log p := log_nonneg (by exact_mod_cast (isPrime hp).1.one_lt.le)
      nlinarith
    next hn =>
      have b : ⌊y⌋₊ < p := lt_of_not_ge fun le => hn (mem_filter.mpr ⟨hp,le⟩)
      rw [add_zero,← log_rpow h]
      exact log_le_log hy ((Nat.floor_lt hy.le).mp b).le

  have lo := sum_le_sum per
  have eq : (primes a x).filter (· ∈ t) = t := by ext p; simp [t]
  rw [sum_add_distrib,← sum_filter,eq] at lo
  simp only [sum_const,nsmul_eq_mul] at lo
  have ep : 0 < 1-e := by linarith
  have aux : (1-e)*log x * (number a x - y) ≤ weight a x := by
    unfold number weight
    nlinarith only [lo,mul_le_mul_of_nonneg_right count (mul_pos ep l).le]
  have hp : 0 < x^e := by positivity
  have ey : y = x / x^e := by unfold y; rw [rpow_sub h,rpow_one]
  rw [ey] at aux
  apply (div_le_iff₀ h).mpr
  calc
    _ = 1/(1-e) * ((1-e)*log x*(number a x - x/x^e)) + log x*(x/x^e) := by
      field_simp; ring
    _ ≤ 1/(1-e)*weight a x + log x*(x/x^e) := by gcongr
    _ = _ := by field_simp

lemma share (a : ZMod q) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => weight a x / x) atTop (𝓝 c)) :
    Tendsto (fun x => number a x * log x / x) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · filter_upwards [h.eventually_const_lt hb,eventually_gt_atTop 1] with x h₁ hx
    exact h₁.trans_le (div_le_div_of_nonneg_right
      (squeeze a (e := 1/2) hx (by norm_num) (by norm_num)).1 (one_pos.trans hx).le)
  have bp := hc.trans hb
  let e := (b-c)/(2*b)
  have ep : 0 < e := div_pos (sub_pos.mpr hb) (by positivity)
  have lt : e < 1 := (div_lt_one (by positivity : 0 < 2*b)).mpr (by linarith)
  have hlim := (h.const_mul (1/(1-e))).add (isLittleO_log_rpow_atTop ep).tendsto_div_nhds_zero
  have small : 1/(1-e)*c + 0 < b := by
    rw [add_zero,div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by linarith)]
    have hbe : b*e = (b-c)/2 := by unfold e; field_simp
    linarith
  filter_upwards [hlim.eventually_lt_const small,eventually_gt_atTop 1] with x h₁ hx
  exact (squeeze a hx ep lt).2.trans_lt h₁

theorem certificate [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun x => weight a x / x) atTop (𝓝 (1/(q.totient:ℝ))) ∧
    Tendsto (fun x => number a x * log x / x) atTop (𝓝 (1/(q.totient:ℝ))) ∧
    Tendsto (fun x => number a x / (⌊x⌋₊.primeCounting : ℝ)) atTop (𝓝 (1/(q.totient:ℝ))) ∧
    (∀ p : ℕ, p.Prime → ¬IsUnit (p : ZMod q) → p ∣ q) ∧
    {p : ℕ | p.Prime ∧ ¬IsUnit (p : ZMod q)}.Finite := by
  have ht := Theta.theta a ha
  have hq := Nat.totient_pos.mpr (NeZero.pos q)
  have hc := share a (by positivity : 0 < 1/(q.totient:ℝ)) ht
  have exceptions (p : ℕ) (hp : p.Prime) (h : ¬IsUnit (p : ZMod q)) : p ∣ q :=
    not_not.mp ((ZMod.isUnit_prime_iff_not_dvd hp).not.mp h)
  refine ⟨ht,hc,?_,exceptions,(Set.finite_Iic q).subset (fun p hp =>
    Nat.le_of_dvd (NeZero.pos q) (exceptions p hp.1 hp.2))⟩
  have e := hc.div Arche.Developments.Treatises.Primes.pnt one_ne_zero
  rw [div_one] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have h := one_pos.trans hx
  have l := log_pos hx
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ h.ne',mul_div_mul_right _ _ l.ne']
end
end Arche.Lessons.Astra.NtProgressions1.Counting
