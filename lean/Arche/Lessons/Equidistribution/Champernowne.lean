import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Finset Filter Topology
noncomputable section
namespace Arche.Lessons.Equidistribution.Champernowne

/-- The decimal digits of `n`, the leading digit first. -/
def dec (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse
/-- The digits of `1, 2, …, m` in their order. -/
def word (m : ℕ) : List ℕ := (List.range m).flatMap fun n => dec (n+1)
/-- The digits after the point of `0.123456789101112…`; place `p` is counted from `0`. -/
def xi (p : ℕ) : ℕ := (word (p+1)).getD p 0

def len (n : ℕ) : ℕ := (Nat.digits 10 n).length
def dig (n i : ℕ) : ℕ := (dec n).getD i 0
/-- The place at which the integer `m+1` begins. -/
def start (m : ℕ) : ℕ := (word m).length

lemma word_succ (m : ℕ) : word (m+1) = word m ++ dec (m+1) := by
  simp [word, List.range_succ, List.flatMap_append]

lemma start_succ (m : ℕ) : start (m+1) = start m + len (m+1) := by
  simp [start, word_succ, dec, len]

lemma len_pos {n : ℕ} (h : 0 < n) : 0 < len n :=
  List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr h.ne')

lemma start_mono : Monotone start := monotone_nat_of_le_succ fun m => by rw [start_succ]; omega

lemma le_start (m : ℕ) : m ≤ start m := by
  induction m with
  | zero => omega
  | succ m ih => rw [start_succ]; have := len_pos (show 0 < m+1 by omega); omega

lemma stable {m m' : ℕ} (h : m ≤ m') {p : ℕ} (hp : p < start m) :
    (word m').getD p 0 = (word m).getD p 0 := by
  induction m', h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih, word_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hp.trans_le (start_mono hj))]

/-- The digits of `m+1` stand at the places from `start m` on. -/
lemma xi_at {m i : ℕ} (hi : i < len (m+1)) : xi (start m+i) = dig (m+1) i := by
  have h1 : start m + i < start (m+1) := by rw [start_succ]; omega
  have h2 : start m + i < start (start m+i+1) := by have := le_start (start m+i+1); omega
  have e : (word (start m+i+1)).getD (start m+i) 0 = (word (m+1)).getD (start m+i) 0 := by
    rcases le_total (m+1) (start m+i+1) with h | h
    · exact stable h h1
    · exact (stable h h2).symm
  rw [xi, e, word_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [start]),
    dig, List.getD_eq_getElem?_getD]
  simp [start]

lemma len_eq {d n : ℕ} (h1 : 10^d ≤ n) (h2 : n < 10^(d+1)) : len n = d+1 := by
  have a : len n ≤ d+1 := (Nat.digits_length_le_iff (by decide) n).mpr h2
  have b : d < len n := (Nat.lt_digits_length_iff (by decide) n).mpr h1
  omega

lemma len_bounds {n : ℕ} (h : 0 < n) : ∃ d, len n = d+1 ∧ 10^d ≤ n ∧ n < 10^(d+1) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (len_pos h).ne'
  exact ⟨d,hd,(Nat.lt_digits_length_iff (by decide) n).mp (by change d < len n; omega),
    (Nat.digits_length_le_iff (by decide) n).mp (by change len n ≤ d+1; omega)⟩

lemma dig_eq {n i : ℕ} (hi : i < len n) : dig n i = n/10^(len n-1-i)%10 := by
  rw [← Nat.getD_digits _ _ (by decide), dig, dec, List.getD_eq_getElem?_getD,
    List.getElem?_reverse hi, ← List.getD_eq_getElem?_getD]
  rfl

/-- A block of `k` digits is a residue modulo `10^k`. -/
lemma residue (k : ℕ) (B : ℕ → ℕ) (hB : ∀ j < k, B j < 10) : ∃ v < 10^k, ∀ u : ℕ,
    (∀ j < k, u/10^(k-1-j)%10 = B j) ↔ u%10^k = v := by
  induction k with
  | zero => exact ⟨0,by simp,fun u => by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨v,hv,h⟩ := ih fun j hj => hB j (by omega)
    have hk := hB k (by omega)
    refine ⟨B k+10*v,by rw [pow_succ]; omega,fun u => ?_⟩
    have e : u%10^(k+1) = u%10 + 10*(u/10%10^k) := by rw [pow_succ', Nat.mod_mul]
    have s : (∀ j < k+1, u/10^(k+1-1-j)%10 = B j) ↔
        (∀ j < k, u/10/10^(k-1-j)%10 = B j) ∧ u%10 = B k := by
      constructor
      · refine fun a => ⟨fun j hj => ?_,by simpa using a k (by omega)⟩
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k-1-j+1 = k+1-1-j by omega]
        exact a j (by omega)
      · rintro ⟨a,b⟩ j hj
        rcases (show j < k ∨ j = k by omega) with c | rfl
        · have := a j c
          rwa [Nat.div_div_eq_div_mul, ← pow_succ', show k-1-j+1 = k+1-1-j by omega] at this
        · simpa using b
    rw [s, h, e]
    omega

/-- A condition on the residue of `n/q` modulo `Q` is periodic, and it is true for the share `1/Q`
of each period. -/
lemma periodicCount {q Q v : ℕ} (hq : 0 < q) (hv : v < Q) (a w : ℕ) :
    |(((Ico a (a+w)).filter fun n => n/q%Q = v).card : ℝ) - (w:ℝ)/Q| ≤ q*Q := by
  have hQ : 0 < Q := by omega
  let p (n : ℕ) : Prop := n/q%Q = v
  have per : Function.Periodic p (q*Q) := fun n => by
    simp only [p]
    rw [Nat.add_mul_div_left _ _ hq, Nat.add_mod_right]
  have one : (q*Q).count p = q := by
    rw [Nat.count_eq_card_filter_range]
    have : (range (q*Q)).filter p = Ico (q*v) (q*v+q) := by
      ext n
      simp only [mem_filter, mem_range, mem_Ico, p]
      constructor
      · rintro ⟨h1,h2⟩
        rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h1)] at h2
        have := Nat.div_add_mod n q
        have := Nat.mod_lt n hq
        rw [h2] at *
        omega
      · rintro ⟨h1,h2⟩
        have e : n/q = v := by
          rw [Nat.div_eq_iff hq, mul_comm v q]; constructor <;> omega
        refine ⟨?_,by rw [e, Nat.mod_eq_of_lt hv]⟩
        calc n < q*(v+1) := by rw [mul_add, mul_one]; exact h2
          _ ≤ q*Q := Nat.mul_le_mul_left _ hv
    rw [this]; simp
  have full (t : ℕ) : ((Ico a (a+q*Q*t)).filter p).card = t*q := by
    induction t with
    | zero => simp
    | succ t ih =>
      have u : Ico a (a+q*Q*(t+1)) = Ico a (a+q*Q*t) ∪ Ico (a+q*Q*t) (a+q*Q*t+q*Q) := by
        rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; ring
      rw [u, filter_union, card_union_of_disjoint
        (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
        Nat.filter_Ico_card_eq_of_periodic _ _ _ per, one]
      ring
  let t := w/(q*Q)
  let r := w%(q*Q)
  have wt : w = q*Q*t + r := (Nat.div_add_mod w (q*Q)).symm
  have rl : r < q*Q := Nat.mod_lt _ (by positivity)
  have c : ((Ico a (a+w)).filter p).card = t*q + ((Ico (a+q*Q*t) (a+w)).filter p).card := by
    rw [← full t, ← card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ← filter_union,
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have y : ((Ico (a+q*Q*t) (a+w)).filter p).card ≤ r := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]; omega
  change |(((Ico a (a+w)).filter p).card : ℝ) - _| ≤ _
  have Q0 : (0:ℝ) < Q := by exact_mod_cast hQ
  have e2 : (w:ℝ)/Q = t*q + r/Q := by
    have : (w:ℝ) = q*Q*t + r := by exact_mod_cast wt
    rw [this]; field_simp
  rw [c, e2]
  push_cast
  have y' : ((((Ico (a+q*Q*t) (a+w)).filter p).card : ℕ) : ℝ) ≤ r := by exact_mod_cast y
  have rl' : (r:ℝ) ≤ q*Q := by exact_mod_cast rl.le
  have r1 : (r:ℝ)/Q ≤ r := div_le_self (by positivity) (by exact_mod_cast hQ)
  have r2 : 0 ≤ (r:ℝ)/Q := by positivity
  have y0 : (0:ℝ) ≤ (((Ico (a+q*Q*t) (a+w)).filter p).card : ℕ) := by positivity
  rw [abs_le]
  constructor <;> linarith

section Block
variable (k : ℕ) (B : ℕ → ℕ)

/-- `B` begins at the place `p` of the sequence. -/
def At (p : ℕ) : Prop := ∀ j < k, xi (p+j) = B j
/-- `B` stands inside `n`, from its digit `i` on. -/
def Inside (n i : ℕ) : Prop := i+k ≤ len n ∧ ∀ j < k, dig n (i+j) = B j
open scoped Classical in
def at' (p : ℕ) : ℝ := if At k B p then 1 else 0
open scoped Classical in
def ins (n i : ℕ) : ℝ := if Inside k B n i then 1 else 0
/-- The surplus of the occurrences of `B` inside `n` over the expected number. -/
def R (n : ℕ) : ℝ := ∑ i ∈ range (len n), (ins k B n i - 1/10^k)

variable {k B}

lemma at_bounds (p : ℕ) : 0 ≤ at' k B p ∧ at' k B p ≤ 1 := by unfold at'; split_ifs <;> norm_num
lemma ins_bounds (n i : ℕ) : 0 ≤ ins k B n i ∧ ins k B n i ≤ 1 := by
  unfold ins; split_ifs <;> norm_num
lemma share_bounds (k : ℕ) : (0:ℝ) < 1/10^k ∧ (1:ℝ)/10^k ≤ 1 :=
  ⟨by positivity,div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩

/-- One place in the integers with `d+1` digits. -/
lemma onePlace (hB : ∀ j < k, B j < 10) {d a : ℕ} (ha : a ≤ 10^(d+1)) (h0 : 10^d ≤ a) {i : ℕ}
    (hi : i < d+1) : |∑ n ∈ Ico (10^d) a, (ins k B n i - 1/10^k)| ≤
      10^(d+1-i) + if i+k ≤ d+1 then 0 else 10^(d+1) := by
  classical
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h0
  have L (n : ℕ) (hn : n ∈ Ico (10^d) (10^d+w)) : len n = d+1 := by
    rw [mem_Ico] at hn; exact len_eq hn.1 (by omega)
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one_div]
  split_ifs with h
  · obtain ⟨v,hv,hr⟩ := residue k B hB
    have e : ∑ n ∈ Ico (10^d) (10^d+w), ins k B n i =
        ((Ico (10^d) (10^d+w)).filter fun n => n/10^(d+1-k-i)%10^k = v).card := by
      rw [← sum_boole]
      apply sum_congr rfl
      intro n hn
      have l := L n hn
      unfold ins
      have : Inside k B n i ↔ n/10^(d+1-k-i)%10^k = v := by
        rw [← hr, Inside, l]
        constructor
        · rintro ⟨_,b⟩ j hj
          rw [← b j hj, dig_eq (by omega), l, Nat.div_div_eq_div_mul, ← pow_add]
          congr 3; omega
        · refine fun b => ⟨h,fun j hj => ?_⟩
          rw [← b j hj, dig_eq (by omega), l, Nat.div_div_eq_div_mul, ← pow_add]
          congr 3; omega
      simp only [this]
    rw [e]
    have := periodicCount (q := 10^(d+1-k-i)) (Q := 10^k) (by positivity) hv (10^d) w
    push_cast at this
    rw [← pow_add, show d+1-k-i+k = d+1-i by omega] at this
    rw [add_zero]
    exact this
  · rw [sum_eq_zero (fun n hn => by
      unfold ins; exact ite_eq_right (fun c => h (by rw [← L n hn]; exact c.1))), zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    have : (w:ℝ) ≤ 10^(d+1) := by exact_mod_cast (show w ≤ 10^(d+1) by omega)
    have b := div_le_self (show (0:ℝ) ≤ w by positivity) (one_le_pow₀ (n := k) (show (1:ℝ) ≤ 10 by norm_num))
    linarith [show (0:ℝ) ≤ 10^(d+1-i) by positivity]

/-- nt.equidistribution.champernowne.proof, step 1. Here `a = m+1` and the integers have `d+1`
digits. The first sum of errors is geometric, the second runs over fewer than `k` places. -/
theorem oneLength (hB : ∀ j < k, B j < 10) {d a : ℕ} (ha : a ≤ 10^(d+1)) (h0 : 10^d ≤ a) :
    |∑ n ∈ Ico (10^d) a, R k B n| ≤ (k+2)*10^(d+1) := by
  have L (n : ℕ) (hn : n ∈ Ico (10^d) a) : len n = d+1 := by
    rw [mem_Ico] at hn; exact len_eq hn.1 (by omega)
  have e : ∑ n ∈ Ico (10^d) a, R k B n =
      ∑ i ∈ range (d+1), ∑ n ∈ Ico (10^d) a, (ins k B n i - 1/10^k) := by
    rw [sum_comm]
    exact sum_congr rfl fun n hn => by rw [R, L n hn]
  have geo (d : ℕ) : ∑ i ∈ range (d+1), (10:ℝ)^(d+1-i) ≤ 2*10^(d+1) := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      rw [pow_succ (10:ℝ) (d+1)]
      linarith [show (0:ℝ) < 10^(d+1) by positivity]
  have edge : ∑ i ∈ range (d+1), (if i+k ≤ d+1 then (0:ℝ) else 10^(d+1)) ≤ k*10^(d+1) := by
    have flip (i : ℕ) : (if i+k ≤ d+1 then (0:ℝ) else 10^(d+1)) =
        if ¬ i+k ≤ d+1 then 10^(d+1) else 0 := by by_cases h : i+k ≤ d+1 <;> simp [h]
    simp_rw [flip]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    gcongr
    refine (card_le_card (t := Ico (d+1-k) (d+1)) fun i hi => ?_).trans (by simp; omega)
    simp only [mem_filter, mem_range, mem_Ico] at hi ⊢
    omega
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
    onePlace hB ha h0 (mem_range.mp hi)).trans ?_)
  rw [sum_add_distrib]
  linarith [geo d]

lemma R_abs (n : ℕ) : |R k B n| ≤ len n := by
  unfold R
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simp))
  have a := ins_bounds (k := k) (B := B) n i
  have b := share_bounds k
  rw [abs_le]; constructor <;> linarith

/-- All integers with at most `d` digits, by adding step 1 for the lengths from `k` on. -/
lemma allLengths (hk : 0 < k) (hB : ∀ j < k, B j < 10) (d : ℕ) (hd : k-1 ≤ d) :
    |∑ n ∈ Ico 1 (10^d), R k B n| ≤ k*10^k + 2*(k+2)*10^d := by
  induction d, hd using Nat.le_induction with
  | base =>
    have : |∑ n ∈ Ico 1 (10^(k-1)), R k B n| ≤ ∑ _n ∈ Ico 1 (10^(k-1)), (k:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => (R_abs n).trans ?_)
      rw [mem_Ico] at hn
      have : len n ≤ k-1 := (Nat.digits_length_le_iff (by decide) n).mpr hn.2
      exact_mod_cast (show len n ≤ k by omega)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at this
    have p : ((10^(k-1)-1:ℕ):ℝ) ≤ 10^k := by
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))
    have q := mul_le_mul_of_nonneg_right p (show (0:ℝ) ≤ k by positivity)
    linarith [show (0:ℝ) ≤ 2*(k+2)*10^(k-1) by positivity]
  | succ d hd ih =>
    have one : 1 ≤ 10^d := Nat.one_le_pow _ _ (by decide)
    have up : 10^d ≤ 10^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← sum_Ico_consecutive _ one up]
    refine (abs_add_le _ _).trans ((add_le_add ih (oneLength hB le_rfl up)).trans ?_)
    rw [pow_succ (10:ℝ) d]
    nlinarith [show (0:ℝ) ≤ (k+2)*10^d by positivity]

/-- Sums over places are sums over integers and their digits. -/
lemma places (g : ℕ → ℝ) (m : ℕ) : ∑ p ∈ range (start m), g p =
    ∑ n ∈ range m, ∑ i ∈ range (len (n+1)), g (start n+i) := by
  induction m with
  | zero => simp [start, word]
  | succ m ih => rw [start_succ, sum_range_add, ih, sum_range_succ]

/-- Blocks that begin in `n+1` and end later: fewer than `k` places. -/
lemma crossing (n : ℕ) :
    |∑ i ∈ range (len (n+1)), (at' k B (start n+i) - ins k B (n+1) i)| ≤ k := by
  have h (i : ℕ) (hi : i ∈ range (len (n+1))) : |at' k B (start n+i) - ins k B (n+1) i| ≤
      if i+k ≤ len (n+1) then 0 else 1 := by
    rw [mem_range] at hi
    split_ifs with c
    · have : At k B (start n+i) ↔ Inside k B (n+1) i := by
        have e (j : ℕ) (hj : j < k) : xi (start n+i+j) = dig (n+1) (i+j) := by
          rw [add_assoc]; exact xi_at (by omega)
        exact ⟨fun a => ⟨c,fun j hj => by rw [← e j hj]; exact a j hj⟩,
          fun a j hj => by rw [e j hj]; exact a.2 j hj⟩
      have e : at' k B (start n+i) = ins k B (n+1) i := by
        unfold at' ins
        by_cases a : At k B (start n+i)
        · rw [ite_eq_left a, ite_eq_left (this.mp a)]
        · rw [ite_eq_right a, ite_eq_right (fun b => a (this.mpr b))]
      rw [e, sub_self, abs_zero]
    · have a := at_bounds (k := k) (B := B) (start n+i)
      have b := ins_bounds (k := k) (B := B) (n+1) i
      rw [abs_le]; constructor <;> linarith
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  have flip (i : ℕ) : (if i+k ≤ len (n+1) then (0:ℝ) else 1) =
      if ¬ i+k ≤ len (n+1) then 1 else 0 := by by_cases h : i+k ≤ len (n+1) <;> simp [h]
  simp_rw [flip]
  rw [sum_boole]
  have : ((range (len (n+1))).filter fun i => ¬ i+k ≤ len (n+1)).card ≤ k := by
    refine (card_le_card (t := Ico (len (n+1)-k) (len (n+1))) fun i hi => ?_).trans (by simp; omega)
    simp only [mem_filter, mem_range, mem_Ico] at hi ⊢
    omega
  exact_mod_cast this

/-- The constant of step 2. -/
def C (k : ℕ) : ℝ := k*10^k + 2*(k+2) + k + 1

/-- nt.equidistribution.champernowne.proof, step 2: the error among the first `L` places, which end
inside `m+1`, an integer with `d+1` digits. -/
theorem error (hk : 0 < k) (hB : ∀ j < k, B j < 10) {m d r : ℕ} (h1 : 10^d ≤ m+1)
    (h2 : m+1 < 10^(d+1)) (hr : r ≤ d+1) (hd : k ≤ d+1) :
    |∑ p ∈ range (start m+r), (at' k B p - 1/10^k)| ≤ C k*10^(d+1) := by
  have T : (1:ℝ) ≤ 10^(d+1) := one_le_pow₀ (by norm_num)
  have split : ∑ p ∈ range (start m+r), (at' k B p - 1/10^k) =
      ∑ n ∈ Ico 1 (m+1), R k B n +
      ∑ n ∈ range m, ∑ i ∈ range (len (n+1)), (at' k B (start n+i) - ins k B (n+1) i) +
      ∑ i ∈ range r, (at' k B (start m+i) - 1/10^k) := by
    rw [sum_range_add, places, sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [add_comm 1 n, R, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have a : |∑ n ∈ Ico 1 (m+1), R k B n| ≤ k*10^k + 2*(k+2)*10^(d+1) := by
    rw [← sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by decide)) h1]
    refine (abs_add_le _ _).trans ((add_le_add (allLengths hk hB d (by omega))
      (oneLength hB h2.le h1)).trans ?_)
    rw [pow_succ (10:ℝ) d]
    nlinarith [show (0:ℝ) ≤ (k+2)*10^d by positivity]
  have b : |∑ n ∈ range m, ∑ i ∈ range (len (n+1)), (at' k B (start n+i) - ins k B (n+1) i)| ≤
      k*10^(d+1) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => crossing n).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    gcongr
    exact_mod_cast (show m ≤ 10^(d+1) by omega)
  have c : |∑ i ∈ range r, (at' k B (start m+i) - 1/10^k)| ≤ 10^(d+1) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans ?_)
    · have a := at_bounds (k := k) (B := B) (start m+i)
      have b := share_bounds k
      rw [abs_le]; constructor <;> linarith
    · rw [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast hr.trans (Nat.lt_pow_self (by decide)).le
  rw [split, C]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a b)) c).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left T (show (0:ℝ) ≤ k*10^k by positivity)]

/-- The integers with one digit less give many places. -/
lemma manyPlaces {m d : ℕ} (h : 10^(d+1) ≤ m+1) : 9*(d+1)*10^d ≤ start m := by
  have step (w : ℕ) (hw : 10^d-1+w ≤ 10^(d+1)-1) : (d+1)*w ≤ start (10^d-1+w) := by
    have one : 0 < 10^d := by positivity
    induction w with
    | zero => simp
    | succ w ih =>
      rw [← add_assoc, start_succ, len_eq (d := d) (by omega) (by omega)]
      have := ih (by omega)
      rw [Nat.mul_succ]; omega
  have one : 0 < 10^d := by positivity
  have e : 10^(d+1) = 10*10^d := pow_succ' _ _
  have := (step (9*10^d) (by omega)).trans (start_mono (show 10^d-1+9*10^d ≤ m by omega))
  calc _ = (d+1)*(9*10^d) := by ring
    _ ≤ _ := this

open scoped Classical in
/-- nt.equidistribution.champernowne.proof. Among the first `L` digits of `0.1234567891011…` the
share of the places at which the block `B` of `k` digits begins tends to `10^(-k)`. -/
theorem champernowne (k : ℕ) (hk : 1 ≤ k) (B : ℕ → ℕ) (hB : ∀ j < k, B j < 10) :
    Tendsto (fun L : ℕ => (((range L).filter fun p => ∀ j < k, xi (p+j) = B j).card : ℝ)/L)
      atTop (𝓝 (1/10^k)) := by
  have C0 : 0 ≤ C k := by unfold C; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D,hD⟩ := exists_nat_gt (100*C k/(9*ε))
  have h9 : 0 < 9*ε := by positivity
  rw [div_lt_iff₀ h9] at hD
  refine ⟨start (10^(D+k+2)),fun L hL => ?_⟩
  -- the integer in which the first L digits end
  obtain ⟨m,m1,m2⟩ : ∃ m, L < start (m+1) ∧ start m ≤ L := by
    have ex : ∃ m, L < start (m+1) := ⟨L,by have := le_start (L+1); omega⟩
    refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h]; simp [start, word]
    · have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
      rw [Nat.sub_add_cancel h] at this
      omega
  obtain ⟨d,l,h1,h2⟩ := len_bounds (Nat.succ_pos m)
  have big : D+k+2 ≤ d := by
    by_contra! hlt
    have : m+1 ≤ 10^(D+k+2) := h2.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have := start_mono this
    omega
  obtain ⟨d',rfl⟩ : ∃ d', d = d'+1 := ⟨d-1,by omega⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le m2
  rw [start_succ] at m1
  have er := error (r := r) (by omega) hB h1 h2 (by change len (m+1) = _ at l; omega) (by omega)
  have low : 9*((d':ℝ)+1)*10^d' ≤ start m := by exact_mod_cast manyPlaces h1
  have Lp : (0:ℝ) < ((start m+r:ℕ):ℝ) := by
    push_cast
    have : (0:ℝ) < 9*((d':ℝ)+1)*10^d' := by positivity
    have : (0:ℝ) ≤ r := by positivity
    linarith
  have e : (((range (start m+r)).filter fun p => ∀ j < k, xi (p+j) = B j).card : ℝ) -
      1/10^k*((start m+r:ℕ):ℝ) = ∑ p ∈ range (start m+r), (at' k B p - 1/10^k) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm (1/10^k : ℝ), ← sum_boole]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    unfold at' At
    congr
  rw [Real.dist_eq, div_sub' Lp.ne', mul_comm _ (1/10^k : ℝ), abs_div, abs_of_pos Lp, e,
    div_lt_iff₀ Lp]
  refine er.trans_lt ?_
  have dD : (D:ℝ) ≤ d'+1 := by exact_mod_cast (show D ≤ d'+1 by omega)
  have T : (0:ℝ) < 10^d' := by positivity
  calc C k*10^(d'+1+1) = 100*C k*10^d' := by rw [pow_succ, pow_succ]; ring
    _ < D*(9*ε)*10^d' := by gcongr
    _ ≤ (d'+1)*(9*ε)*10^d' := by gcongr
    _ = ε*(9*((d':ℝ)+1)*10^d') := by ring
    _ ≤ ε*((start m+r:ℕ):ℝ) := by
        gcongr
        push_cast
        linarith [show (0:ℝ) ≤ r by positivity]

end Block
end Arche.Lessons.Equidistribution.Champernowne
