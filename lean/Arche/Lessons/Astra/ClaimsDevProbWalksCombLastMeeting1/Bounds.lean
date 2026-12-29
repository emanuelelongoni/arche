import Mathlib
import Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Digits

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Bounds
noncomputable section

open Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1 Shared Digits
open Finset

/-- Site zero here is the first live site. At a downward step from
there, retain the fraction x. These are unnormalised probabilities. -/
def row (x : ℝ) (j : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = j then 1 else 0
  | n+1, i => (row x j n (i+1) +
      if i = 0 then x * row x j n 0 else row x j n (i-1)) / 2

def amount (x : ℝ) (j n : ℕ) (d : ℕ → ℕ) :=
  ∑ m ∈ range n, ∑ i ∈ range (j+n), (row x j m i)^2 / d i

variable {x : ℝ} {j n i r l : ℕ}

lemma nonneg (a : 0 ≤ x) (j n i : ℕ) : 0 ≤ row x j n i := by
  induction n generalizing i with
  | zero => rw [row]; split <;> norm_num
  | succ n ih =>
    rw [row]
    exact div_nonneg (add_nonneg (ih _) (by split; exact mul_nonneg a (ih _); exact ih _))
      (by norm_num)

lemma range_row (h : j+n < i) (x : ℝ) : row x j n i = 0 := by
  induction n generalizing i with
  | zero => simp [row,show i ≠ j by omega]
  | succ n ih =>
    rw [row,ite_eq_right (by omega : i ≠ 0),ih (i := i+1) (by omega),ih (by omega)]
    norm_num

lemma mass (a : 0 ≤ x) (b : x ≤ 1) (j n l : ℕ) :
    ∑ i ∈ range l, row x j n i ≤ 1 := by
  induction n generalizing l with
  | zero => simp [row]; split <;> norm_num
  | succ n ih =>
    cases l with
    | zero => norm_num
    | succ l =>
      have u := ih (l+2)
      rw [sum_range_succ'] at u
      have v := ih l
      have w := mul_le_of_le_one_left (nonneg a j n 0) b
      simp only [row,← sum_div,sum_add_distrib]
      rw [sum_range_succ' (fun i => if i = 0 then x * row x j n 0 else row x j n (i-1))]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true]
      linarith

def param (r : ℕ) := (r:ℝ) / Q
lemma param_nn (r : ℕ) : 0 ≤ param r := by unfold param; positivity
lemma param_le (a : r ≤ Q) : param r ≤ 1 := by
  unfold param
  rw [div_le_one (by norm_num [Q])]
  exact_mod_cast a

lemma floor_bounds (m : ℕ) {d : ℕ} (a : 0 < d) :
    (↑(m / d) : ℝ) ≤ (m:ℝ)/d ∧ (m:ℝ)/d ≤ ↑(m/d) + 1 := by
  have t : m ≤ (m/d+1)*d := by
    have := Nat.mod_add_div m d
    rw [Nat.add_mul,one_mul,mul_comm (m/d)]
    have := Nat.mod_lt m a
    omega
  have dpos : (0:ℝ) < d := by exact_mod_cast a
  exact ⟨(le_div_iff₀ dpos).mpr (by exact_mod_cast Nat.div_mul_le_self m d),
    (div_le_iff₀ dpos).mpr (by exact_mod_cast t)⟩

/-- A single division by 2Q at the left endpoint. Taking the two
integer quotients in succession rounds down just once. -/
lemma round_left (b c r : ℕ) :
    let k := (b + c*r/Q)/2
    (k:ℝ) ≤ ((b:ℝ)+param r*c)/2 ∧ ((b:ℝ)+param r*c)/2 ≤ (k:ℝ)+1 := by
  have e : (b + c*r/Q)/2 = (b*Q+c*r)/(Q*2) := by
    rw [← Nat.div_div_eq_div_mul,mul_comm b,Nat.mul_add_div (by decide : 0 < Q)]
  dsimp only
  rw [e]
  have z := floor_bounds (b*Q+c*r) (d := Q*2) (by decide)
  have f : (((b*Q+c*r:ℕ):ℝ) / ((Q*2:ℕ):ℝ)) = ((b:ℝ)+param r*c)/2 := by
    unfold param
    push_cast
    have : (Q:ℝ) ≠ 0 := by norm_num [Q]
    field_simp
  rwa [f] at z

def A (l r j n i : ℕ) : ℝ := digit (state l r j n) i

/-- The extra site is zero at every step covered by the guard. Hence at
the site's outer neighbour even the discarded update is exactly zero. -/
lemma local_bounds (a : r ≤ Q) (h : j < l) (t : n ≤ 10001)
    (b : table l r j n >>> ((l-1)*80) = 0) {m : ℕ} (hm : m < n) (i : ℕ) :
    let avg := (A l r j m (i+1) +
      if i = 0 then param r * A l r j m 0 else A l r j m (i-1)) / 2
    A l r j (m+1) i ≤ avg ∧ avg ≤ A l r j (m+1) i + 1 := by
  have g := state_good a h m
  have e : state l r j (m+1) = Shared.next l r (state l r j m) :=
    Function.iterate_succ_apply' _ _ _
  dsimp only [A]
  rw [e,step a g]
  split
  · rcases eq_or_ne i 0 with rfl | ne
    · simp only [incoming,ite_true]
      exact round_left _ _ _
    simp only [incoming,ite_eq_right ne]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      floor_bounds (digit (state l r j m) (i+1) + digit (state l r j m) (i-1))
        (d := 2) (by decide)
  · rename_i hi
    have prev : digit (state l r j m) (i-1) = 0 := by
      by_cases eq : i = l
      · subst i; exact guard a h t b hm
      exact (g _).2 (by omega)
    rw [ite_eq_right (show i ≠ 0 by omega),prev,(g (i+1)).2 (by omega)]
    norm_num

/-- The transition is a contraction in the sup norm, including at the
partially absorbing endpoint. Each step costs at most one unit per site. -/
lemma uniform (a : r ≤ Q) (h : j < l) (t : n ≤ 10001)
    (b : table l r j n >>> ((l-1)*80) = 0) {m : ℕ} (hm : m < n) (i : ℕ) :
    A l r j m i ≤ (unit:ℝ) * row (param r) j m i ∧
    (unit:ℝ) * row (param r) j m i ≤ A l r j m i + m := by
  induction m generalizing i with
  | zero =>
    simp only [A, state, Function.iterate_zero_apply, single, row, Nat.cast_zero, add_zero]
    split <;> simp
  | succ m ih =>
    obtain ⟨x,y⟩ := local_bounds a h t b (by omega : m < n) i
    have e := ih (by omega) (i+1)
    rw [row,Nat.cast_succ]
    by_cases hz : i = 0
    · simp only [hz,ite_true] at x y e ⊢
      have z := ih (by omega) 0
      have u := mul_le_mul_of_nonneg_left z.1 (param_nn r)
      have v := mul_le_mul_of_nonneg_left z.2 (param_nn r)
      have w := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) m) (param_le a)
      constructor <;> linarith only [x,y,e,u,v,w]
    · simp only [ite_eq_right hz] at x y ⊢
      have z := ih (by omega) (i-1)
      constructor <;> linarith only [x,y,e,z]

def ε : ℝ := 38/1000000000

lemma approx_bounds (k : ℕ) {y : ℝ} (a : (k:ℝ) ≤ unit * y)
    (b : (unit:ℝ) * y ≤ k + 10000) (hy : 0 ≤ y) :
    |(approx k : ℝ) / scale - y^2| ≤ ε * y := by
  have f := floor_bounds k (d := 16384) (by decide)
  have f1 := mul_le_mul_of_nonneg_left f.1 (Nat.cast_nonneg (α := ℝ) k)
  have f2 := mul_le_mul_of_nonneg_left f.2 (Nat.cast_nonneg (α := ℝ) k)
  simp only [approx,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [abs_le]
  norm_num [unit,scale,ε] at a b f1 f2 ⊢
  have z : ((k:ℝ) - 549755813888*y)^2 ≥ 0 := sq_nonneg _
  have g : (k:ℝ)^2 ≤ (549755813888*y)^2 := by gcongr
  constructor
  · linarith only [hy,f2,z,mul_le_mul_of_nonneg_right b hy]
  · linarith only [hy,f1,g,a]

lemma weighted {y z u : ℝ} (g : |y-z| ≤ u) {d : ℕ} (p : 0 < d) :
    |y / d - z / d| ≤ u := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast p
  rw [← sub_div,abs_div,abs_of_pos (by linarith : (0:ℝ) < d)]
  exact (div_le_self (abs_nonneg _) hd).trans g

def proxy (l r j m i : ℕ) (d : ℕ → ℕ) :=
  (approx (digit (state l r j m) i) : ℝ) / scale / d i

lemma per_time (a : r ≤ Q) (h : j < l) (t : n ≤ 10001)
    (b : table l r j n >>> ((l-1)*80) = 0) {m : ℕ} (hm : m < n)
    (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (K : ℕ) :
    |∑ i ∈ range K, proxy l r j m i d -
      ∑ i ∈ range K, (row (param r) j m i)^2 / d i| ≤ ε := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range K, ε * row (param r) j m i := by
      apply sum_le_sum
      intro i _
      have e := uniform a h t b hm i
      have lim : (m:ℝ) ≤ 10000 := by exact_mod_cast (show m ≤ 10000 by omega)
      exact weighted (approx_bounds _ e.1 (e.2.trans (add_le_add_right lim _))
        (nonneg (param_nn r) j m i)) (hd i)
    _ ≤ ε := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by norm_num [ε]) (mass (param_nn _) (param_le a) _ _ _)

def value (m : ℕ) : ℝ := (m:ℝ) / scale

lemma true_sum (x : ℝ) (j n : ℕ) (d : ℕ → ℕ) {K : ℕ} (e : j+n ≤ K) :
    amount x j n d = ∑ m ∈ range n, ∑ i ∈ range K, row x j m i ^ 2 / d i := by
  apply sum_congr rfl
  intro m hm
  refine sum_subset (range_mono e) fun i _ hi => ?_
  simp only [mem_range] at hm hi
  simp [range_row (j := j) (n := m) (i := i) (by omega) x]

lemma proxy_sum (a : r ≤ Q) (h : j < l) (t : n ≤ 10001) (d : ℕ → ℕ)
    {K : ℕ} (e : l ≤ K) :
    (∑ m ∈ range n, ∑ i ∈ range K, proxy l r j m i d) =
      ∑ i ∈ range l, (digit (table l r j n) i : ℝ) / d i / scale := by
  rw [sum_comm]
  refine Eq.trans (sum_subset (range_mono e) (f := fun i =>
    ∑ m ∈ range n, proxy l r j m i d) ?_).symm ?_
  · intro i _ hi
    apply sum_eq_zero
    intro m _
    have il : l ≤ i := le_of_not_gt (by simpa using hi)
    simp [proxy,(state_good a h m i).2 il,approx]
  apply sum_congr rfl
  intro i _
  rw [table_digit a h t, Nat.cast_sum]
  simp only [proxy,← sum_div]
  ring

lemma estimate (a : r ≤ Q) (h : j < l) (t : n ≤ 10001) (u : l ≤ 600)
    (b : table l r j n >>> ((l-1)*80) = 0)
    (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) :
    |value (bill (table l r j n) d l) - amount (param r) j n d| ≤ 0.0004 := by
  let K := l+j+n
  let s := table l r j n
  let mid := ∑ m ∈ range n, ∑ i ∈ range K, proxy l r j m i d
  have E : |mid - amount (param r) j n d| ≤ n * ε := by
    unfold mid
    rw [true_sum _ _ _ _ (K := K) (by unfold K; omega),← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := range n)
      (fun m hm => per_time a h t b (mem_range.mp hm) d hd K))
  have D : |value (bill s d l) - mid| ≤ l * (1 / (scale:ℝ)) := by
    unfold mid value
    rw [proxy_sum a h t d (by unfold K; omega),bill_sum, Nat.cast_sum,sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have f (i : ℕ) :
        |(↑(digit s i / d i):ℝ) / scale - (digit s i:ℝ)/d i/scale| ≤ 1/(scale:ℝ) := by
      have g := floor_bounds (digit s i) (hd i)
      rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) scale)]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [abs_le]
      constructor <;> linarith
    simpa using sum_le_sum (s := range l) (fun i _ => f i)
  apply (abs_sub_le _ mid _).trans
  apply (add_le_add D E).trans
  have tt : (n:ℝ) ≤ 10001 := by exact_mod_cast t
  have uu : (l:ℝ) ≤ 600 := by exact_mod_cast u
  norm_num [scale,ε]
  linarith

lemma read (a : r ≤ Q) (h : j < l) (t : n ≤ 10001) (u : l ≤ 600)
    {d e : ℕ → ℕ} (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    {M W : ℕ} (check : readout l (table l r j n) d e = (0,M,W)) :
    |value M - amount (param r) j n d| ≤ 0.0004 ∧
    |value W - amount (param r) j n e| ≤ 0.0004 := by
  simp only [readout,Prod.mk.injEq] at check
  rw [← check.2.1,← check.2.2]
  exact ⟨estimate a h t u check.1 _ hd,estimate a h t u check.1 _ he⟩

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Bounds
