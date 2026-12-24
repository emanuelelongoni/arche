import Arche.Lessons.Inequalities.Holder
import Arche.Lessons.InequalitiesTwo.SharedA

namespace Arche.Lessons.InequalitiesTwo.HardySeries
open Real Finset Filter Topology SharedA
open Inequalities.Holder (young holder size size_pow size_nn)

variable {p q : ℝ} {a : ℕ → ℝ}

/-- The average of the first `n` terms, with the value `0` for `n = 0`. The terms `a₁, a₂, …` of the
text are `a 0, a 1, …`. -/
noncomputable def avg (a : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ range n, a i) / n

lemma avg_nonneg (a0 : ∀ n, 0 ≤ a n) (n : ℕ) : 0 ≤ avg a n :=
  div_nonneg (sum_nonneg fun i _ => a0 i) n.cast_nonneg

lemma term_eq (n : ℕ) : a n = (n+1) * avg a (n+1) - n * avg a n := by
  have e : (n:ℝ) * avg a n = ∑ i ∈ range n, a i := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · exact mul_div_cancel₀ _ (by positivity)
  have e' : ((n:ℝ)+1) * avg a (n+1) = ∑ i ∈ range (n+1), a i := by
    unfold avg; push_cast; exact mul_div_cancel₀ _ (by positivity)
  rw [e, e', sum_range_succ]; ring

/-- Step 1: one index. -/
lemma one_index (hp : 1 < p) (hq : q = p/(p-1)) (a0 : ∀ n, 0 ≤ a n) (n : ℕ) :
    avg a (n+1) ^ p - q * (avg a (n+1) ^ (p-1) * a n) ≤
      (n * avg a n ^ p - (n+1) * avg a (n+1) ^ p) / (p-1) := by
  obtain ⟨q1, h, -, -⟩ := exponents hp hq
  have P : 0 < p - 1 := by linarith
  have p0 : p ≠ 0 := by linarith
  have Q : 0 < q := by linarith
  have x0 := avg_nonneg a0 (n+1)
  have y0 := avg_nonneg a0 n
  have y := young hp q1 h y0 (rpow_nonneg x0 (p-1))
  have e1 : (avg a (n+1) ^ (p-1))^q = avg a (n+1) ^ p := by
    rw [← rpow_mul x0, hq, mul_div_cancel₀ _ P.ne']
  have e2 : avg a (n+1) ^ (p-1) * avg a (n+1) = avg a (n+1) ^ p := by
    rcases x0.eq_or_lt with z | z
    · rw [← z, mul_zero, zero_rpow p0]
    · rw [← rpow_add_one z.ne', sub_add_cancel]
  rw [e1] at y
  have qn : 0 ≤ q * n := by positivity
  have qp : q/p = 1/(p-1) := by rw [hq]; field_simp
  have qq : 1 - q = -(1/(p-1)) := by rw [hq]; field_simp; ring
  calc
    _ = (1 - q*(n+1)) * avg a (n+1) ^ p + q*n * (avg a n * avg a (n+1) ^ (p-1)) := by
      linear_combination (-(q * avg a (n+1) ^ (p-1))) * term_eq (a := a) n - q*(n+1) * e2
    _ ≤ (1 - q*(n+1)) * avg a (n+1) ^ p + q*n * (avg a n ^ p / p + avg a (n+1) ^ p / q) := by
      gcongr
    _ = (n+1) * (1-q) * avg a (n+1) ^ p + n * (q/p) * avg a n ^ p := by field_simp; ring
    _ = _ := by rw [qp, qq]; ring

/-- Step 2: the first `N` indices. -/
lemma telescope (hp : 1 < p) (hq : q = p/(p-1)) (a0 : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ range N, avg a (n+1) ^ p ≤ q * ∑ n ∈ range N, avg a (n+1) ^ (p-1) * a n := by
  have s := sum_le_sum fun n (_ : n ∈ range N) => one_index hp hq a0 n
  have t := sum_range_sub' (fun n : ℕ => (n:ℝ) * avg a n ^ p) N
  push_cast at t
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, t, zero_mul, zero_sub] at s
  have neg : -((N:ℝ) * avg a N ^ p) / (p-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg N.cast_nonneg (rpow_nonneg (avg_nonneg a0 N) _))) (by linarith)
  linarith

/-- Step 3 for the first `N` indices. -/
lemma finite_sum (hp : 1 < p) (hq : q = p/(p-1)) (a0 : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ range N, avg a (n+1) ^ p ≤ q^p * ∑ n ∈ range N, a n ^ p := by
  obtain ⟨q1, h, -, -⟩ := exponents hp hq
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  have α0 (n) := avg_nonneg a0 n
  have A0 : 0 ≤ ∑ n ∈ range N, a n ^ p := sum_nonneg fun n _ => rpow_nonneg (a0 n) _
  rcases (sum_nonneg fun n (_ : n ∈ range N) => rpow_nonneg (α0 (n+1)) p).eq_or_lt with z | S
  · rw [← z]; positivity
  have t := telescope hp hq a0 N
  have ho := holder (n := N) (a := fun i => a i) (b := fun i => avg a (i+1) ^ (p-1)) hp q1 h
    (fun i => a0 i) (fun i => rpow_nonneg (α0 _) _)
  have e (n : ℕ) : (avg a (n+1) ^ (p-1))^q = avg a (n+1) ^ p := by
    rw [← rpow_mul (α0 _), hq, mul_div_cancel₀ _ (by linarith)]
  unfold size at ho
  simp_rw [e] at ho
  rw [Fin.sum_univ_eq_sum_range (fun n => a n * avg a (n+1) ^ (p-1)),
    Fin.sum_univ_eq_sum_range (fun n => a n ^ p),
    Fin.sum_univ_eq_sum_range (fun n => avg a (n+1) ^ p)] at ho
  simp_rw [mul_comm (a _)] at ho
  set T := ∑ n ∈ range N, avg a (n+1) ^ p
  set A := ∑ n ∈ range N, a n ^ p
  have r : T ≤ q * A^(1/p) * T^(1/q) := by
    refine t.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ho Q.le
  have sp : T = T^(1/p) * T^(1/q) := by rw [← rpow_add S, h, rpow_one]
  have r' : T^(1/p) ≤ q * A^(1/p) := by
    refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos S (1/q))
    rwa [← sp]
  have f := rpow_le_rpow (rpow_nonneg S.le _) r' P.le
  rwa [mul_rpow Q.le (rpow_nonneg A0 _), one_div, rpow_inv_rpow S.le P.ne',
    rpow_inv_rpow A0 P.ne'] at f

/-- ana.inequalities-two.hardy-series.proof, part (a). -/
theorem hardy_series (hp : 1 < p) (a0 : ∀ n, 0 ≤ a n) (hs : Summable fun n => a n ^ p) :
    Summable (fun n => avg a (n+1) ^ p) ∧
    ∑' n, avg a (n+1) ^ p ≤ (p/(p-1))^p * ∑' n, a n ^ p := by
  have c : 0 ≤ (p/(p-1))^p := rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have b (N : ℕ) : ∑ n ∈ range N, avg a (n+1) ^ p ≤ (p/(p-1))^p * ∑' n, a n ^ p :=
    (finite_sum hp rfl a0 N).trans (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ fun n _ => rpow_nonneg (a0 n) _) c)
  have n0 (n) := rpow_nonneg (avg_nonneg a0 (n+1)) p
  exact ⟨summable_of_sum_range_le n0 b, Real.tsum_le_of_sum_range_le n0 b⟩

/-- The finite sequence of step 4, `n^{-1/p}` for `1 ≤ n ≤ N`. -/
noncomputable def cut (p : ℝ) (N n : ℕ) : ℝ := if n < N then ((n:ℝ)+1)^(-(1/p)) else 0

lemma cut_nonneg (p : ℝ) (N n : ℕ) : 0 ≤ cut p N n := by unfold cut; split_ifs <;> positivity

/-- The harmonic numbers. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ range n, 1/((i:ℝ)+1)

lemma cut_pow (hp : 1 < p) (N : ℕ) :
    (∀ n ∉ range N, cut p N n ^ p = 0) ∧ ∑' n, cut p N n ^ p = H N := by
  have P : p ≠ 0 := by linarith
  have z : ∀ n ∉ range N, cut p N n ^ p = 0 := by
    intro n hn
    rw [cut, ite_eq_right (by simpa using hn), zero_rpow P]
  refine ⟨z, ?_⟩
  rw [tsum_eq_sum z]
  refine sum_congr rfl fun n hn => ?_
  rw [cut, ite_eq_left (mem_range.mp hn), ← rpow_mul (by positivity), neg_mul,
    one_div_mul_cancel P, rpow_neg_one, one_div]

/-- The lower bound for the averages, by comparison with an integral. -/
lemma cut_average (hp : 1 < p) (hq : q = p/(p-1)) {N n : ℕ} (hn : n < N) :
    q * ((n:ℝ)+1)^(-(1/p)) * (1 - ((n:ℝ)+1)^(-(1/q))) ≤ avg (cut p N) (n+1) := by
  obtain ⟨q1, h, -, -⟩ := exponents hp hq
  have Q : 0 < q := by linarith
  have k : 0 < 1/q := one_div_pos.mpr Q
  have p0 : 0 < 1/p := one_div_pos.mpr (by linarith)
  have hx : (0:ℝ) < n+1 := by positivity
  have anti : AntitoneOn (fun x : ℝ => x^(-(1/p))) (Set.Icc 1 (1+n)) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (one_pos.trans_le hx.1) hxy (by linarith)
  have i := anti.integral_le_sum
  rw [integral_rpow (Or.inl (by linarith)), show -(1/p) + 1 = 1/q by linarith, one_rpow] at i
  have s : ∑ i ∈ range n, (1 + (i:ℝ))^(-(1/p)) ≤ ∑ i ∈ range (n+1), cut p N i := by
    rw [sum_range_succ]
    refine le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun i hi => ?_)) (cut_nonneg p N n)
    rw [cut, ite_eq_left ((mem_range.mp hi).trans hn), add_comm]
  unfold avg
  push_cast
  rw [le_div_iff₀ hx]
  refine le_trans (le_of_eq ?_) (i.trans s)
  rw [add_comm (1:ℝ), div_div_eq_mul_div, div_one, mul_sub (q * _), mul_assoc q, mul_assoc q,
    ← rpow_add hx, show -(1/p) + -(1/q) = -1 by linarith,
    show -(1/p) = 1/q - 1 by linarith, rpow_sub_one hx.ne', rpow_neg_one]
  field_simp

/-- The inequality of step 4 for one pair `K < N`. -/
lemma cut_bound {K N : ℕ} {C : ℝ} (hp : 1 < p) (hq : q = p/(p-1)) (hK : 1 < K) (hN : K < N)
    (hC : ∑' n, avg (cut p N) (n+1) ^ p ≤ C * ∑' n, cut p N n ^ p) :
    q^p * (1 - (K:ℝ)^(-(1/q)))^p * (H N - H K) ≤ C * H N := by
  obtain ⟨q1, h, -, -⟩ := exponents hp hq
  have P : 0 < p := by linarith
  have Q : 0 < q := by linarith
  have k : 0 < 1/q := one_div_pos.mpr Q
  have K1 : (1:ℝ) < K := by exact_mod_cast hK
  have K0 : (0:ℝ) < K := by linarith
  obtain ⟨z, v⟩ := cut_pow hp N
  have sm := (hardy_series hp (cut_nonneg p N) (summable_of_ne_finset_zero z)).1
  rw [v] at hC
  refine le_trans ?_ hC
  refine le_trans ?_ (sm.sum_le_tsum (Ico K N)
    fun n _ => rpow_nonneg (avg_nonneg (cut_nonneg p N) _) _)
  rw [H, H, ← sum_Ico_eq_sub _ hN.le, mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨n1, n2⟩ := mem_Ico.mp hn
  have x0 : (0:ℝ) < n+1 := by positivity
  have n1' : (K:ℝ) ≤ n := by exact_mod_cast n1
  have small : (K:ℝ)^(-(1/q)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos K1.le (by linarith)
  have mono : ((n:ℝ)+1)^(-(1/q)) ≤ (K:ℝ)^(-(1/q)) :=
    rpow_le_rpow_of_nonpos K0 (by linarith) (by linarith)
  have e : q^p * (1 - (K:ℝ)^(-(1/q)))^p * (1/((n:ℝ)+1)) =
      (q * ((n:ℝ)+1)^(-(1/p)) * (1 - (K:ℝ)^(-(1/q))))^p := by
    rw [mul_rpow (by positivity) (by linarith), mul_rpow Q.le (rpow_nonneg x0.le _),
      ← rpow_mul x0.le, neg_mul, one_div_mul_cancel P.ne', rpow_neg_one]
    ring
  rw [e]
  refine rpow_le_rpow (mul_nonneg (by positivity) (by linarith)) ?_ P.le
  refine le_trans ?_ (cut_average hp hq n2)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- ana.inequalities-two.hardy-series.proof, part (b): the constant is the best possible, already for
sequences with finitely many terms different from `0`. -/
theorem hardy_series_constant (hp : 1 < p) {C : ℝ}
    (hC : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → {n | a n ≠ 0}.Finite →
      ∑' n, avg a (n+1) ^ p ≤ C * ∑' n, a n ^ p) :
    (p/(p-1))^p ≤ C := by
  refine two_limits (L := H) tendsto_sum_range_one_div_nat_succ_atTop hp rfl H fun K hK => ?_
  filter_upwards [eventually_gt_atTop K] with N hN
  refine cut_bound hp rfl hK hN (hC _ (cut_nonneg p N) ((range N).finite_toSet.subset ?_))
  intro n hn
  by_contra k
  exact hn (ite_eq_right (by simpa using k))

/-- ana.inequalities-two.hardy-series.proof, both parts. -/
theorem hardy_series_parts (hp : 1 < p) :
    (∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (Summable fun n => a n ^ p) →
      Summable (fun n => avg a (n+1) ^ p) ∧
      ∑' n, avg a (n+1) ^ p ≤ (p/(p-1))^p * ∑' n, a n ^ p) ∧
    ∀ C : ℝ, (∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → {n | a n ≠ 0}.Finite →
      ∑' n, avg a (n+1) ^ p ≤ C * ∑' n, a n ^ p) → (p/(p-1))^p ≤ C :=
  ⟨fun _ => hardy_series hp, fun _ => hardy_series_constant hp⟩

end Arche.Lessons.InequalitiesTwo.HardySeries
