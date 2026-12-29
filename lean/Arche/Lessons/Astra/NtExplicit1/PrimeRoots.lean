import Mathlib
import Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.PrimeRoots
noncomputable section

open Real Finset Filter Topology
open ArithmeticFunction (moebius vonMangoldt)

def pi0 (x : ℝ) : ℝ := ∑ n ∈ Icc 2 ⌊x⌋₊,
  if n.Prime then (if (n:ℝ) = x then (1:ℝ)/2 else 1) else 0

def bigPi (x : ℝ) : ℝ := ∑' k : ℕ, pi0 (x ^ (1 / (k:ℝ))) / k

def cut (x : ℝ) := ⌊log x / log 2⌋₊
def root (x : ℝ) (k : ℕ) := x ^ (1 / (k:ℝ))

variable {x : ℝ} {m k : ℕ}

lemma pi0_eq (x : ℝ) : pi0 x =
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, if (p:ℝ) = x then (1:ℝ)/2 else 1 := by
  rw [pi0,← sum_filter,Nat.primesLE_eq_filter_Ioc_one]
  congr 2

lemma pi0_zero (h : x < 2) : pi0 x = 0 := by
  have hn : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr (by norm_num; exact h)
  simp [pi0,Icc_eq_empty_of_lt hn]

lemma le_cut (hx : 0 < x) (hk : k ≠ 0) : k ≤ cut x ↔ 2 ≤ root x k := by
  have hp : (0:ℝ) < k := by positivity
  have hr : 0 < root x k := Real.rpow_pos_of_pos hx _
  rw [cut,Nat.le_floor_iff' hk, le_div_iff₀ (log_pos one_lt_two),
    ← Real.log_le_log_iff (by norm_num) hr,root,Real.log_rpow hx,one_div, inv_mul_eq_div,
    le_div_iff₀ hp,mul_comm]

lemma nested (hx : 0 ≤ x) (m k : ℕ) : root (root x m) k = root x (m*k) := by
  unfold root
  rw [← Real.rpow_mul hx,Nat.cast_mul]
  congr 1
  simp [one_div,mul_comm]

lemma root_pow (hx : 0 ≤ x) (hk : k ≠ 0) : (root x k)^k = x := by
  rw [root,one_div,Real.rpow_inv_natCast_pow hx hk]

lemma finite_sum (hx : 0 < x) : bigPi x = ∑ k ∈ Icc 1 (cut x), pi0 (root x k) / k := by
  unfold bigPi
  apply tsum_eq_sum
  intro k hk
  by_cases z : k = 0
  · simp [z]
  have lt : root x k < 2 := lt_of_not_ge fun h => hk
    (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr z,(le_cut hx z).mpr h⟩)
  change pi0 (root x k) / k = _
  rw [pi0_zero lt,zero_div]

lemma bigPi_zero (hx : 0 < x) (h : x < 2) : bigPi x = 0 := by
  have hc : cut x < 1 := lt_of_not_ge fun a => by
    have := (le_cut hx one_ne_zero).mp a
    simp [root] at this
    exact h.not_ge this
  rw [finite_sum hx,Icc_eq_empty_of_lt hc,sum_empty]

/-- Group the prime powers by exponent, preserving the half-weight
at the endpoint under each root. -/
theorem bridge (hx : 2 ≤ x) :
    bigPi x = ∑ n ∈ Icc 2 ⌊x⌋₊,
      (if (n:ℝ) = x then (1:ℝ)/2 else 1) * (vonMangoldt n / Real.log n) := by
  have x0 : 0 < x := by linarith
  let w (n : ℕ) := (if (n:ℝ) = x then (1:ℝ)/2 else 1) * (vonMangoldt n / Real.log n)
  have reduce : ∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, w n = ∑ n ∈ Icc 2 ⌊x⌋₊, w n := by
    apply sum_subset
    · intro n hn
      obtain ⟨h,hp⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨hp.one_lt, (mem_Ioc.mp h).2⟩
    · intro n hn no
      have h : ¬ IsPrimePow n := fun hp => no <| mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by linarith [(mem_Icc.mp hn).1],(mem_Icc.mp hn).2⟩,hp⟩
      simp [w,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  rw [← reduce, Chebyshev.sum_PrimePow_eq_sum_sum _ x0.le, finite_sum x0]
  refine sum_congr rfl fun k hk => ?_
  have kn : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1
  rw [pi0_eq,Nat.primesLE_eq_filter_Ioc_zero,Finset.sum_div]
  refine sum_congr rfl fun p hp => ?_
  have prime := (mem_filter.mp hp).2
  have lp : 0 < log p := log_pos (by exact_mod_cast prime.one_lt)
  have eq : (p:ℝ) = root x k ↔ ((p^k:ℕ):ℝ) = x := by
    rw [Nat.cast_pow]
    constructor
    · intro h
      rw [h,root_pow x0.le kn]
    · intro h
      rw [← h,root,one_div,Real.pow_rpow_inv_natCast (by positivity) kn]
  unfold w
  rw [if_congr eq rfl rfl, ArithmeticFunction.vonMangoldt_apply_pow kn,
    ArithmeticFunction.vonMangoldt_apply_prime prime,Nat.cast_pow,Real.log_pow]
  field_simp

lemma cutoff_mul (hx : 0 < x) (hm : 0 < m) (hk : 0 < k) :
    k ≤ cut (root x m) ↔ m*k ≤ cut x := by
  rw [le_cut (show 0 < root x m from Real.rpow_pos_of_pos hx _) hk.ne',le_cut hx (mul_pos hm hk).ne', nested hx.le]

lemma row (hx : 0 < x) (hm : 0 < m) :
    (moebius m : ℝ) / m * bigPi (root x m) =
      ∑ n ∈ Icc 1 (cut x) with m ∣ n, (moebius m : ℝ) * (pi0 (root x n) / n) := by
  rw [finite_sum (show 0 < root x m from Real.rpow_pos_of_pos hx _),Finset.mul_sum]
  refine sum_bij (i := fun k _ => m*k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mul_pos hm hl,(cutoff_mul hx hm hl).mp hu⟩,dvd_mul_right m k⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hm he
  · intro n hn
    obtain ⟨h,⟨k,rfl⟩⟩ := mem_filter.mp hn
    have hk : 0 < k := Nat.pos_of_mul_pos_left (mem_Icc.mp h).1
    exact ⟨k,mem_Icc.mpr ⟨hk,(cutoff_mul hx hm hk).mpr (mem_Icc.mp h).2⟩,rfl⟩
  · intro k _
    rw [nested hx.le,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv]
    ring

lemma divisors_sum (n : ℕ) :
    (∑ m ∈ n.divisors, (moebius m : ℝ)) = if n = 1 then 1 else 0 := by
  simp_rw [← ArithmeticFunction.intCoe_apply, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Step 4. The row indexed by m becomes the terms n divisible by m.
Interchanging the two finite sums leaves only n = 1. -/
theorem inversion (hx : 2 ≤ x) :
    pi0 x = ∑' m : ℕ, (moebius m : ℝ) / m * bigPi (x ^ (1 / (m:ℝ))) := by
  have x0 : 0 < x := by linarith
  have one : 1 ∈ Icc 1 (cut x) := mem_Icc.mpr ⟨le_rfl,
    (le_cut x0 one_ne_zero).mpr (by simpa [root] using hx)⟩
  rw [tsum_eq_sum (s := Icc 1 (cut x))]
  · have rows (m : ℕ) (hm : m ∈ Icc 1 (cut x)) :
        (moebius m : ℝ) / m * bigPi (root x m) =
        ∑ n ∈ Icc 1 (cut x), if m ∣ n then (moebius m : ℝ) * (pi0 (root x n) / n) else 0 := by
      rw [row x0 (mem_Icc.mp hm).1,sum_filter]
    refine Eq.trans ?_ (sum_congr rfl rows).symm
    rw [sum_comm]
    have col (n : ℕ) (hn : n ∈ Icc 1 (cut x)) :
        (∑ m ∈ Icc 1 (cut x), if m ∣ n then (moebius m : ℝ) * (pi0 (root x n) / n) else 0) =
          (if n = 1 then 1 else 0) * (pi0 (root x n) / n) := by
      have n0 : 0 < n := (mem_Icc.mp hn).1
      have eq : (Icc 1 (cut x)).filter (· ∣ n) = n.divisors := by
        ext m
        rw [mem_filter,mem_Icc,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,n0.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 n0,
          (Nat.le_of_dvd n0 h.1).trans (mem_Icc.mp hn).2⟩,h.1⟩⟩
      rw [← sum_filter,eq,← Finset.sum_mul,divisors_sum]
    rw [sum_congr rfl col,sum_eq_single_of_mem 1 one (by intro n _ h; simp [h])]
    simp [root]
  · intro m hm
    by_cases h : m = 0
    · simp [h]
    have small : root x m < 2 := lt_of_not_ge fun a => hm
      (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h,(le_cut x0 h).mpr a⟩)
    rw [bigPi_zero (Real.rpow_pos_of_pos x0 _) small,mul_zero]

lemma inversion_support (hx : 2 ≤ x) (m : ℕ)
    (nonzero : (moebius m : ℝ) / m * bigPi (x ^ (1 / (m:ℝ))) ≠ 0) :
    2 ≤ x ^ (1 / (m:ℝ)) ∧ m ∈ Icc 1 (cut x) := by
  have x0 : 0 < x := by linarith
  have nz : m ≠ 0 := by rintro rfl; simp at nonzero
  have h : 2 ≤ x ^ (1 / (m:ℝ)) := by
    by_contra! h
    exact nonzero (by rw [bigPi_zero (Real.rpow_pos_of_pos x0 _) h,mul_zero])
  exact ⟨h,mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr nz,(le_cut x0 nz).mpr h⟩⟩

lemma pi0_nonneg (x : ℝ) : 0 ≤ pi0 x := by
  rw [pi0_eq]
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma pi0_bounds (x : ℝ) :
    (⌊x⌋₊.primeCounting : ℝ) - 1 ≤ pi0 x ∧ pi0 x ≤ ⌊x⌋₊.primeCounting := by
  let s := Nat.primesLE ⌊x⌋₊
  let w (n : ℕ) := if (n:ℝ) = x then (1:ℝ)/2 else 1
  have count : (⌊x⌋₊.primeCounting : ℝ) = ∑ _n ∈ s, (1:ℝ) := by
    simp [s,Nat.primesLE_card_eq_primeCounting]
  rw [pi0_eq,count]
  change (∑ _n ∈ s, (1:ℝ)) - 1 ≤ ∑ n ∈ s, w n ∧ _
  constructor
  · have h : (∑ n ∈ s, ((1:ℝ)-w n)) ≤ 1 := by
      calc
        _ ≤ ∑ n ∈ s, if n = ⌊x⌋₊ then (1:ℝ) else 0 := by
          refine sum_le_sum fun n _ => ?_
          unfold w
          by_cases eq : (n:ℝ) = x
          · rw [ite_eq_left eq,← eq,Nat.floor_natCast,ite_eq_left rfl]; norm_num
          · rw [ite_eq_right eq,sub_self]; split <;> norm_num
        _ ≤ 1 := by rw [sum_ite_eq']; split <;> norm_num
    rw [sum_sub_distrib] at h
    linarith
  · exact sum_le_sum fun _ _ => by split <;> norm_num

lemma pi0_le (hx : 0 ≤ x) : pi0 x ≤ x := by
  refine (pi0_bounds x).2.trans (le_trans ?_ (Nat.floor_le hx))
  rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Ioc_zero]
  exact_mod_cast (show ((Ioc 0 ⌊x⌋₊).filter Nat.Prime).card ≤ ⌊x⌋₊ by
    simpa using card_filter_le (Ioc 0 ⌊x⌋₊) Nat.Prime)

theorem pnt : Tendsto (fun x => pi0 x * log x / x) atTop (𝓝 1) := by
  have main := Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem.primeNumberTheorem.1
  have small : Tendsto (fun x => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have low := main.sub small
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low main ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    rw [← sub_div,← sub_one_mul (⌊x⌋₊.primeCounting : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pi0_bounds x).1
      (log_pos hx).le) (by linarith)
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pi0_bounds x).2
      (log_pos hx).le) (by linarith)

def tail (x : ℝ) := ∑ k ∈ Ioc 2 (cut x), pi0 (root x k) / k

lemma decomp (hx : 4 ≤ x) :
    bigPi x - pi0 x = pi0 (√x) / 2 + tail x := by
  have pos : 0 < x := by linarith
  have h2 : 2 ≤ cut x := by
    rw [cut,Nat.le_floor_iff' (by norm_num),le_div_iff₀ (log_pos one_lt_two),← Real.log_pow]
    exact Real.log_le_log (by positivity) (by norm_num; exact hx)
  rw [finite_sum pos, ← add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ cut x)]
  have eq : Ioc 1 (cut x) = Icc 2 (cut x) := rfl
  rw [eq,← add_sum_Ioc_eq_sum_Icc h2]
  simp [root,tail,Real.sqrt_eq_rpow]

lemma tail_estimate (hx : 1 ≤ x) : 0 ≤ tail x ∧ tail x ≤ log x / log 2 * x ^ (1/3 : ℝ) := by
  have x0 : 0 ≤ x := by linarith
  constructor
  · exact sum_nonneg fun _ _ => div_nonneg (pi0_nonneg _) (by positivity)
  calc
    _ ≤ ∑ _k ∈ Ioc 2 (cut x), x ^ (1/3 : ℝ) := by
      refine sum_le_sum fun k hk => ?_
      have hk3 : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k from (mem_Ioc.mp hk).1)
      refine le_trans (div_le_self (pi0_nonneg _) (by linarith : 1 ≤ (k:ℝ))) ?_
      exact (pi0_le (Real.rpow_nonneg x0 _)).trans
        (Real.rpow_le_rpow_of_exponent_le hx (one_div_le_one_div_of_le (by norm_num) hk3))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _))
        (Nat.floor_le (div_nonneg (log_nonneg hx) (log_pos one_lt_two).le))

lemma tail_small : Tendsto (fun x => tail x * log x / √x) atTop (𝓝 0) := by
  have sm : Tendsto (fun x : ℝ => (log x ^ (2:ℝ) / x ^ (1/6:ℝ)) / log 2) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_rpow_atTop 2 (show 0 < (1/6:ℝ) by norm_num)).tendsto_div_nhds_zero.div_const (log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sm ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx using
      div_nonneg (mul_nonneg (tail_estimate hx).1 (log_nonneg hx)) (sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have xp : 0 < x := by linarith
    calc
      _ ≤ log x / log 2 * x ^ (1/3:ℝ) * log x / √x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (tail_estimate hx).2 (log_nonneg hx)) (sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 1/3 + 1/6 by norm_num,
          Real.rpow_add xp,Real.rpow_two]
        have := log_pos one_lt_two
        field_simp

/-- Step 5. The square term gives the entire limiting contribution;
the exponents three and higher contribute zero in the limit. -/
theorem drift : Tendsto (fun x => (bigPi x - pi0 x) * log x / √x) atTop (𝓝 1) := by
  have h := (pnt.comp tendsto_sqrt_atTop).add tail_small
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with x hx
  rw [Function.comp_apply,Real.log_sqrt (by linarith : 0 ≤ x),decomp hx]
  ring

end
end Arche.Lessons.Astra.NtExplicit1.PrimeRoots
