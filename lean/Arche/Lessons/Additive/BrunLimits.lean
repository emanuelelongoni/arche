import Mathlib
import Arche.Lessons.Additive.BrunSieve
import Arche.Lessons.AnalyticPrimes.Mertens

namespace Arche.Lessons.Additive.BrunLimits
open Finset Real Filter Topology BrunSieve
open Arche.Lessons.AnalyticPrimes.Mertens (primes S P)

lemma mem_primes {y : ℝ} {p : ℕ} (hy : 0 ≤ y) : p ∈ primes y ↔ p.Prime ∧ (p:ℝ) ≤ y := by
  simp [primes, Nat.le_floor_iff hy, and_comm]

/-- `T = ∑_{p ≤ y} ρ(p)/p`. -/
noncomputable def T (y : ℝ) := ∑ p ∈ primes y, (rho p : ℝ)/p

private lemma two_mem {y : ℝ} (hy : 2 ≤ y) : 2 ∈ primes y :=
  (mem_primes (by linarith)).mpr ⟨Nat.prime_two, by exact_mod_cast hy⟩

private lemma T_eq {y : ℝ} (hy : 2 ≤ y) : T y = 2 * S y - 1/2 := by
  unfold T S
  rw [← add_sum_erase _ _ (two_mem hy), ← add_sum_erase _ (fun p : ℕ => 1/(p:ℝ)) (two_mem hy),
    mul_add, mul_sum]
  have h : ∑ p ∈ (primes y).erase 2, (rho p : ℝ)/p = ∑ p ∈ (primes y).erase 2, 2 * (1/(p:ℝ)) := by
    refine sum_congr rfl fun p hp => ?_
    rw [rho, ite_eq_right (mem_erase.mp hp).1]
    push_cast
    ring
  rw [h]
  norm_num [rho]
  ring

/-- Mertens for `T`. -/
theorem T_bounds : ∃ c : ℝ, 0 < c ∧ ∀ y ≥ (3:ℝ),
    T y ≤ 2 * log (log y) + c ∧ 2 * log (log y) - c ≤ T y := by
  obtain ⟨M, hM⟩ := Arche.Lessons.AnalyticPrimes.Mertens.certificate.1
  refine ⟨2 * |M| + 16 / log 3 + 1, by positivity, fun y hy => ?_⟩
  have h := abs_le.mp (hM y (by linarith))
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have b : 8 / log y ≤ 8 / log 3 :=
    div_le_div_of_nonneg_left (by norm_num) l3 (log_le_log (by norm_num) hy)
  have b' : 16 / log 3 = 2 * (8 / log 3) := by ring
  rw [T_eq (by linarith), b']
  constructor <;> linarith [le_abs_self M, neg_abs_le M, h.1, h.2]

/-- The product over the sieving primes is at most a constant over `(log y)^2`. -/
theorem product_bound : ∃ c : ℝ, 0 < c ∧ ∀ y ≥ (3:ℝ),
    ∏ p ∈ primes y, (1 - (rho p : ℝ)/p) ≤ c / log y ^ 2 := by
  obtain ⟨L, hL, hP⟩ := Arche.Lessons.AnalyticPrimes.Mertens.certificate.2
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hP.eventually (gt_mem_nhds (show L < L+1 by linarith)))
  have pr (y : ℝ) (p : ℕ) (h : p ∈ primes y) : (2:ℝ) ≤ p := by
    exact_mod_cast (mem_filter.mp h).2.two_le
  have f0 (y : ℝ) (p : ℕ) (h : p ∈ primes y) : 0 ≤ 1 - 1/(p:ℝ) := by
    have := pr y p h
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  let B := max (L+1) (log (max Y 3))
  have hB : 0 < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have PB (y : ℝ) (hy : 3 ≤ y) : 0 ≤ P y ∧ P y ≤ B := by
    have ly : 0 < log y := log_pos (by linarith)
    refine ⟨mul_nonneg ly.le (prod_nonneg (f0 y)), ?_⟩
    rcases le_total Y y with h|h
    · exact (hY y h).le.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine (mul_le_of_le_one_right ly.le (prod_le_one₀ (f0 y) fun p _ => ?_)).trans
        (log_le_log (by linarith) (h.trans (le_max_left _ _)))
      have : 0 ≤ 1/(p:ℝ) := by positivity
      linarith
  refine ⟨2 * B^2, by positivity, fun y hy => ?_⟩
  have ly : 0 < log y := log_pos (by linarith)
  have cmp : ∏ p ∈ primes y, (1 - (rho p : ℝ)/p) ≤ 2 * (∏ p ∈ primes y, (1 - 1/(p:ℝ)))^2 := by
    have m := two_mem (show (2:ℝ) ≤ y by linarith)
    rw [← prod_pow, ← mul_prod_erase _ _ m,
      ← mul_prod_erase _ (fun p : ℕ => (1 - 1/(p:ℝ))^2) m, ← mul_assoc]
    have e : (1 - (rho 2 : ℝ)/(2:ℕ)) = 2 * (1 - 1/((2:ℕ):ℝ))^2 := by norm_num [rho]
    rw [e]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_) (by positivity)
    · have := pr y p (mem_erase.mp hp).2
      rw [rho, ite_eq_right (mem_erase.mp hp).1, sub_nonneg, div_le_one (by linarith)]
      exact_mod_cast this
    · rw [rho, ite_eq_right (mem_erase.mp hp).1]
      have : (1 - 1/(p:ℝ))^2 = 1 - (2:ℕ)/(p:ℝ) + (1/(p:ℝ))^2 := by push_cast; ring
      rw [this]
      linarith [sq_nonneg (1/(p:ℝ))]
  refine cmp.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have e : 2 * (∏ p ∈ primes y, (1 - 1/(p:ℝ)))^2 * log y ^ 2 = 2 * P y ^ 2 := by unfold P; ring
  rw [e]
  have := PB y hy
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.1 this.2 2) (by norm_num)

/-- The error base: `1 + ∑ ρ(p) ≤ 2y`. -/
private lemma base {y : ℝ} (hy : 2 ≤ y) : 1 + ∑ p ∈ primes y, (rho p : ℝ) ≤ 2 * y := by
  have h : ∑ p ∈ (primes y).erase 2, (rho p : ℝ) = 2 * ((primes y).erase 2).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    rw [rho, ite_eq_right (mem_erase.mp hp).1]
    norm_num
  have c : (primes y).card ≤ ⌊y⌋₊ := by
    have : primes y ⊆ Icc 1 ⌊y⌋₊ := fun p hp => by
      have := mem_filter.mp hp
      exact mem_Icc.mpr ⟨this.2.pos, (mem_Icc.mp this.1).2⟩
    simpa using card_le_card this
  have c' : ((primes y).card : ℝ) ≤ y :=
    le_trans (by exact_mod_cast c) (Nat.floor_le (by linarith))
  have e : (((primes y).erase 2).card : ℝ) + 1 = (primes y).card := by
    exact_mod_cast card_erase_add_one (two_mem hy)
  rw [← add_sum_erase _ _ (two_mem hy), h]
  have : (rho 2 : ℝ) = 1 := by norm_num [rho]
  rw [this]
  linarith

/-- nt.additive.brun.proof, step 2, in the form of the prose. -/
theorem step2 {x y : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y) (r : ℕ) (he : Even r)
    (hr : exp 1 ^ 2 * T y ≤ r) :
    ((sifted x (primes y)).card : ℝ) ≤ x * ∏ p ∈ primes y, (1 - (rho p : ℝ)/p) +
      2 * x * exp (-(r:ℝ)) + (2*y)^r :=
  (estimate hx (primes y) (fun p h => (mem_filter.mp h).2) r he hr).trans
    (add_le_add_right (pow_le_pow_left₀ (by positivity) (base hy) r) _)

/-- The primes `p ≤ x` for which `p+2` is prime too. -/
noncomputable def twins (x : ℝ) := (Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ (p+2).Prime

/-- A twin prime above `y` survives the sieve. -/
private lemma twins_le {x y : ℝ} (hy : 0 ≤ y) :
    ((twins x).card : ℝ) ≤ y + (sifted x (primes y)).card := by
  have h : twins x ⊆ Icc 1 ⌊y⌋₊ ∪ sifted x (primes y) := by
    intro p hp
    obtain ⟨hi, h1, h2⟩ := mem_filter.mp hp
    rw [mem_union]
    by_cases hpy : p ≤ ⌊y⌋₊
    · exact Or.inl (mem_Icc.mpr ⟨h1.pos, hpy⟩)
    · refine Or.inr (mem_filter.mpr ⟨hi, fun q hq hd => ?_⟩)
      obtain ⟨hq', hqp⟩ := mem_filter.mp hq
      have hqy := (mem_Icc.mp hq').2
      rcases hqp.dvd_mul.mp hd with h|h
      · have := (Nat.prime_dvd_prime_iff_eq hqp h1).mp h
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hqp h2).mp h
        omega
  have c := (card_le_card h).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at c
  exact (show ((twins x).card : ℝ) ≤ ⌊y⌋₊ + (sifted x (primes y)).card by exact_mod_cast c).trans
    (add_le_add_left (Nat.floor_le hy) _)

private lemma T_nonneg (y : ℝ) : 0 ≤ T y := sum_nonneg fun p _ => by positivity

/-- The smallest even integer `≥ e²T`, and its two estimates. -/
private lemma choose_r : ∃ c > (0:ℝ), ∀ y ≥ (3:ℝ), ∃ r : ℕ, Even r ∧ exp 1 ^ 2 * T y ≤ r ∧
    exp (-(r:ℝ)) ≤ c / log y ^ 2 ∧ (r:ℝ) ≤ 2 * exp 1 ^ 2 * log (log y) + c := by
  obtain ⟨c, hc, h⟩ := T_bounds
  refine ⟨max (exp c) (exp 1 ^ 2 * c + 2), lt_max_of_lt_left (exp_pos _), fun y hy => ?_⟩
  have ly : 0 < log y := log_pos (by linarith)
  have t0 := T_nonneg y
  have e1 : (1:ℝ) ≤ exp 1 ^ 2 := one_le_pow₀ (one_le_exp (by norm_num))
  refine ⟨2 * ⌈exp 1 ^ 2 * T y / 2⌉₊, even_two_mul _, ?_, ?_, ?_⟩
  · push_cast
    linarith [Nat.le_ceil (exp 1 ^ 2 * T y / 2)]
  · have a : T y ≤ ((2 * ⌈exp 1 ^ 2 * T y / 2⌉₊ : ℕ) : ℝ) := by
      push_cast
      nlinarith [Nat.le_ceil (exp 1 ^ 2 * T y / 2)]
    calc
      _ ≤ exp (c - 2 * log (log y)) := exp_le_exp.mpr (by linarith [(h y hy).2])
      _ = exp c / log y ^ 2 := by
        rw [exp_sub, two_mul, exp_add, exp_log ly, sq]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · push_cast
    have a := Nat.ceil_lt_add_one (show 0 ≤ exp 1 ^ 2 * T y / 2 by positivity)
    have b := mul_le_mul_of_nonneg_left (h y hy).1 (show 0 ≤ exp 1 ^ 2 by positivity)
    linarith [le_max_right (exp c) (exp 1 ^ 2 * c + 2)]

private lemma loglog_large {x : ℝ} (hx : 16 ≤ x) : 1 ≤ log (log x) := by
  have h16 : exp 1 ≤ log x := by
    have : log (16:ℝ) = 4 * log 2 := by
      rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
    have := log_le_log (by norm_num) hx
    linarith [log_two_gt_d9, exp_one_lt_d9]
  exact (le_log_iff_exp_le ((exp_pos 1).trans_le h16)).mpr h16

/-- The bound for all large `x`. -/
private lemma large : ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop,
    ((twins x).card : ℝ) ≤ C * x * (log (log x) / log x)^2 := by
  obtain ⟨c, hc, hr⟩ := choose_r
  obtain ⟨c₂, hc₂, hp⟩ := product_bound
  let c₃ : ℝ := 2 * exp 1 ^ 2 + 1
  have hc₃ : 1 ≤ c₃ := by unfold c₃; linarith [sq_nonneg (exp 1)]
  let K := 4 * c₃
  have hK : 4 ≤ K := by unfold K; linarith
  have lim : Tendsto (fun x => log (log x)) atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  have small : ∀ᶠ x : ℝ in atTop, log (log x) ≤ (1 / (4 * K)) * log x := by
    have h := (isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).bound
      (show 0 < 1 / (4 * K) by positivity)
    filter_upwards [h, eventually_ge_atTop (16:ℝ)] with x hx h16
    have a := loglog_large h16
    have b : 0 < log x := log_pos (by linarith)
    simpa [abs_of_pos b, abs_of_pos (show 0 < log (log x) by linarith)] using hx
  refine ⟨16 + (c₂ + 2*c) * K^2, by positivity, ?_⟩
  filter_upwards [small, eventually_ge_atTop (16:ℝ), lim.eventually_ge_atTop c] with x hs h16 hl
  have l1 := loglog_large h16
  set L := log x with hLdef
  set l := log L with hldef
  have x0 : 0 < x := by linarith
  have L0 : 0 < L := log_pos (by linarith)
  have l0 : 0 < l := by linarith
  have K0 : 0 < K := by linarith
  have hs' : 4 * K * l ≤ L := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hs
    linarith
  -- the choice `y = x^(1/(K log log x))`
  let y := x ^ (1 / (K * l))
  have ly : log y = L / (K * l) := by
    unfold y
    rw [log_rpow x0]
    ring
  have y0 : 0 < y := rpow_pos_of_pos x0 _
  have ly4 : 4 ≤ log y := by
    rw [ly, le_div_iff₀ (by positivity)]
    linarith
  have y3 : 3 ≤ y := by
    have := log_le_sub_one_of_pos y0
    linarith
  have lyL : log y ≤ L / 2 := by
    rw [ly]
    exact div_le_div_of_nonneg_left L0.le (by norm_num) (by nlinarith)
  obtain ⟨r, he, hr1, hr2, hr3⟩ := hr y y3
  have rl : (r:ℝ) ≤ c₃ * l := by
    have : log (log y) ≤ l := log_le_log (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * exp 1 ^ 2 by positivity)
    unfold c₃
    linarith
  have root : exp (L/2) ≤ 8 * x * (l/L)^2 := by
    have q := quadratic_le_exp_of_nonneg (show 0 ≤ L/2 by positivity)
    have ex : x = exp (L/2) * exp (L/2) := by
      rw [← exp_add, add_halves, hLdef, exp_log x0]
    have q' : L^2 ≤ 8 * exp (L/2) := by nlinarith
    have l2 : 1 ≤ l^2 := one_le_pow₀ l1
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc
      exp (L/2) * L^2 ≤ exp (L/2) * (8 * exp (L/2)) :=
        mul_le_mul_of_nonneg_left q' (exp_pos _).le
      _ = 8 * x := by rw [ex]; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) l2
  have err : (2*y)^r ≤ exp (L/2) := by
    rw [← exp_log (show 0 < (2*y)^r by positivity), exp_le_exp, log_pow,
      log_mul (by norm_num) y0.ne']
    have ln2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    calc
      (r:ℝ) * (log 2 + log y) ≤ c₃ * l * (log 2 + log y) :=
        mul_le_mul_of_nonneg_right rl (by linarith [log_pos (show (1:ℝ) < 2 by norm_num)])
      _ = c₃ * l * log 2 + L/4 := by
        rw [ly, mul_add]
        congr 1
        unfold K
        field_simp
      _ ≤ c₃ * l + L/4 := by
        linarith [mul_le_mul_of_nonneg_left ln2 (show 0 ≤ c₃ * l by positivity)]
      _ ≤ _ := by
        have : 4 * K * l = 16 * (c₃ * l) := by unfold K; ring
        linarith
  have yb : y ≤ exp (L/2) := by
    rw [← exp_log y0]
    exact exp_le_exp.mpr lyL
  have inv : 1 / log y ^ 2 = K^2 * (l/L)^2 := by
    rw [ly]
    field_simp
  have s := step2 x0.le (by linarith : 2 ≤ y) r he hr1
  have m1 := mul_le_mul_of_nonneg_left (hp y y3) x0.le
  have m2 := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 2 * x by positivity)
  rw [div_eq_mul_one_div, inv] at m1 m2
  have t := twins_le (x := x) y0.le
  calc
    _ ≤ 8 * x * (l/L)^2 + (x * (c₂ * (K^2 * (l/L)^2)) + 2 * x * (c * (K^2 * (l/L)^2)) +
        8 * x * (l/L)^2) := by linarith
    _ = _ := by ring

/-- nt.additive.brun.proof, step 3. The bound for `π₂(x)` for every real `x ≥ 16`. -/
theorem counting : ∃ C > (0:ℝ), ∀ x ≥ (16:ℝ),
    ((twins x).card : ℝ) ≤ C * x * (log (log x) / log x)^2 := by
  obtain ⟨C, hC, h⟩ := large
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  let Y := max X 16
  have lY : 0 < log Y := log_pos (lt_of_lt_of_le (by norm_num) (le_max_right X 16))
  refine ⟨max C (log Y ^ 2), lt_max_of_lt_left hC, fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  rcases le_total X x with g|g
  · refine (hX x g).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have L0 : 0 < log x := log_pos (by linarith)
    have triv : ((twins x).card : ℝ) ≤ x := by
      have : (twins x).card ≤ ⌊x⌋₊ := by
        simpa [twins] using card_filter_le (Icc 1 ⌊x⌋₊) fun p => p.Prime ∧ (p+2).Prime
      exact le_trans (by exact_mod_cast this) (Nat.floor_le x0.le)
    have a : 1 ≤ log Y ^ 2 * (log (log x) / log x)^2 := by
      rw [← mul_pow, mul_div_assoc']
      refine one_le_pow₀ ((one_le_div L0).mpr ?_)
      exact (log_le_log x0 (g.trans (le_max_left _ _))).trans
        (le_mul_of_one_le_right lY.le (loglog_large hx))
    calc
      _ ≤ x * 1 := by linarith
      _ ≤ x * (log Y ^ 2 * (log (log x) / log x)^2) := mul_le_mul_of_nonneg_left a x0.le
      _ = log Y ^ 2 * (x * (log (log x) / log x)^2) := by ring
      _ ≤ max C (log Y ^ 2) * (x * (log (log x) / log x)^2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring

private noncomputable def g (n : ℕ) : ℝ := if n.Prime ∧ (n+2).Prime then 1/(n:ℝ) else 0

private lemma g_nonneg (n : ℕ) : 0 ≤ g n := by unfold g; split <;> positivity

/-- The twin primes in `(2^k, 2^(k+1)]`. -/
private lemma dyadic (k : ℕ) :
    ∑ n ∈ Ioc (2^k) (2^(k+1)), g n ≤ (twins ((2:ℝ)^(k+1))).card / 2^k := by
  have fl : ⌊(2:ℝ)^(k+1)⌋₊ = 2^(k+1) := by
    rw [show (2:ℝ)^(k+1) = ((2^(k+1) : ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]
  unfold g
  rw [← sum_filter]
  calc
    _ ≤ ∑ n ∈ (Ioc (2^k) (2^(k+1))).filter (fun n => n.Prime ∧ (n+2).Prime), 1/(2:ℝ)^k := by
      refine sum_le_sum fun n hn => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).1.le
    _ = (((Ioc (2^k) (2^(k+1))).filter fun n => n.Prime ∧ (n+2).Prime).card : ℝ) / 2^k := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
      rw [twins, fl]
      refine filter_subset_filter _ fun n hn => ?_
      rw [mem_Ioc] at hn
      rw [mem_Icc]
      omega

/-- The numbers `(log t / t)^2` with `t = (k+1) log 2` have a finite sum. -/
private lemma summable_bound :
    Summable fun k : ℕ => (log ((k+1) * log 2) / ((k+1) * log 2))^2 := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have s : Summable fun k : ℕ => (16 * log 2 ^ (-(3/2):ℝ)) * ((k+1 : ℕ):ℝ) ^ (-(3/2):ℝ) :=
    (((summable_nat_add_iff 1).mpr (summable_nat_rpow.mpr (by norm_num)))).mul_left _
  refine Summable.of_norm_bounded_eventually_nat s ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  set t := ((k:ℝ)+1) * log 2 with ht
  have t1 : 1 ≤ t := by nlinarith [log_two_gt_d9]
  have t0 : 0 < t := by linarith
  have h := log_le_rpow_div t0.le (show (0:ℝ) < 1/4 by norm_num)
  have h' : log t ≤ 4 * t^(1/4:ℝ) := by linarith
  have e : log 2 ^ (-(3/2):ℝ) * ((k+1 : ℕ):ℝ) ^ (-(3/2):ℝ) = t ^ (-(3/2):ℝ) := by
    rw [ht, mul_rpow (by positivity) l2.le]
    push_cast
    ring
  rw [mul_assoc, e, norm_of_nonneg (sq_nonneg _), div_pow, div_le_iff₀ (by positivity)]
  calc
    log t ^ 2 ≤ (4 * t^(1/4:ℝ))^2 := pow_le_pow_left₀ (log_nonneg t1) h' 2
    _ = 16 * (t^(-(3/2):ℝ) * t^(2:ℝ)) := by
      rw [← rpow_add t0, mul_pow, ← rpow_natCast (t^(1/4:ℝ)), ← rpow_mul t0.le]
      norm_num
    _ = _ := by rw [rpow_two]; ring

/-- nt.additive.brun.proof, step 4. The sum over the twin primes converges. -/
theorem reciprocals {C : ℝ} (h : ∀ x ≥ (16:ℝ),
    ((twins x).card : ℝ) ≤ C * x * (log (log x) / log x)^2) :
    Summable fun p : {p : ℕ // p.Prime ∧ (p+2).Prime} => 1/((p:ℕ):ℝ) := by
  let b (k : ℕ) := ∑ n ∈ Ioc (2^k) (2^(k+1)), g n
  have b0 (k : ℕ) : 0 ≤ b k := sum_nonneg fun n _ => g_nonneg n
  have hb : Summable b := by
    refine Summable.of_norm_bounded_eventually_nat (summable_bound.mul_left (2*C)) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    rw [norm_of_nonneg (b0 k)]
    refine (dyadic k).trans ?_
    have x16 : (16:ℝ) ≤ 2^(k+1) := by
      calc (16:ℝ) = 2^4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have := h _ x16
    rw [log_pow] at this
    push_cast at this
    rw [div_le_iff₀ (by positivity)]
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]
    ring
  have hg : Summable g := by
    refine summable_of_sum_range_le (c := g 0 + g 1 + ∑' k, b k) g_nonneg fun n => ?_
    have dec (m : ℕ) : ∑ i ∈ range (2^m+1), g i = g 0 + g 1 + ∑ k ∈ range m, b k := by
      induction m with
      | zero => simp [sum_range_succ]
      | succ m ih =>
        rw [sum_range_succ b, ← add_assoc, ← ih, range_eq_Ico, range_eq_Ico]
        have : Ioc (2^m) (2^(m+1)) = Ico (2^m+1) (2^(m+1)+1) := by ext; simp
        unfold b
        rw [this, sum_Ico_consecutive _ (Nat.zero_le _)
          (Nat.succ_le_succ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))]
    calc
      _ ≤ ∑ i ∈ range (2^n+1), g i := sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.lt_two_pow_self.le.trans (Nat.le_succ _))) fun i _ _ => g_nonneg i
      _ = _ := dec n
      _ ≤ _ := add_le_add_right (hb.sum_le_tsum _ fun k _ => b0 k) _
  have := hg.subtype fun p : ℕ => p.Prime ∧ (p+2).Prime
  refine this.congr fun p => ?_
  exact ite_eq_left p.2

/-- nt.additive.brun.proof. The upper bound for the number of twin primes up to every real
`x ≥ 16`, and the convergence of the sum of their reciprocals. -/
theorem certificate :
    (∃ C : ℝ, ∀ x ≥ (16:ℝ),
      (((Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ (p+2).Prime).card : ℝ) ≤
        C * x * (log (log x) / log x)^2) ∧
    Summable fun p : {p : ℕ // p.Prime ∧ (p+2).Prime} => 1/((p:ℕ):ℝ) := by
  obtain ⟨C, _, h⟩ := counting
  exact ⟨⟨C, h⟩, reciprocals h⟩

end Arche.Lessons.Additive.BrunLimits
