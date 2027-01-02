import Arche.Lessons.Next.N12Independence.Shared
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.PNat.Prime

/-!
# A random number whose prime factors know nothing of each other

The positive integers with the weights `n ^ (-s) / ζ(s)`, for a real `s > 1`. Sums and chances are
taken in `[0, ∞]`; the limit in part (c) is stated for real numbers.
-/

set_option autoImplicit false

noncomputable section
open Finset Filter Topology
open scoped ENNReal
namespace Arche.Lessons.Next.N12Independence.Zeta
open Shared

variable {s : ℝ}

/-- The number `n ^ (-s)`. -/
def pw (s : ℝ) (n : ℕ) : ℝ≥0∞ := (n : ℝ≥0∞) ^ (-s)

/-- The sum of all `n ^ (-s)` in `[0, ∞]`. -/
def Z (s : ℝ) : ℝ≥0∞ := ∑' n : ℕ+, pw s n

/-- The real number `ζ(s)`. -/
def zeta (s : ℝ) : ℝ := ∑' n : ℕ+, ((n : ℕ) : ℝ) ^ (-s)

lemma pw_mul (a b : ℕ) : pw s (a * b) = pw s a * pw s b := by
  simp only [pw, Nat.cast_mul]
  exact ENNReal.mul_rpow_of_ne_top (by simp) (by simp) _

lemma pw_one : pw s 1 = 1 := by simp [pw]

lemma pw_pow (a k : ℕ) : pw s (a ^ k) = pw s a ^ k := by
  induction k with
  | zero => simp [pw_one]
  | succ k ih => rw [pow_succ, pw_mul, ih, pow_succ]

lemma pw_real {n : ℕ} (h : 0 < n) : pw s n = ENNReal.ofReal ((n : ℝ) ^ (-s)) := by
  rw [← ENNReal.ofReal_rpow_of_pos (by exact_mod_cast h), ENNReal.ofReal_natCast, pw]

lemma pw_toReal (n : ℕ) : (pw s n).toReal = (n : ℝ) ^ (-s) := by
  rw [pw, ← ENNReal.toReal_rpow]; simp

lemma summable (hs : 1 < s) : Summable fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-s) :=
  (Real.summable_nat_rpow.mpr (by linarith)).comp_injective PNat.coe_injective

lemma Z_eq (hs : 1 < s) : Z s = ENNReal.ofReal (zeta s) := by
  rw [Z, zeta, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable hs)]
  exact tsum_congr fun n => pw_real n.pos

lemma Z_ne_top (hs : 1 < s) : Z s ≠ ∞ := by rw [Z_eq hs]; simp

lemma Z_ge : 1 ≤ Z s := by
  have := le_tsum (fun n : ℕ+ => pw s n) 1
  rwa [PNat.one_coe, pw_one] at this

lemma Z_ne_zero : Z s ≠ 0 := (one_pos.trans_le Z_ge).ne'

lemma Z_toReal (hs : 1 < s) : (Z s).toReal = zeta s := by
  rw [Z_eq hs, ENNReal.toReal_ofReal]
  exact tsum_nonneg fun n => by positivity

/-- The positive integer `n` has the weight `n ^ (-s) / ζ(s)`. -/
def law (s : ℝ) (hs : 1 < s) : Space ℕ+ where
  w n := pw s n / Z s
  total := by
    simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel Z_ne_zero (Z_ne_top hs)

variable (hs : 1 < s)

/-! ## Step 1. Multiples -/

lemma weight_mul (d m : ℕ+) : (law s hs).w (d * m) = pw s d * (law s hs).w m := by
  simp [law, pw_mul, mul_div_assoc]

/-- Taking out the factor `d` changes only the scale. -/
lemma scale (d : ℕ+) (A : Set ℕ+) :
    P (law s hs) {n | ∃ m ∈ A, n = d * m} = pw s d * P (law s hs) A := by
  classical
  have inj : Function.Injective fun m : ℕ+ => d * m := mul_right_injective d
  rw [P, P, ← ENNReal.tsum_mul_left, ← inj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have : d * m ∈ {n | ∃ m ∈ A, n = d * m} ↔ m ∈ A :=
      ⟨fun ⟨m', h, e⟩ => inj e ▸ h, fun h => ⟨m, h, rfl⟩⟩
    by_cases h : m ∈ A
    · rw [Set.indicator_of_mem (this.mpr h), Set.indicator_of_mem h, weight_mul]
    · rw [Set.indicator_of_notMem (mt this.mp h), Set.indicator_of_notMem h, mul_zero]
  · intro n hn
    obtain ⟨m, -, e⟩ := Set.mem_of_indicator_ne_zero hn
    exact ⟨m, e.symm⟩

lemma multiples (d : ℕ+) : P (law s hs) {n | d ∣ n} = pw s d := by
  have := scale hs d Set.univ
  rw [P_univ, mul_one] at this
  simpa [dvd_iff_exists_eq_mul_right] using this

lemma pw_ne_zero (d : ℕ+) : pw s d ≠ 0 := by
  rw [pw_real d.pos]
  have : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  simpa using Real.rpow_pos_of_pos this _

lemma pw_ne_top (d : ℕ+) : pw s d ≠ ∞ := by rw [pw_real d.pos]; simp

/-- The law of `n / d`, if one learns that `d` divides `n`. -/
lemma quotient (d m : ℕ+) :
    P (law s hs) ({n | n = d * m} ∩ {n | d ∣ n}) / P (law s hs) {n | d ∣ n} = (law s hs).w m := by
  have : {n | n = d * m} ∩ {n | d ∣ n} = ({d * m} : Set ℕ+) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl; exact dvd_mul_right _ _
  rw [this, P_single, weight_mul, multiples, mul_comm, mul_div_assoc,
    ENNReal.div_self (pw_ne_zero d) (pw_ne_top d), mul_one]

/-! ## Step 2. Finitely many primes -/

/-- The exponent of the prime number `p` in `n`. -/
def v (p : Nat.Primes) (n : ℕ+) : ℕ := (n : ℕ).factorization p

lemma v_mul (p : Nat.Primes) (a b : ℕ+) : v p (a * b) = v p a + v p b := by
  simp [v, Nat.factorization_mul a.ne_zero b.ne_zero]

lemma v_zero (p : Nat.Primes) (n : ℕ+) : v p n = 0 ↔ ¬ (p : ℕ) ∣ n := by
  rw [v, Nat.factorization_eq_zero_iff]
  simp [p.2]

/-- The number `D`, the product of the powers `p ^ k p`. -/
def D (J : Finset Nat.Primes) (k : J → ℕ) : ℕ+ := ∏ i : J, ⟨(i : ℕ) ^ k i, pow_pos i.1.2.pos _⟩

lemma D_coe (J : Finset Nat.Primes) (k : J → ℕ) : (D J k : ℕ) = ∏ i : J, (i : ℕ) ^ k i := by
  exact map_prod PNat.coeMonoidHom _ _

lemma D_factorization (J : Finset Nat.Primes) (k : J → ℕ) (q : ℕ) :
    (D J k : ℕ).factorization q = ∑ i : J, if (i : ℕ) = q then k i else 0 := by
  rw [D_coe, Nat.factorization_prod fun i _ => (pow_pos i.1.2.pos _).ne', sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [i.1.2.factorization_pow, Finsupp.single_apply]
  simp only [eq_comm]

lemma v_D (J : Finset Nat.Primes) (k : J → ℕ) (i : J) : v i (D J k) = k i := by
  rw [v, D_factorization, sum_eq_single i]
  · simp
  · intro j _ h
    exact ite_eq_right fun e => h (Subtype.ext (Subtype.ext e))
  · simp

/-- The numbers with the exponents `k i` are the numbers `D m`, where no prime of `J` divides `m`. -/
lemma exponents (J : Finset Nat.Primes) (k : J → ℕ) :
    {n : ℕ+ | ∀ i : J, v i n = k i} =
      {n | ∃ m ∈ {m : ℕ+ | ∀ p ∈ J, ¬ (p : ℕ) ∣ m}, n = D J k * m} := by
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have dvd : (D J k : ℕ) ∣ n := by
      rw [← Nat.factorization_le_iff_dvd (D J k).ne_zero n.ne_zero]
      intro q
      by_cases hq : ∃ i : J, (i : ℕ) = q
      · obtain ⟨i, rfl⟩ := hq
        exact ((v_D J k i).trans (h i).symm).le
      · push Not at hq
        rw [D_factorization, sum_eq_zero fun i _ => ite_eq_right (hq i)]
        exact Nat.zero_le _
    obtain ⟨m, rfl⟩ := PNat.dvd_iff.mpr dvd
    refine ⟨m, fun p hp => ?_, rfl⟩
    have := h ⟨p, hp⟩
    rw [v_mul, v_D] at this
    exact (v_zero p m).mp (by simpa using this)
  · rintro ⟨m, h, rfl⟩ i
    rw [v_mul, v_D, (v_zero i m).mpr (h i i.2), add_zero]

/-- The chance that no prime of `J` divides `n`. -/
def c (J : Finset Nat.Primes) : ℝ≥0∞ := P (law s hs) {n | ∀ p ∈ J, ¬ (p : ℕ) ∣ n}

lemma joint (J : Finset Nat.Primes) (k : J → ℕ) :
    P (law s hs) {n | ∀ i : J, v i n = k i} = c hs J * ∏ i : J, pw s i ^ k i := by
  rw [exponents, scale, mul_comm, c, D_coe]
  congr 1
  exact (map_prod (⟨⟨pw s, pw_one⟩, pw_mul⟩ : ℕ →* ℝ≥0∞) _ _).trans
    (prod_congr rfl fun i _ => pw_pow _ _)

/-- A product of finitely many sums is the sum of all products. -/
lemma expand_fin (r : ℕ) (f : Fin r → ℕ → ℝ≥0∞) :
    ∑' k : Fin r → ℕ, ∏ i, f i (k i) = ∏ i, ∑' j, f i j := by
  induction r with
  | zero => simp [tsum_fintype]
  | succ r ih =>
    rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, tsum_prod', Fin.prod_univ_succ, ← ih,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

lemma expand {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ≥0∞) :
    ∑' k : ι → ℕ, ∏ i, f i (k i) = ∏ i, ∑' j, f i j := by
  let e := Fintype.equivFin ι
  rw [← e.symm.prod_comp, ← expand_fin, ← (e.arrowCongr (Equiv.refl ℕ)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [← e.symm.prod_comp]
  simp

lemma pw_lt_one (hs : 1 < s) (p : Nat.Primes) : pw s p < 1 := by
  rw [pw_real p.2.pos, ENNReal.ofReal_lt_one]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)

/-- All chances together are one, which gives `c`. -/
lemma none_divides (J : Finset Nat.Primes) : c hs J = ∏ p ∈ J, (1 - pw s p) := by
  have total := P_values (law s hs) fun n => fun i : J => v i n
  simp only [funext_iff] at total
  simp_rw [joint] at total
  rw [ENNReal.tsum_mul_left, expand fun (i : J) j => pw s i ^ j] at total
  simp_rw [ENNReal.tsum_geometric] at total
  rw [ENNReal.eq_inv_of_mul_eq_one_left total, ← prod_coe_sort J fun p => 1 - pw s p,
    ← ENNReal.prod_inv_distrib]
  · simp
  · intro _ _ i _ _
    right
    exact ((tsub_le_self (a := (1 : ℝ≥0∞)) (b := pw s i)).trans_lt ENNReal.one_lt_top).ne

lemma table (J : Finset Nat.Primes) (k : J → ℕ) :
    P (law s hs) {n | ∀ i : J, v i n = k i} = ∏ i : J, (1 - pw s i) * pw s i ^ k i := by
  rw [joint, none_divides, prod_mul_distrib, ← prod_coe_sort J fun p => 1 - pw s p]

/-- The case of one prime. -/
lemma one_exponent (p : Nat.Primes) (k : ℕ) :
    P (law s hs) {n | v p n = k} = (1 - pw s p) * pw s p ^ k := by
  have := table hs {p} fun _ => k
  simpa using this

lemma independent : IndepFamily (law s hs) v := by
  intro J k
  rw [table hs J k]
  exact prod_congr rfl fun i _ => (one_exponent hs i (k i)).symm

/-! ## Step 3. The product -/

/-- The prime numbers in their order, the first one with the index `0`. -/
def prime (i : ℕ) : Nat.Primes := ⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime i⟩

lemma prime_mono : StrictMono fun i => (prime i : ℕ) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- The first `r` prime numbers. -/
def firstPrimes (r : ℕ) : Finset Nat.Primes := (range r).image prime

lemma c_first (r : ℕ) : c hs (firstPrimes r) = ∏ i ∈ range r, (1 - pw s (prime i)) := by
  rw [none_divides, firstPrimes, prod_image]
  exact fun i _ j _ h => prime_mono.injective (congrArg Subtype.val h)

/-- A number other than `1` without the first `r + 1` primes is larger than the last of them. -/
lemma larger (r : ℕ) (n : ℕ+) (h : ∀ p ∈ firstPrimes (r + 1), ¬ (p : ℕ) ∣ n) (hn : n ≠ 1) :
    (prime r : ℕ) < n := by
  obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd fun e : (n : ℕ) = 1 => hn (PNat.coe_eq_one_iff.mp e)
  obtain ⟨j, rfl⟩ : ∃ j, Nat.nth Nat.Prime j = q := ⟨_, Nat.nth_count hq⟩
  have : r < j := by
    by_contra! le
    exact h (prime j) (mem_image_of_mem _ (mem_range.mpr (by omega))) dvd
  exact (prime_mono this).trans_le (Nat.le_of_dvd n.pos dvd)

lemma bounds (r : ℕ) : P (law s hs) {1} ≤ c hs (firstPrimes (r + 1)) ∧
    c hs (firstPrimes (r + 1)) ≤ P (law s hs) {1} + P (law s hs) {n | (prime r : ℕ) < n} := by
  constructor
  · refine P_mono _ ?_
    rintro _ rfl p _ h
    exact p.2.one_lt.ne' (Nat.dvd_one.mp h)
  · rw [c, ← P_split _ _ {1}]
    refine add_le_add (P_mono _ Set.inter_subset_right) (P_mono _ ?_)
    exact fun n h => larger r n h.1 h.2

/-- The chance of a number larger than `N` tends to zero. -/
lemma rest : Tendsto (fun N : ℕ => P (law s hs) {n | N < (n : ℕ)}) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_tsum_compl_atTop_zero (f := (law s hs).w) (by simp [(law s hs).total])
  let F (N : ℕ) : Finset ℕ+ := (range (N + 1)).image Nat.succPNat
  have mem (N : ℕ) (n : ℕ+) : n ∈ F N ↔ (n : ℕ) ≤ N + 1 := by
    simp only [F, mem_image, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [Nat.succPNat_coe]; omega
    · intro h
      exact ⟨n.natPred, by rw [PNat.natPred]; omega, PNat.succPNat_natPred n⟩
  have mono : Tendsto F atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b h x => ?_) fun n => ⟨(n : ℕ), ?_⟩
    · rw [mem a, mem b]; omega
    · rw [mem n]; omega
  refine (tendsto_add_atTop_iff_nat 1).mp ((h.comp mono).congr fun N => ?_)
  rw [P, ← _root_.tsum_subtype]
  refine tsum_congr_set_coe (s := {n | n ∉ F N}) _ ?_
  ext n
  simp only [Set.mem_ofPred_eq, mem, not_le]

lemma drawing_one : P (law s hs) {1} = 1 / Z s := by
  rw [P_single]; simp [law, pw_one]

include hs in
lemma euler_limit : Tendsto (fun r => ∏ i ∈ range r, (1 - pw s (prime i))) atTop (𝓝 (1 / Z s)) := by
  rw [← tendsto_add_atTop_iff_nat 1, ← drawing_one hs]
  simp_rw [← c_first hs]
  have small := (rest hs).comp prime_mono.tendsto_atTop
  have up := (tendsto_const_nhds (x := P (law s hs) {1})).add small
  rw [add_zero] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
    (fun r => (bounds hs r).1) fun r => (bounds hs r).2

include hs in
lemma euler_real : Tendsto (fun r => ∏ i ∈ range r, (1 - ((prime i : ℕ) : ℝ) ^ (-s))) atTop
    (𝓝 (1 / zeta s)) := by
  have := (ENNReal.tendsto_toReal (a := 1 / Z s) (by simp [Z_ne_zero])).comp (euler_limit hs)
  rw [ENNReal.toReal_div, Z_toReal hs, ENNReal.toReal_one] at this
  refine this.congr fun r => ?_
  rw [Function.comp_apply, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sub_of_le (pw_lt_one hs _).le (by simp), pw_toReal, ENNReal.toReal_one]

/-- `prob.independence.zeta.proof`. Here `s > 1` and `n` has the weight `n ^ (-s) / ζ(s)`.
(a) The chance of `d ∣ n` is `d ^ (-s)`, and given `d ∣ n` the quotient `n / d` has the old law.
(b) The exponents of all primes are independent, and their laws are geometric.
(c) Euler's product over the first `r` primes tends to `1 / ζ(s)`. -/
theorem zeta_law :
    (∀ n, (law s hs).w n = ((n : ℕ) : ℝ≥0∞) ^ (-s) / ENNReal.ofReal (zeta s)) ∧
    (∀ d : ℕ+, P (law s hs) {n | d ∣ n} = ((d : ℕ) : ℝ≥0∞) ^ (-s) ∧
      ∀ m, P (law s hs) ({n | n = d * m} ∩ {n | d ∣ n}) / P (law s hs) {n | d ∣ n} =
        (law s hs).w m) ∧
    (IndepFamily (law s hs) v ∧ ∀ (p : Nat.Primes) (k : ℕ), P (law s hs) {n | v p n = k} =
      (1 - ((p : ℕ) : ℝ≥0∞) ^ (-s)) * ((p : ℕ) : ℝ≥0∞) ^ (-(k * s))) ∧
    Tendsto (fun r => ∏ i ∈ range r, (1 - (Nat.nth Nat.Prime i : ℝ) ^ (-s))) atTop
      (𝓝 (1 / zeta s)) := by
  refine ⟨fun n => by rw [← Z_eq hs]; rfl, fun d => ⟨multiples hs d, quotient hs d⟩,
    ⟨independent hs, fun p k => ?_⟩, euler_real hs⟩
  rw [one_exponent, pw, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 2; ring

end Arche.Lessons.Next.N12Independence.Zeta
