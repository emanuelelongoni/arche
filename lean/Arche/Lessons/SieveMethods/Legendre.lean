import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace Arche.Lessons.SieveMethods.Legendre
open Finset
open scoped ArithmeticFunction.Moebius

/-! The weight `w` lives on a finite set `s` of integers. `A s w d` is the weight of the multiples
of `d`, `S s w P` the weight of the integers coprime to `P`, and `G g d = ∏ p ∣ d, g p`. -/

noncomputable def A (s : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ := ∑ n ∈ s with d ∣ n, w n
noncomputable def S (s : Finset ℕ) (w : ℕ → ℝ) (P : ℕ) : ℝ := ∑ n ∈ s with n.Coprime P, w n
def G (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p

/-- The divisors of a squarefree number correspond to the sets of its prime divisors. -/
lemma sum_divisors {M : Type*} [AddCommMonoid M] {P : ℕ} (hP : Squarefree P) (f : Finset ℕ → M) :
    ∑ d ∈ P.divisors, f d.primeFactors = ∑ t ∈ P.primeFactors.powerset, f t := by
  have hp : ∀ t ∈ P.primeFactors.powerset, ∀ p ∈ t, p.Prime := fun t ht p h =>
    Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h)
  refine sum_bij' (fun d _ => d.primeFactors) (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
  · exact fun d hd => mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP.ne_zero)
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    exact prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht)
  · exact fun d hd => Nat.prod_primeFactors_of_squarefree
      (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · exact fun t ht => Nat.primeFactors_prod (hp t ht)
  · exact fun _ _ => rfl

/-- The idea: the Möbius function detects a common divisor. -/
lemma detect {P : ℕ} (hP : P ≠ 0) (n : ℕ) :
    ∑ d ∈ P.divisors with d ∣ n, (μ d : ℝ) = if n.Coprime P then 1 else 0 := by
  have h : P.divisors.filter (· ∣ n) = (n.gcd P).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    tauto
  rw [h]
  have := congrArg (fun f : ArithmeticFunction ℤ => f (n.gcd P)) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
  exact_mod_cast this

/-- Step 1, for arbitrary coefficients: exchange the sum over the divisors and that over `n`. -/
lemma exchange (s : Finset ℕ) (w : ℕ → ℝ) (D : Finset ℕ) (c : ℕ → ℝ) :
    ∑ d ∈ D, c d * A s w d = ∑ n ∈ s, w n * ∑ d ∈ D with d ∣ n, c d := by
  simp_rw [A, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

/-- nt.sieves.legendre.proof, step 1: part (a). -/
theorem partA (s : Finset ℕ) (w : ℕ → ℝ) {P : ℕ} (hP : Squarefree P) :
    S s w P = ∑ d ∈ P.divisors, (μ d : ℝ) * A s w d := by
  rw [exchange, S, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [detect hP.ne_zero]
  split_ifs <;> simp

/-- For squarefree `d` the sign `μ d` depends on the number of prime divisors. -/
lemma mu_card {d : ℕ} (hd : Squarefree d) : (μ d : ℝ) = (-1) ^ d.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hd,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hd.ne_zero).mpr hd,
    ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList, ← List.card_toFinset]
  push_cast; rfl

/-- Step 2, the expansion of the product over the primes. -/
lemma expand {P : ℕ} (hP : Squarefree P) (g : ℕ → ℝ) :
    ∑ d ∈ P.divisors, (μ d : ℝ) * G g d = ∏ p ∈ P.primeFactors, (1 - g p) := by
  have h : ∀ d ∈ P.divisors, (μ d : ℝ) * G g d = ∏ p ∈ d.primeFactors, -g p := by
    intro d hd
    rw [mu_card (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)), G, prod_neg]
  rw [sum_congr rfl h, sum_divisors hP (fun t => ∏ p ∈ t, -g p), ← prod_one_add]
  simp [sub_eq_add_neg]

/-- nt.sieves.legendre.proof, step 2: part (b). -/
theorem partB (s : Finset ℕ) (w : ℕ → ℝ) {P : ℕ} (hP : Squarefree P) (X : ℝ) (g r : ℕ → ℝ)
    (hA : ∀ d, d ∣ P → A s w d = X * G g d + r d) :
    S s w P = X * ∏ p ∈ P.primeFactors, (1 - g p) + ∑ d ∈ P.divisors, (μ d : ℝ) * r d := by
  rw [partA s w hP, ← expand hP, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [hA d (Nat.dvd_of_mem_divisors hd)]
  ring

lemma squarefree_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : Squarefree (∏ p ∈ T, p) := by
  have := Nat.squarefree_prod_primeFactors (∏ p ∈ T, p)
  rwa [Nat.primeFactors_prod hT] at this

/-- The integers from 1 to `x` that are divisible by `d`: their number is `x / d` up to 1. -/
lemma multiples {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    |A (Icc 1 ⌊x⌋₊) (fun _ => 1) d - x / d| ≤ 1 := by
  have h : A (Icc 1 ⌊x⌋₊) (fun _ => 1) d = (⌊x / d⌋₊ : ℝ) := by
    rw [A, sum_const, nsmul_one, Nat.floor_div_natCast, ← Nat.Ioc_filter_dvd_card_eq_div]
    rfl
  have h0 : 0 ≤ x / d := by positivity
  rw [h, abs_le]
  constructor <;> linarith [Nat.floor_le h0, Nat.lt_floor_add_one (x / d)]

/-- Step 3, the lower bound for the reciprocal product: every `n ≤ m` is a product of primes
up to `m`. -/
lemma euler (m : ℕ) :
    (harmonic m : ℝ) ≤ (∏ p ∈ (m+1).primesBelow, (1 - 1 / (p:ℝ)))⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹, map_one' := by simp
      map_mul' := fun a b => by push_cast; rw [mul_inv] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ this
  have H := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (m+1)).2
  have e : (∏ p ∈ (m+1).primesBelow, (1 - 1 / (p:ℝ)))⁻¹ = ∏ p ∈ (m+1).primesBelow, (1 - f p)⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun p _ => by change _ = (1 - (p:ℝ)⁻¹)⁻¹; rw [one_div]
  rw [e, harmonic_eq_sum_Icc]
  have hm : ∀ n ∈ Icc 1 m, n ∈ (m+1).smoothNumbers := fun n hn =>
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1 (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have := sum_le_hasSum ((Icc 1 m).attach.map
    ⟨fun n => (⟨n.1, hm n.1 n.2⟩ : (m+1).smoothNumbers), fun a b h =>
      Subtype.ext (congrArg (fun t : (m+1).smoothNumbers => (t:ℕ)) h)⟩) (fun i _ => by change 0 ≤ ((i:ℕ):ℝ)⁻¹; positivity) H
  rw [sum_map] at this
  refine le_trans (le_of_eq ?_) this
  push_cast
  exact (sum_attach (Icc 1 m) fun n : ℕ => (n:ℝ)⁻¹).symm

open Real in
/-- nt.sieves.legendre.proof, step 3: part (c). -/
theorem partC {x : ℝ} (hx : 3 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / log (log x) + 2 * x ^ log 2 := by
  have hx0 : 0 < x := by linarith
  set z := log x with hz
  have hz1 : 1 < z := by
    rw [hz, lt_log_iff_exp_lt hx0]; linarith [exp_one_lt_d9]
  set m := ⌊z⌋₊ with hm
  set T := (m+1).primesBelow with hT
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  set P := ∏ p ∈ T, p with hPdef
  have hP : Squarefree P := squarefree_prod T hTp
  have hPT : P.primeFactors = T := Nat.primeFactors_prod hTp
  have hmz : (m:ℝ) ≤ z := Nat.floor_le (by linarith)
  have hTc : T.card ≤ m := by
    have : T ⊆ Icc 1 m := fun p hp => mem_Icc.mpr
      ⟨(hTp p hp).one_lt.le, Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hp)⟩
    simpa using card_le_card this
  -- a prime is at most `z` or coprime to `P`
  have h1 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ z + S (Icc 1 ⌊x⌋₊) (fun _ => 1) P := by
    have hs : Nat.primesLE ⌊x⌋₊ ⊆ T ∪ (Icc 1 ⌊x⌋₊).filter (·.Coprime P) := by
      intro p hp
      obtain ⟨hpx, hpp⟩ := Nat.mem_primesLE.mp hp
      rw [mem_union, mem_filter, mem_Icc]
      by_cases h : p ∈ T
      · exact Or.inl h
      refine Or.inr ⟨⟨hpp.one_lt.le, hpx⟩, (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd => h ?_⟩
      rw [← hPT]
      exact Nat.mem_primeFactors.mpr ⟨hpp, hd, hP.ne_zero⟩
    have hc := (card_le_card hs).trans (card_union_le _ _)
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    have hc' : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ T.card + ((Icc 1 ⌊x⌋₊).filter (·.Coprime P)).card := by
      exact_mod_cast hc
    have : (T.card : ℝ) ≤ m := by exact_mod_cast hTc
    simp only [S, sum_const, nsmul_one]
    linarith
  -- the formula of part (b), with `g p = 1 / p` and `|r d| ≤ 1`
  have hG : ∀ d, d ∣ P → G (fun p => 1 / (p:ℝ)) d = 1 / d := by
    intro d hd
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hd)]
    simp [G]
  have h2 := partB (Icc 1 ⌊x⌋₊) (fun _ => 1) hP x (fun p => 1 / (p:ℝ))
    (fun d => A (Icc 1 ⌊x⌋₊) (fun _ => 1) d - x / d) (fun d hd => by rw [hG d hd]; ring)
  have h3 : ∑ d ∈ P.divisors, (μ d : ℝ) * (A (Icc 1 ⌊x⌋₊) (fun _ => 1) d - x / d) ≤ 2 ^ z := by
    calc _ ≤ ∑ _d ∈ P.divisors, (1:ℝ) := by
          refine sum_le_sum fun d hd => (le_abs_self _).trans ?_
          rw [abs_mul]
          refine (mul_le_mul ?_ (multiples hx0.le (Nat.pos_of_mem_divisors hd)) (abs_nonneg _)
            zero_le_one).trans (one_mul 1).le
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      _ = 2 ^ T.card := by
          rw [sum_divisors hP (fun _ => (1:ℝ)), sum_const, card_powerset, hPT]; simp
      _ ≤ (2:ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hTc
      _ ≤ 2 ^ z := by
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) hmz
  have h4 : (2:ℝ) ^ z = x ^ log 2 := by
    rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos hx0, mul_comm]
  have h5 : z ≤ 2 ^ z := by
    have : (m:ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    calc z ≤ m + 1 := (Nat.lt_floor_add_one z).le
      _ ≤ 2 ^ m := this
      _ ≤ 2 ^ z := by
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) hmz
  have h6 : x * ∏ p ∈ P.primeFactors, (1 - 1 / (p:ℝ)) ≤ x / log z := by
    have hl : 0 < log z := log_pos hz1
    have hle : log z ≤ (∏ p ∈ T, (1 - 1 / (p:ℝ)))⁻¹ :=
      (log_le_harmonic_floor z (by linarith)).trans (euler m)
    rw [hPT, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    rw [← inv_inv (∏ p ∈ T, (1 - 1 / (p:ℝ)))]
    exact inv_anti₀ hl hle
  rw [h2] at h1
  rw [← h4]
  linarith

/-- nt.sieves.legendre.proof: the three parts together. -/
theorem legendre :
    (∀ (s : Finset ℕ) (w : ℕ → ℝ) (P : ℕ), Squarefree P →
      S s w P = ∑ d ∈ P.divisors, (μ d : ℝ) * A s w d ∧
      ∀ (X : ℝ) (g r : ℕ → ℝ), (∀ d, d ∣ P → A s w d = X * G g d + r d) →
        S s w P = X * ∏ p ∈ P.primeFactors, (1 - g p) + ∑ d ∈ P.divisors, (μ d : ℝ) * r d) ∧
    ∀ x : ℝ, 3 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / Real.log (Real.log x) + 2 * x ^ Real.log 2 :=
  ⟨fun s w _ hP => ⟨partA s w hP, partB s w hP⟩, fun _ => partC⟩

end Arche.Lessons.SieveMethods.Legendre
