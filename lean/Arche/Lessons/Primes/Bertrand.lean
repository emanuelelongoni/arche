import Mathlib
import Arche.Lessons.Primes.CentralBinomial
namespace Arche.Lessons.Primes.Bertrand
open Nat Finset CentralBinomial
open scoped Real

lemma chain (n : ℕ) (hn : 1 ≤ n) (hs : n < 512) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n := by
  by_cases h2 : n < 2
  · exact ⟨2, by norm_num, h2, by omega⟩
  by_cases h3 : n < 3
  · exact ⟨3, by norm_num, h3, by omega⟩
  by_cases h5 : n < 5
  · exact ⟨5, by norm_num, h5, by omega⟩
  by_cases h7 : n < 7
  · exact ⟨7, by norm_num, h7, by omega⟩
  by_cases h13 : n < 13
  · exact ⟨13, by norm_num, h13, by omega⟩
  by_cases h23 : n < 23
  · exact ⟨23, by norm_num, h23, by omega⟩
  by_cases h43 : n < 43
  · exact ⟨43, by norm_num, h43, by omega⟩
  by_cases h83 : n < 83
  · exact ⟨83, by norm_num, h83, by omega⟩
  by_cases h163 : n < 163
  · exact ⟨163, by norm_num, h163, by omega⟩
  by_cases h317 : n < 317
  · exact ⟨317, by norm_num, h317, by omega⟩
  exact ⟨631, by norm_num, by omega, by omega⟩

lemma productBound (n : ℕ) (hn : 512 ≤ n)
    (gap : ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n) :
    (2*n).choose n ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) := by
  let c := (2*n).choose n
  let s := c.primeFactors
  let r := Nat.sqrt (2*n)
  have cut (p : ℕ) (h : p ∈ s) : p ≤ 2*n/3 := by
    obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp h
    have hu : p ≤ 2*n := by
      apply hp.dvd_factorial.mp
      rw [← choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    have hl : p ≤ n := le_of_not_gt fun h' => gap ⟨p,hp,h',hu⟩
    have hne : c.factorization p ≠ 0 := Finsupp.mem_support_iff.mp h
    by_contra! h'
    exact hne ((central (n := n) (by omega) hp).2.2.2 (by omega) (by omega) hl)
  let a := s.filter (fun p => p ≤ r)
  let b := s.filter (fun p => ¬ p ≤ r)
  have ha : a.card ≤ r := by
    have sub : a ⊆ Icc 1 r := by
      intro p h
      obtain ⟨hs,hr⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(mem_primeFactors.mp hs).1.pos,hr⟩
    simpa using card_le_card sub
  have small : (∏ p ∈ a, p ^ c.factorization p) ≤ (2*n)^r := by
    calc
      _ ≤ ∏ _p ∈ a, 2*n := prod_le_prod fun p h =>
        (central (n := n) (by omega) (mem_primeFactors.mp (mem_filter.mp h).1).1).2.1
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) ha
  have large : (∏ p ∈ b, p ^ c.factorization p) ≤ 4^(2*n/3) := by
    calc
      _ ≤ ∏ p ∈ b, p := by
        apply prod_le_prod
        intro p h
        obtain ⟨hs,hr⟩ := mem_filter.mp h
        have hp := (mem_primeFactors.mp hs).1
        have hsq : 2*n < p^2 := by rw [sq]; exact lt_of_not_ge (mt Nat.le_sqrt.mpr hr)
        simpa using Nat.pow_le_pow_right hp.pos
          ((central (n := n) (by omega) hp).2.2.1 hsq)
      _ ≤ primorial (2*n/3) := by
        apply prod_le_prod_of_subset_of_one_le
        · intro p h
          have hs := (mem_filter.mp h).1
          exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cut p hs)),
            (mem_primeFactors.mp hs).1⟩
        · exact fun p h _ => (mem_filter.mp h).2.pos
      _ ≤ _ := chebyshev _
  have eq : (∏ p ∈ a, p ^ c.factorization p) * (∏ p ∈ b, p ^ c.factorization p) = c :=
    (prod_filter_mul_prod_filter_not s (fun p => p ≤ r) (fun p => p ^ c.factorization p)).trans
      (Nat.prod_factorization_pow_eq_self (show c ≠ 0 from (choose_pos (by omega)).ne'))
  exact eq.symm.le.trans (Nat.mul_le_mul small large)

lemma realBound (n : ℕ) (hn : 512 ≤ n)
    (gap : ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n) :
    ((2*n).choose n : ℝ) ≤ (2*(n:ℝ))^Real.sqrt (2*n) * (4:ℝ)^(2*(n:ℝ)/3) := by
  have h : (512:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (Nat.sqrt (2*n) : ℝ) ≤ Real.sqrt (2*n) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le (2*n)
  have ht : (↑(2*n/3 : ℕ) : ℝ) ≤ 2*(n:ℝ)/3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (2*n) 3
  have a := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*(n:ℝ) by linarith) hs
  have b := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) ht
  rw [Real.rpow_natCast] at a b
  apply le_trans _ (mul_le_mul a b (by positivity) (by positivity))
  exact_mod_cast productBound n hn gap

lemma logarithms (n : ℕ) (hn : 512 ≤ n)
    (gap : ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n) :
    let y := Real.sqrt (2*n)
    32 ≤ y ∧ y^2/3 ≤ 2*(1+y)*(Real.log y / Real.log 2) := by
  let y := Real.sqrt (2*n)
  have hn' : (512:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 32 ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  have hy' : 0 < y := by linarith
  have he : y^2 = 2*n := Real.sq_sqrt (by positivity)
  have hx : 0 < 2*(n:ℝ) := by linarith
  have hl : (4:ℝ)^n ≤ 2*(n:ℝ)*((2*n).choose n : ℝ) := by
    exact_mod_cast lower n (by omega)
  have h := Real.log_le_log (by positivity) (hl.trans
    (mul_le_mul_of_nonneg_left (realBound n hn gap) hx.le))
  rw [Real.log_pow, Real.log_mul hx.ne' (by positivity),
    Real.log_mul (x := (2*(n:ℝ))^Real.sqrt (2*n)) (by positivity) (by positivity), Real.log_rpow hx,
    Real.log_rpow (by norm_num : (0:ℝ) < 4)] at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow 2 2 using 1; norm_num
  have h2 : Real.log (2*n) = 2 * Real.log y := by
    rw [← he, Real.log_pow]; norm_num
  change (n:ℝ) * Real.log 4 ≤ Real.log (2*n) +
    (y * Real.log (2*n) + 2*n/3 * Real.log 4) at h
  rw [h4,h2] at h
  refine ⟨hy, ?_⟩
  change y^2/3 ≤ 2*(1+y)*(Real.log y / Real.log 2)
  rw [he, ← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith

lemma logBound (y : ℝ) (hy : 32 ≤ y) : Real.log y / Real.log 2 ≤ 5*y/32 := by
  let u := y/32
  have hu : 1 ≤ u := by unfold u; linarith
  have hu' : 0 < u := by linarith
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    convert Real.log_pow 2 5 using 1; norm_num
  have hsum : Real.log y = 5 * Real.log 2 + Real.log u := by
    calc
      _ = Real.log (32*u) := by unfold u; ring_nf
      _ = _ := by rw [Real.log_mul (by norm_num) hu'.ne', h32]
  have tangent := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu'] at tangent
  have half : 1/2 < Real.log 2 := by
    have e : Real.exp 1 < 2^2 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos _) e
    rw [Real.log_exp, Real.log_pow] at h
    norm_num at h
    linarith
  have hlog : Real.log u / Real.log 2 ≤ 2*(u-1) := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    nlinarith
  rw [hsum, add_div, mul_div_cancel_right₀ _ (by linarith : Real.log 2 ≠ 0)]
  change 5 + Real.log u / Real.log 2 ≤ 5*y/32
  unfold u at *
  linarith

/-- nt.primes.bertrand.proof -/
theorem bertrand (n : ℕ) (hn : 1 ≤ n) : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n := by
  by_cases hs : n < 512
  · exact chain n hn hs
  by_contra gap
  let y := Real.sqrt (2*n)
  obtain ⟨hy,h⟩ := logarithms n (by omega) gap
  have h' : y^2/3 ≤ 2*(1+y)*(5*y/32) :=
    h.trans (mul_le_mul_of_nonneg_left (logBound y hy) (by positivity))
  have small : y ≤ 15 := by
    apply le_of_mul_le_mul_left _ (show 0 < y by exact lt_of_lt_of_le (by norm_num) hy)
    linarith
  exact absurd (le_trans hy small) (by norm_num)

/-- x.nt.primes.factorial-square.solution -/
theorem factorialPower (n k : ℕ) (hk : 2 ≤ k) :
    (∃ z : ℤ, (n ! : ℤ) = z^k) ↔ n = 0 ∨ n = 1 := by
  by_cases h : n = 0 ∨ n = 1
  · refine iff_of_true ⟨1, ?_⟩ h
    rcases h with rfl | rfl <;> simp
  obtain ⟨p,hp,hl,hu⟩ := bertrand (n/2) (by omega)
  have rangeP : p ≤ n ∧ n < 2*p := by omega
  have once : (n !).factorization p = 1 := by
    have hd : n/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [Legendre.strip hp, hd]
    simp
  refine iff_of_false ?_ h
  rintro ⟨z,hz⟩
  have he := congrArg Int.natAbs hz
  rw [Int.natAbs_pow, Int.natAbs_natCast] at he
  rw [he, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at once
  exact absurd (Nat.eq_one_of_dvd_one (show k ∣ 1 from ⟨_, once.symm⟩)) (by omega)

/-- x.nt.primes.factorial-square.solution, parts (a) and (b). -/
theorem factorialSquare (n : ℕ) :
    ((∃ z : ℤ, (n ! : ℤ) = z^2) ↔ n = 0 ∨ n = 1) ∧
    ((∃ k : ℕ, 2 ≤ k ∧ ∃ z : ℤ, (n ! : ℤ) = z^k) ↔ n = 0 ∨ n = 1) := by
  have square := factorialPower n 2 le_rfl
  refine ⟨square, ?_, fun h => ⟨2, le_rfl, square.mpr h⟩⟩
  rintro ⟨k,hk,hz⟩
  exact (factorialPower n k hk).mp hz

end Arche.Lessons.Primes.Bertrand
