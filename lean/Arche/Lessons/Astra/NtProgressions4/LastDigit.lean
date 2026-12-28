import Arche.Lessons.Astra.NtProgressions4.Shared
import Arche.Developments.Treatises.Primes
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Endpoint
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.SumPrimePow
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds

/-!
`nt.progressions.eg-last-digit`. The table and finite product are integer computations
in the kernel. For the sum we bound the tail after grouping by complete periods.
-/

namespace Arche.Lessons.Astra.NtProgressions4.LastDigit

open Finset Filter Arche.Developments.Treatises Shared
open scoped Topology

/-- The four exact counts and the comparison of the two pairs in one row. -/
def Row (N a b c d : ℕ) : Prop :=
  count N 1 = a ∧ count N 3 = b ∧ count N 7 = c ∧ count N 9 = d ∧
  count N 1 + count N 9 < count N 3 + count N 7

def Table : Prop :=
  Row 100 5 7 6 5 ∧
  Row 1000 40 42 46 38 ∧
  Row 10000 306 310 308 303 ∧
  Row 100000 2387 2402 2411 2390 ∧
  Row 1000000 19617 19665 19621 19593 ∧
  Row 10000000 166104 166230 166211 166032

def checkRow (N a b c d : ℕ) : Bool :=
  let m := primeBits 10000000 3162
  tally m N 1 == a && tally m N 3 == b && tally m N 7 == c && tally m N 9 == d &&
    decide (a + d < b + c)

def checkTable : Bool :=
  checkRow 100 5 7 6 5 &&
  checkRow 1000 40 42 46 38 &&
  checkRow 10000 306 310 308 303 &&
  checkRow 100000 2387 2402 2411 2390 &&
  checkRow 1000000 19617 19665 19621 19593 &&
  checkRow 10000000 166104 166230 166211 166032

private theorem of_checkRow {N a b c d : ℕ} (hN : N ≤ 10000000)
    (h : checkRow N a b c d = true) : Row N a b c d := by
  have t := @tally_spec 10000000 3162 N
  have bound : N / 24 + 1 < 2 ^ 24 - 1 := by omega
  have eq (i : ℕ) (hi : i < 10) := t (a := i) (by decide) (by decide) hN bound hi
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, eq 1 (by decide),
    eq 3 (by decide), eq 7 (by decide), eq 9 (by decide)] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, lt⟩
  exact ⟨rfl, rfl, rfl, rfl, lt⟩

private theorem table_of_check (h : checkTable = true) : Table := by
  simp only [checkTable, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩
  exact ⟨of_checkRow (by decide) a, of_checkRow (by decide) b, of_checkRow (by decide) c,
    of_checkRow (by decide) d, of_checkRow (by decide) e, of_checkRow (by decide) f⟩

/-- The row sums count precisely the primes other than 2 and 5. This
also gives the denominator without a separate sieve calculation. -/
theorem total {N : ℕ} (hN : 5 ≤ N) :
    Nat.primeCounting N = count N 1 + count N 3 + count N 7 + count N 9 + 2 := by
  let S := Nat.primesLE N
  have digit (d : ℕ) : count N d = ∑ n ∈ S, if n % 10 = d then 1 else 0 := by
    rw [← card_filter, count]
    congr 1
    ext p
    simp only [S, mem_filter, Nat.mem_primesLE, mem_Icc]
    exact ⟨fun ⟨⟨_, h⟩, hp, hd⟩ => ⟨⟨h, hp⟩, hd⟩,
      fun ⟨⟨h, hp⟩, hd⟩ => ⟨⟨hp.one_le, h⟩, hp, hd⟩⟩
  have two : (2 : ℕ) = (∑ p ∈ S, if p = 2 then 1 else 0) +
      (∑ p ∈ S, if p = 5 then 1 else 0) := by
    simp [S, Nat.mem_primesLE, hN, show 2 ≤ N by omega, Nat.prime_two, Nat.prime_five]
  have total' : Nat.primeCounting N = ∑ _p ∈ S, 1 := by
    simp [S, Nat.primesLE_card_eq_primeCounting]
  rw [total', digit, digit, digit, digit, two]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases h2 : p = 2
  · subst p; decide
  by_cases h5 : p = 5
  · subst p; decide
  rcases Primes.last_digit (Nat.prime_of_mem_primesLE hp) h2 h5 with h | h | h | h <;>
    simp [h, h2, h5]

/-- The printed range holds whether 2 and 5 are counted in the denominator or excluded. -/
def InRange : Prop :=
  ∀ a ∈ ({1, 3, 7, 9} : Finset ℕ), ∀ d ∈ ({0, 2} : Finset ℕ),
    (count 10000000 a : ℝ) / (Nat.primeCounting 10000000 - d : ℕ) ∈
      Set.Ioo (0.2498 : ℝ) 0.2502

theorem inRange (h : Table) : InRange := by
  obtain ⟨h1, h3, h7, h9, -⟩ := h.2.2.2.2.2
  have s := total (N := 10000000) (by decide)
  rw [h1, h3, h7, h9] at s
  intro a ha d hd
  simp only [mem_insert, mem_singleton] at ha hd
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num [Set.mem_Ioo, s, h1, h3, h7, h9]

/-- At infinity the two fixed exceptions make no difference. -/
theorem shares (a : ℕ) (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) (d : ℕ) :
    Tendsto (fun x : ℝ => (count ⌊x⌋₊ a : ℝ) / (Nat.primeCounting ⌊x⌋₊ - d : ℕ))
      atTop (𝓝 (1 / 4)) := by
  have t := Nat.tendsto_primeCounting.comp (tendsto_nat_floor_atTop (α := ℝ))
  have p := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp t
  have r := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_const_nhds (x := (d : ℝ)) |>.div_atTop p)
  rw [sub_zero] at r
  have z := (Primes.share ha).div r one_ne_zero
  rw [div_one] at z
  refine z.congr' ?_
  filter_upwards [t.eventually (eventually_ge_atTop d), t.eventually (eventually_gt_atTop 0)]
    with x hx hx'
  simp only [Function.comp_apply, Pi.div_apply, count] at *
  rw [Nat.cast_sub hx]
  have px : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≠ 0 := by positivity
  rw [← div_self px, div_sub_div_same, div_div_div_cancel_right₀ px]

/-! ### The finite sum -/

private def num (k : ℕ) := 24 * (10 * k + 5)
private def den (k : ℕ) := (10 * k + 1) * (10 * k + 3) * (10 * k + 7) * (10 * k + 9)
private noncomputable def term (k : ℕ) : ℝ := (num k : ℝ) / den k
private noncomputable def prefixSum (K : ℕ) : ℝ := ∑ k ∈ range K, term k

private theorem tenTerms (χ : DirichletCharacter ℂ 10) (hχ : χ 3 = -1) (K : ℕ) :
    Primes.partialL χ (10 * K) = (prefixSum K : ℂ) := by
  rw [Primes.partial_block, prefixSum, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  have h (r : ℕ) (hr : 0 < r) : (10 * (k : ℂ) + r) ≠ 0 := by
    exact_mod_cast (show 10 * k + r ≠ 0 by omega)
  have h1 := h 1 (by decide)
  have h3 := h 3 (by decide)
  have h7 := h 7 (by decide)
  have h9 := h 9 (by decide)
  norm_num [term, num, den, hχ] at *
  field_simp
  ring

/-- Unreduced numerator and denominator of the initial blocks. -/
private def fraction : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => let t := fraction k; (t.1 * den k + num k * t.2, t.2 * den k)

private theorem fraction_spec (K : ℕ) :
    0 < (fraction K).2 ∧ prefixSum K = ((fraction K).1 : ℝ) / (fraction K).2 := by
  induction K with
  | zero => simp [fraction, prefixSum]
  | succ k ih =>
    have hd : 0 < den k := by unfold den; positivity
    obtain ⟨ht, he⟩ := ih
    rw [fraction]
    refine ⟨Nat.mul_pos ht hd, ?_⟩
    rw [show prefixSum (k+1) = prefixSum k + term k by simp [prefixSum, sum_range_succ], he, term]
    push_cast
    field_simp

private theorem initial :
    (0.645613 : ℝ) < prefixSum 256 ∧ prefixSum 256 < 0.6456135 := by
  have cert : 645613 * (fraction 256).2 < 1000000 * (fraction 256).1 ∧
      10000000 * (fraction 256).1 < 6456135 * (fraction 256).2 := by decide +kernel
  obtain ⟨hd, e⟩ := fraction_spec 256
  rw [e, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have l : 645613 * ((fraction 256).2 : ℝ) < 1000000 * (fraction 256).1 := by exact_mod_cast cert.1
  have u : 10000000 * ((fraction 256).1 : ℝ) < 6456135 * (fraction 256).2 := by exact_mod_cast cert.2
  constructor <;> linarith

private noncomputable def upper (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 2)

/-- The four nonzero terms of a block together are positive and of order k⁻³. -/
private theorem bracket (k : ℕ) (hk : 0 < k) :
    0 ≤ term k ∧ term k ≤ upper k - upper (k+1) := by
  refine ⟨by unfold term; positivity, ?_⟩
  unfold term num den upper
  push_cast
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option maxRecDepth 4096 in
private theorem sum_bound (N : ℕ) (hN : 256 ≤ N) :
    prefixSum N ∈ Set.Ioo (0.645613 : ℝ) 0.645614 := by
  have tail (K : ℕ) (hK : 256 ≤ K) :
      prefixSum 256 ≤ prefixSum K ∧ prefixSum K + upper K ≤ prefixSum 256 + upper 256 := by
    induction K, hK using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ K hK ih =>
      have b := bracket K (by omega)
      rw [show prefixSum (K+1) = prefixSum K + term K by simp [prefixSum, sum_range_succ]]
      constructor <;> linarith
  obtain ⟨h, t⟩ := tail N hN
  have u : 0 ≤ upper N := by unfold upper; positivity
  have e : upper 256 < 0.0000005 := by norm_num [upper]
  obtain ⟨hl, hu⟩ := initial
  rw [Set.mem_Ioo]
  exact ⟨hl.trans_le h, by linarith only [t, u, e, hu]⟩

/-! ### The finite product -/

def denom (p : ℕ) : ℕ :=
  if p % 10 = 1 ∨ p % 10 = 9 then p - 1
  else if p % 10 = 3 ∨ p % 10 = 7 then p + 1
  else p

def checkProduct : Bool :=
  let v := gather denom (primeBits 1000000 1000) 0 14
  decide (645659 * v.2 < 1000000 * v.1) && decide (1000000 * v.1 < 645660 * v.2)

private noncomputable def realProduct (N : ℕ) :=
  ∏ p ∈ Nat.primesLE N, (p : ℝ) / denom p

noncomputable def euler (χ : DirichletCharacter ℂ 10) (N : ℕ) :=
  ∏ p ∈ Nat.primesLE N, (1 - χ p / (p : ℂ))⁻¹

private theorem denom_pos {p : ℕ} (hp : p.Prime) : 0 < denom p := by
  have := hp.two_le
  unfold denom
  split_ifs <;> omega

private theorem denom_eq (χ : DirichletCharacter ℂ 10) (hχ : χ 3 = -1)
    {p : ℕ} (hp : p.Prime) : (denom p : ℂ) = p - χ p := by
  obtain ⟨_, h1, h2, _, h5, _, h7, _, h9, _⟩ := Primes.values χ
  by_cases a : p = 2
  · subst p; norm_num [denom, h2]
  by_cases b : p = 5
  · subst p; norm_num [denom, h5]
  rw [← ZMod.natCast_mod p 10]
  have h := hp.one_lt.le
  rcases Primes.last_digit hp a b with e | e | e | e <;>
    norm_num [denom, e, Nat.cast_sub h, h1, hχ, h7, h9]

private theorem euler_eq (χ : DirichletCharacter ℂ 10) (hχ : χ 3 = -1) (N : ℕ) :
    euler χ N = (realProduct N : ℂ) := by
  rw [euler, realProduct, Complex.ofReal_prod]
  refine prod_congr rfl fun p hp => ?_
  have h := Nat.prime_of_mem_primesLE hp
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast h.ne_zero
  push_cast
  rw [denom_eq χ hχ h, ← div_self h0, div_sub_div_same, inv_div]

private theorem quotient_bound (a b : ℕ) (hb : 0 < b) (l : 645659 * b < 1000000 * a)
    (u : 1000000 * a < 645660 * b) :
    (a : ℝ) / b ∈ Set.Ioo (0.645659 : ℝ) 0.645660 := by
  rw [Set.mem_Ioo, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have l' : 645659 * (b : ℝ) < 1000000 * a := by exact_mod_cast l
  have u' : 1000000 * (a : ℝ) < 645660 * b := by exact_mod_cast u
  constructor <;> linarith

private theorem product_bound (h : checkProduct = true) :
    realProduct 1000000 ∈ Set.Ioo (0.645659 : ℝ) 0.645660 := by
  have e := gather_primes denom (N := 1000000) (K := 1000) (k := 14)
    (by decide) (by decide) (by decide)
  rw [← prod_mk_prod] at e
  simp only [checkProduct, e, Bool.and_eq_true, decide_eq_true_eq] at h
  have hb : 0 < ∏ p ∈ Nat.primesLE 1000000, denom p :=
    prod_pos fun p hp => denom_pos (Nat.prime_of_mem_primesLE hp)
  rw [realProduct, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  exact quotient_bound _ _ hb h.1 h.2

/-! ### The two ordered limits -/

noncomputable def series (χ : DirichletCharacter ℂ 10) (N : ℕ) :=
  ∑ n ∈ Icc 1 N, χ n / (n : ℂ)

theorem series_eq (χ : DirichletCharacter ℂ 10) (N : ℕ) :
    series χ N = Primes.partialL χ N := by
  symm
  exact sum_bij (fun i _ => i + 1)
    (fun i hi => mem_Icc.mpr ⟨by omega, mem_range.mp hi⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun n hn => by
      obtain ⟨h, h'⟩ := mem_Icc.mp hn
      exact ⟨n-1, mem_range.mpr (by omega), by omega⟩)
    (fun _ _ => rfl)

private theorem nonprincipal {χ : DirichletCharacter ℂ 10} (hχ : χ 3 = -1) : χ ≠ 1 := by
  rintro rfl
  rw [MulChar.one_apply (by decide : IsUnit (3 : ZMod 10))] at hχ
  norm_num at hχ

/-- The gap is negligible relative to the count of primes. This is compatible
with every one of the six strict inequalities in the table. -/
theorem relative_gap :
    Tendsto (fun x : ℝ =>
      ((count ⌊x⌋₊ 3 : ℝ) + count ⌊x⌋₊ 7 - (count ⌊x⌋₊ 1 + count ⌊x⌋₊ 9)) /
        Nat.primeCounting ⌊x⌋₊) atTop (𝓝 0) := by
  have t := ((Primes.share (a := 3) (by decide)).add (Primes.share (a := 7) (by decide))).sub
    ((Primes.share (a := 1) (by decide)).add (Primes.share (a := 9) (by decide)))
  simpa only [count, ← add_div, ← sub_div, sub_self] using t

/-- The finite values are real and their first six digits after the decimal point
are as printed. The inequalities bound the values, with no rounding convention. -/
def FiniteValues (χ : DirichletCharacter ℂ 10) : Prop :=
  ∃ s p : ℝ, series χ 1000000 = (s : ℂ) ∧ euler χ 1000000 = (p : ℂ) ∧
    s ∈ Set.Ioo (0.645613 : ℝ) 0.645614 ∧ p ∈ Set.Ioo (0.645659 : ℝ) 0.645660

private theorem finiteValues (χ : DirichletCharacter ℂ 10) (hχ : χ 3 = -1)
    (hc : checkProduct = true) : FiniteValues χ := by
  refine ⟨prefixSum 100000, realProduct 1000000, ?_, euler_eq χ hχ _, sum_bound _ (by decide),
    product_bound hc⟩
  rw [series_eq]
  exact tenTerms χ hχ 100000

/-- Apply the endpoint theorem to the character and to the coefficients of the
Euler logarithm. In the latter sum the cutoff is on prime powers. The discarded
tails of the individual logarithms vanish in total as the cutoff grows. -/
private theorem limits (χ : DirichletCharacter ℂ 10) (hχ : χ 3 = -1) :
    Tendsto (series χ) atTop (𝓝 (DirichletCharacter.LFunction χ 1)) ∧
    Tendsto (euler χ) atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  have hn := nonprincipal hχ
  constructor
  · apply TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one
      (a := fun n => χ n) (M := 1) (fun n _ => χ.norm_le_one n)
      isOpen_univ (Set.subset_univ _) (DirichletCharacter.differentiable_LFunction hn).differentiableOn
    intro s hs
    rw [χ.LFunction_eq_LSeries hs]
    exact (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  obtain ⟨Ω, hΩ, hline, F, hF, hexp, hcoeff⟩ := χ.exists_differentiableOn_exp_eq_LFunction hn
  let C (N : ℕ) := ∑ n ∈ Icc 1 N, χ.eulerLogCoeff n / n
  let P (N : ℕ) := ∑ p ∈ Nat.primesLE N, Complex.log (1 - χ p / (p : ℂ))⁻¹
  have tc : Tendsto C atTop (𝓝 (F 1)) :=
    TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one
      (fun n _ => χ.norm_eulerLogCoeff_le_one n) hΩ hline hF hcoeff
  have tail : Tendsto (fun N : ℕ =>
      2 * ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ (p.log N + 1))⁻¹) atTop (𝓝 0) := by
    simpa using Nat.tendsto_sum_primesLE_inv_pow_log_succ.const_mul 2
  have err : Tendsto (fun N => P N - C N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) tail
    dsimp only [P, C]
    rw [Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log (f := fun n => χ.eulerLogCoeff n / n)
      (fun _ h => by rw [χ.eulerLogCoeff_eq_zero_of_not_isPrimePow h, zero_div]),
      ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
    have pp := Nat.prime_of_mem_primesLE hp
    have e : (∑ k ∈ Icc 1 (p.log N), χ.eulerLogCoeff (p ^ k) / ↑(p ^ k : ℕ)) =
        ∑ k ∈ Icc 1 (p.log N), (χ p / (p : ℂ)) ^ k / k := by
      refine sum_congr rfl fun k _ => ?_
      rw [χ.eulerLogCoeff_prime_pow pp, Nat.cast_pow, div_pow]
      ring
    rw [e]
    exact Complex.norm_log_one_sub_div_inv_sub_sum_Icc_le pp.two_le (χ.norm_le_one p) _
  have tp : Tendsto P atTop (𝓝 (F 1)) := by
    simpa only [zero_add, sub_add_cancel] using err.add tc
  rw [← hexp 1 (hline (by simp))]
  refine ((Complex.continuous_exp.tendsto _).comp tp).congr fun N => ?_
  simp only [Function.comp_apply, P, Complex.exp_sum, euler]
  refine prod_congr rfl fun p hp => Complex.exp_log (inv_ne_zero ?_)
  exact Complex.one_sub_div_natCast_ne_zero (Nat.prime_of_mem_primesLE hp).one_lt (χ.norm_le_one p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedTable : checkTable = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedProduct : checkProduct = true := by decide +kernel

/-- The last digits of the primes, `nt.progressions.eg-last-digit`. The two
denominators count all primes and all except 2 and 5, respectively. -/
theorem certificate :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
      p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9) ∧
    Table ∧ InRange ∧ Nat.totient 10 = 4 ∧
    (∀ a ∈ ({1, 3, 7, 9} : Finset ℕ), ∀ d ∈ ({0, 2} : Finset ℕ),
      Tendsto (fun x : ℝ => (count ⌊x⌋₊ a : ℝ) / (Nat.primeCounting ⌊x⌋₊ - d : ℕ))
        atTop (𝓝 (1 / 4))) ∧
    Tendsto (fun x : ℝ =>
      ((count ⌊x⌋₊ 3 : ℝ) + count ⌊x⌋₊ 7 - (count ⌊x⌋₊ 1 + count ⌊x⌋₊ 9)) /
        Nat.primeCounting ⌊x⌋₊) atTop (𝓝 0) ∧
    ∃! χ : DirichletCharacter ℂ 10, χ 1 = 1 ∧ χ 9 = 1 ∧ χ 3 = -1 ∧ χ 7 = -1 ∧
      FiniteValues χ ∧ Tendsto (series χ) atTop (𝓝 (DirichletCharacter.LFunction χ 1)) ∧
      Tendsto (euler χ) atTop (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  have rows := table_of_check checkedTable
  refine ⟨fun _ => Primes.last_digit, rows, inRange rows, by decide,
    fun a ha d _ => shares a ha d, relative_gap, ?_⟩
  obtain ⟨χ, hχ, unique⟩ := Primes.the_four.2 (-1) (by simp)
  obtain ⟨-, h1, h7, h9⟩ := Primes.the_four.1 χ
  exact ⟨χ, ⟨h1, by rw [h9, hχ]; norm_num, hχ, by rw [h7, hχ]; norm_num,
    finiteValues χ hχ checkedProduct, limits χ hχ⟩, fun φ hφ => unique φ hφ.2.2.1⟩

end Arche.Lessons.Astra.NtProgressions4.LastDigit
