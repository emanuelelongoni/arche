import Mathlib
import Arche.Lessons.AnalyticPrimes.Shared

/-! Steps 2 and 3 of nt.analytic.l-one.proof-by-counting-divisors. The proof is finished in
`LOneDivisors.lean`. -/

namespace Arche.Lessons.AnalyticPrimes.DivisorSums
open ArithmeticFunction Filter
open scoped ComplexOrder Topology

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

lemma divisorSum (n : ℕ) :
    χ.zetaMul n = ∑ d ∈ n.divisors, χ d := by
  simp only [DirichletCharacter.zetaMul, coe_zeta_mul_apply]
  apply Finset.sum_congr rfl
  intro d hd
  simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']

private lemma localSum (h : χ.IsQuadratic) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    0 ≤ χ.zetaMul (p^e) ∧ (Even e → 1 ≤ χ.zetaMul (p^e)) := by
  rw [divisorSum, Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow, map_pow]
  rcases h p with H | H | H
  · rw [Finset.sum_range_succ']
    simp [H, pow_succ]
  · simp only [H, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ⟨Nat.cast_nonneg _, fun _ => by exact_mod_cast Nat.succ_pos e⟩
  · simp only [H, neg_one_geom_sum]
    by_cases he : Even e <;> simp [Nat.even_add_one, he]

lemma coefficients (h : χ.IsQuadratic) :
    (∀ n, 0 ≤ χ.zetaMul n) ∧ (∀ k : ℕ, 0 < k → 1 ≤ χ.zetaMul (k^2)) := by
  have mult : χ.zetaMul.IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)
  constructor
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [mult.multiplicative_factorization χ.zetaMul hn]
    exact Finset.prod_nonneg fun p hp => (localSum χ h (Nat.prime_of_mem_primeFactors hp) _).1
  intro k hk
  rw [mult.multiplicative_factorization _ (pow_ne_zero 2 hk.ne')]
  refine Finset.one_le_prod₀ ?_
  intro p hp
  apply (localSum χ h (Nat.prime_of_mem_primeFactors hp) _).2
  simp [Nat.factorization_pow, two_mul]

/-- nt.analytic.l-one.proof-by-counting-divisors, step 2. Squares alone
force the weighted divisor sums to grow without bound. -/
theorem squareGrowth (h : χ.IsQuadratic) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (χ.zetaMul n).re / Real.sqrt n) atTop atTop := by
  obtain ⟨pos, sq⟩ := coefficients χ h
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨m, hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop B)).exists
  filter_upwards [eventually_ge_atTop (m^2)] with N hN
  let f := fun i : ℕ => (i+1)^2
  have inj : Function.Injective f := by
    intro i j e
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) e
    omega
  have sub : (Finset.range m).image f ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by unfold f; exact Nat.one_le_pow _ _ (by omega),
      (Nat.pow_le_pow_left (Finset.mem_range.mp hi) 2).trans hN⟩
  refine hm.trans (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f := fun n => (χ.zetaMul n).re / Real.sqrt n)
    (fun n _ _ => div_nonneg (Complex.nonneg_iff.mp (pos n)).1 (Real.sqrt_nonneg _))))
  rw [Finset.sum_image inj.injOn]
  apply Finset.sum_le_sum
  intro i _
  simp only [f, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.sqrt_sq (show 0 ≤ (i : ℝ)+1 by positivity)]
  exact div_le_div_of_nonneg_right (Complex.le_def.mp (sq (i+1) (by omega))).1 (by positivity)

open Complex
noncomputable section

/-- The partial sums of the inverse square roots. -/
def R (n : ℕ) : ℝ := ∑ e ∈ Finset.Ioc 0 n, 1 / √(e : ℝ)

private lemma R_succ (n : ℕ) : R (n+1) = R n + 1 / √((n : ℝ)+1) := by
  rw [R, Finset.sum_Ioc_succ_top (Nat.zero_le n), R]; push_cast; rfl

private lemma step (n : ℕ) : 1 / √((n : ℝ)+1) ≤ 2 * (√((n : ℝ)+1) - √n) ∧
    2 * (√((n : ℝ)+1+1) - √((n : ℝ)+1)) ≤ 1 / √((n : ℝ)+1) := by
  have p : 0 < √((n : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have a := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity)
  have b := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have c := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1+1 by positivity)
  constructor
  · rw [div_le_iff₀ p]
    nlinarith [sq_nonneg (√((n : ℝ)+1) - √n)]
  · rw [le_div_iff₀ p]
    nlinarith [sq_nonneg (√((n : ℝ)+1+1) - √((n : ℝ)+1))]

lemma R_le (n : ℕ) : R n ≤ 2 * √n := by
  induction n with
  | zero => simp [R]
  | succ n ih => rw [R_succ]; push_cast; linarith [(step n).1]

/-- nt.analytic.l-one.proof-by-counting-divisors, step 3, the elementary estimate for the
sum of the inverse square roots. -/
theorem rootSum : ∃ c : ℝ, ∀ u : ℝ, 1 ≤ u → |R ⌊u⌋₊ - 2 * √u - c| ≤ 2 / √u := by
  let hi : ℕ → ℝ := fun n => R n - 2 * √n
  let lo : ℕ → ℝ := fun n => R n - 2 * √((n : ℝ)+1)
  have mh : Antitone hi := antitone_nat_of_succ_le fun n => by
    simp only [hi, R_succ]; push_cast; linarith [(step n).1]
  have ml : Monotone lo := monotone_nat_of_le_succ fun n => by
    simp only [lo, R_succ]; push_cast; linarith [(step n).2]
  have lh (n : ℕ) : lo n ≤ hi n := by
    simp only [lo, hi]
    linarith [Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ)+1 by linarith)]
  have cross (m n : ℕ) : lo m ≤ hi n :=
    (ml (le_max_left m n)).trans ((lh _).trans (mh (le_max_right m n)))
  refine ⟨⨆ n, lo n, fun u hu => ?_⟩
  set n := ⌊u⌋₊
  have c1 : lo n ≤ ⨆ n, lo n := le_ciSup ⟨hi 0, by rintro _ ⟨m, rfl⟩; exact cross m 0⟩ n
  have c2 : ⨆ n, lo n ≤ hi n := ciSup_le fun m => cross m n
  have hn : 1 ≤ n := Nat.one_le_floor_iff _ |>.mpr hu
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have f1 : (n : ℝ) ≤ u := Nat.floor_le (by linarith)
  have f2 : u ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one u).le
  have r1 := Real.sqrt_le_sqrt f1
  have r2 := Real.sqrt_le_sqrt f2
  have pu : 0 < √u := Real.sqrt_pos.mpr (by linarith)
  have pn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have gap : 2 * (√((n : ℝ)+1) - √n) ≤ 2 / √u := by
    rw [le_div_iff₀ pu]
    have a := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity)
    have b := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
    have r3 : 0 ≤ √((n : ℝ)+1) - √n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left r2 r3]
  simp only [lo, hi] at c1 c2
  rw [abs_le]
  constructor <;> linarith

private lemma tail [NeZero q] (h : χ ≠ 1) (g : ℕ → ℝ)
    (anti : ∀ m n, 0 < m → m ≤ n → g n ≤ g m) (pos : ∀ n, 0 ≤ g n) (M K : ℕ) :
    ‖∑ d ∈ Finset.Ioc M K, (g d : ℂ) * χ d‖ ≤ 2 * q * g (M+1) := by
  have := Shared.abel χ h (fun i => g (M+1+i))
    (fun i j hij => anti _ _ (by omega) (by omega)) (fun _ => pos _) M (K-M)
  convert this using 2
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
  rw [Nat.add_sub_add_right]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  push_cast; ring

private lemma value_tail [NeZero q] (h : χ ≠ 1) (Y : ℕ) :
    ‖Shared.value χ 1 - ∑ d ∈ Finset.Ioc 0 Y, ((1 / (d : ℝ) : ℝ) : ℂ) * χ d‖
      ≤ 2 * q * (1 / ((Y+1 : ℕ) : ℝ)) := by
  have t : Tendsto (fun K : ℕ => ∑ d ∈ Finset.Ioc 0 K, ((1 / (d : ℝ) : ℝ) : ℂ) * χ d)
      atTop (𝓝 (Shared.value χ 1)) := by
    refine (Shared.value_one χ h).congr fun K => ?_
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right,
      Nat.sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rw [add_comm (1 : ZMod q), add_comm (1 : ℂ)]
    ring
  refine le_of_tendsto (t.sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop Y] with K hK
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le Y) hK, add_sub_cancel_left]
  exact tail χ h (fun d => 1 / (d : ℝ))
    (fun m n hm hmn => one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn))
    (fun n => by positivity) Y K

/-- The weighted character and the weight, as arithmetic functions. -/
private def F : ArithmeticFunction ℂ := ⟨fun d => ((1 / √(d : ℝ) : ℝ) : ℂ) * χ d, by simp⟩
private def E : ArithmeticFunction ℂ := ⟨fun d => ((1 / √(d : ℝ) : ℝ) : ℂ), by simp⟩

private lemma weighted (n : ℕ) : χ.zetaMul n / ((√(n : ℝ) : ℝ) : ℂ) = (F χ * E) n := by
  rw [divisorSum, ← Nat.sum_divisorsAntidiagonal (fun a _ => χ a), ArithmeticFunction.mul_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ hab
  have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
  simp only at e
  subst e
  change _ = ((1 / √(a : ℝ) : ℝ) : ℂ) * χ a * ((1 / √(b : ℝ) : ℝ) : ℂ)
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
  push_cast
  ring

/-- nt.analytic.l-one.proof-by-counting-divisors, step 3, the pairs d e ≤ x split at √x. -/
private lemma splitPairs (N Y : ℕ) (hY : Y ≤ N) (hN : N < (Y+1)*(Y+1)) :
    ∑ n ∈ Finset.Ioc 0 N, χ.zetaMul n / ((√(n : ℝ) : ℝ) : ℂ) =
      (∑ d ∈ Finset.Ioc 0 Y, F χ d * ((R (N/d) : ℝ) : ℂ)) +
      ∑ e ∈ Finset.Ioc 0 Y, E e * ∑ d ∈ Finset.Ioc Y (N/e), F χ d := by
  have r (n : ℕ) : ∑ m ∈ Finset.Ioc 0 n, E m = ((R n : ℝ) : ℂ) := by
    rw [R, ofReal_sum]; rfl
  simp_rw [weighted, sum_Ioc_mul_eq_sum_sum]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le Y) hY]
  congr 1
  · exact Finset.sum_congr rfl fun d _ => by rw [r]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.Ioc 0 Y) (s' := fun e => Finset.Ioc Y (N/e))]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  intro d e
  simp only [Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rw [Nat.le_div_iff_mul_le (by omega)] at h4
    refine ⟨⟨h1, (Nat.le_div_iff_mul_le h3).mpr (by rwa [mul_comm])⟩, h3, ?_⟩
    by_contra hc
    exact absurd (Nat.mul_le_mul (show Y+1 ≤ e by omega) (show Y+1 ≤ d by omega)) (by omega)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, h3, ?_⟩
    rw [Nat.le_div_iff_mul_le h3] at h2
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])

/-- nt.analytic.l-one.proof-by-counting-divisors, step 3. The weighted divisor sum is
twice the root of x times the value at one, up to a bounded error. -/
theorem divisorAsymptotic [NeZero q] (h : χ ≠ 1) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, χ.zetaMul n / ((√(n : ℝ) : ℝ) : ℂ) -
      2 * ((√x : ℝ) : ℂ) * Shared.value χ 1‖ ≤ C := by
  obtain ⟨c, hc⟩ := rootSum
  refine ⟨4*q + |c| * (2*q) + 2 + 4*q, fun x hx => ?_⟩
  set y := √x with hy
  have y1 : 1 ≤ y := Real.one_le_sqrt.mpr hx
  have yy : y * y = x := Real.mul_self_sqrt (by linarith)
  set Y := ⌊y⌋₊ with hYd
  have Yy : (Y : ℝ) ≤ y := Nat.floor_le (by linarith)
  have yY : y < Y + 1 := Nat.lt_floor_add_one y
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have YN : Y ≤ ⌊x⌋₊ := Nat.floor_mono (by nlinarith)
  have NY : ⌊x⌋₊ < (Y+1)*(Y+1) := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    nlinarith
  rw [splitPairs χ _ _ YN NY]
  let ε : ℕ → ℝ := fun d => R (⌊x⌋₊ / d) - 2 * √(x/d) - c
  have hε (d : ℕ) (hd : d ∈ Finset.Ioc 0 Y) : |ε d| ≤ 2 * √(d : ℝ) / y := by
    obtain ⟨d0, dY⟩ := Finset.mem_Ioc.mp hd
    have d0' : (0 : ℝ) < d := by exact_mod_cast d0
    have dy : (d : ℝ) ≤ y := le_trans (by exact_mod_cast dY) Yy
    have := hc (x/d) ((le_div_iff₀ d0').mpr (by nlinarith))
    rw [Nat.floor_div_natCast, Real.sqrt_div (by linarith)] at this
    simp only [ε]
    rw [Real.sqrt_div (by linarith)]
    refine this.trans (le_of_eq ?_)
    rw [← hy, div_div_eq_mul_div]
  have A : ∑ d ∈ Finset.Ioc 0 Y, F χ d * ((R (⌊x⌋₊ / d) : ℝ) : ℂ) =
      2 * (y : ℂ) * (∑ d ∈ Finset.Ioc 0 Y, ((1 / (d : ℝ) : ℝ) : ℂ) * χ d) +
      (c : ℂ) * (∑ d ∈ Finset.Ioc 0 Y, ((1 / √(d : ℝ) : ℝ) : ℂ) * χ d) +
      ∑ d ∈ Finset.Ioc 0 Y, F χ d * (ε d : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have d0' : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
    have e : 1 / (d : ℝ) = 1 / √(d : ℝ) * (1 / √(d : ℝ)) := by
      rw [one_div_mul_one_div_rev, Real.mul_self_sqrt d0'.le]
    change ((1 / √(d : ℝ) : ℝ) : ℂ) * χ d * _ = _ + _ + ((1 / √(d : ℝ) : ℝ) : ℂ) * χ d * _
    simp only [ε, e]
    rw [Real.sqrt_div (by linarith), ← hy]
    push_cast
    ring
  have b1 : ‖2 * (y : ℂ) * (∑ d ∈ Finset.Ioc 0 Y, ((1 / (d : ℝ) : ℝ) : ℂ) * χ d) -
      2 * (y : ℂ) * Shared.value χ 1‖ ≤ 4 * q := by
    rw [← mul_sub, norm_mul, norm_sub_rev, norm_mul, Complex.norm_of_nonneg (by linarith),
      Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (value_tail χ h Y) (by linarith)).trans ?_
    push_cast
    rw [mul_one_div, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have root (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) : 1 / √(n : ℝ) ≤ 1 / √(m : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hm))
      (Real.sqrt_le_sqrt (by exact_mod_cast hmn))
  have T := tail χ h (fun d => 1 / √(d : ℝ)) root (fun n => by positivity)
  have b2 : ‖(c : ℂ) * (∑ d ∈ Finset.Ioc 0 Y, ((1 / √(d : ℝ) : ℝ) : ℂ) * χ d)‖ ≤ |c| * (2*q) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa using T 0 Y) (abs_nonneg c)
  have b3 : ‖∑ d ∈ Finset.Ioc 0 Y, F χ d * (ε d : ℂ)‖ ≤ 2 := by
    refine (norm_sum_le_of_le (n := fun _ => 2 / y) _ fun d hd => ?_).trans ?_
    · have d0' : (0 : ℝ) < √(d : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (Finset.mem_Ioc.mp hd).1)
      change ‖((1 / √(d : ℝ) : ℝ) : ℂ) * χ d * _‖ ≤ _
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity), norm_real, Real.norm_eq_abs]
      calc _ ≤ 1 / √(d : ℝ) * 1 * (2 * √(d : ℝ) / y) := by
            gcongr
            · exact χ.norm_le_one _
            · exact hε d hd
        _ = 2 / y := by field_simp
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero, mul_div_assoc',
        div_le_iff₀ (by linarith)]
      linarith
  have b4 : ‖∑ e ∈ Finset.Ioc 0 Y, E e * ∑ d ∈ Finset.Ioc Y (⌊x⌋₊/e), F χ d‖ ≤ 4 * q := by
    have pY : 0 < √((Y+1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    refine (norm_sum_le_of_le (E := ℂ) (Finset.Ioc 0 Y)
      (f := fun e => DivisorSums.E e * ∑ d ∈ Finset.Ioc Y (⌊x⌋₊/e), F χ d)
      (n := fun e => 1 / √(e : ℝ) * (2 * q * (1 / √((Y+1 : ℕ) : ℝ)))) fun e _ => ?_).trans ?_
    · rw [norm_mul]
      change ‖((1 / √(e : ℝ) : ℝ) : ℂ)‖ * _ ≤ _
      rw [Complex.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (T Y _) (by positivity)
    · rw [← Finset.sum_mul, ← R]
      have r := (R_le Y).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (show (Y : ℝ) ≤ ((Y+1 : ℕ) : ℝ) by push_cast; linarith)) (by norm_num))
      rw [mul_one_div, mul_div_assoc', div_le_iff₀ pY]
      nlinarith [mul_le_mul_of_nonneg_right r (show 0 ≤ 2 * (q : ℝ) by positivity)]
  rw [A]
  set a1 := 2 * (y : ℂ) * (∑ d ∈ Finset.Ioc 0 Y, ((1 / (d : ℝ) : ℝ) : ℂ) * χ d)
  set a2 := (c : ℂ) * (∑ d ∈ Finset.Ioc 0 Y, ((1 / √(d : ℝ) : ℝ) : ℂ) * χ d)
  set a3 := ∑ d ∈ Finset.Ioc 0 Y, F χ d * (ε d : ℂ)
  set a4 := ∑ e ∈ Finset.Ioc 0 Y, E e * ∑ d ∈ Finset.Ioc Y (⌊x⌋₊/e), F χ d
  set v := 2 * (y : ℂ) * Shared.value χ 1
  rw [show a1 + a2 + a3 + a4 - v = (a1 - v) + a2 + a3 + a4 by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)

end
end Arche.Lessons.AnalyticPrimes.DivisorSums
