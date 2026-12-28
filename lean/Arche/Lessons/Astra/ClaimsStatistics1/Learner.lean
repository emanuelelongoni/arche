import Mathlib

/-! Winning shares for the adaptive learner, the Pólya urn and the uniform mixture.
A row of length n is the prefix [0,n) of an arbitrary sequence of Booleans.
The next share uses only the count in the preceding prefix. -/

set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Nat
namespace Arche.Lessons.Astra.ClaimsStatistics1.Learner

def heads (x : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range n, if x i then 1 else 0

lemma count (x : ℕ → Bool) (n : ℕ) :
    heads x n = ((range n).filter (fun i => x i = true)).card := by
  simp [heads]

lemma succ (x : ℕ → Bool) (n : ℕ) :
    heads x (n+1) = heads x n + if x n then 1 else 0 := sum_range_succ _ _

lemma le (x : ℕ → Bool) (n : ℕ) : heads x n ≤ n := by
  induction n with
  | zero => simp [heads]
  | succ n ih => rw [succ]; split <;> omega

/-- The probability of the next observed colour, starting with one ball of each
colour and replacing the ball with an extra copy after every draw. -/
def share (x : ℕ → Bool) (m : ℕ) : ℝ :=
  if x m then (heads x m + 1 : ℝ) / (m + 2 : ℝ)
  else ((m - heads x m : ℕ) + 1 : ℝ) / (m + 2 : ℝ)

def chance (x : ℕ → Bool) (n : ℕ) := ∏ m ∈ range n, share x m

def fortune (x : ℕ → Bool) (n : ℕ) := ∏ m ∈ range n, 2 * share x m

def fixed (x : ℕ → Bool) (n : ℕ) (c : ℝ) := ∏ m ∈ range n, if x m then c else 1-c

lemma fixed_eq (x : ℕ → Bool) (n : ℕ) (c : ℝ) :
    fixed x n c = c ^ heads x n * (1-c) ^ (n-heads x n) := by
  induction n with
  | zero => simp [fixed, heads]
  | succ n ih =>
    rw [fixed, prod_range_succ, ← fixed, ih, succ]
    have hn := le x n
    cases h : x n
    · simp only [Bool.false_eq_true, ite_false, add_zero,
        show n+1-heads x n = n-heads x n + 1 by omega, pow_succ]
      ring
    · simp [pow_succ]
      ring

lemma factorial (x : ℕ → Bool) (n : ℕ) :
    chance x n = ((heads x n)! : ℝ) * ((n-heads x n)! : ℝ) / ((n+1)! : ℝ) := by
  induction n with
  | zero => simp [heads, chance]
  | succ n ih =>
    rw [chance, prod_range_succ, ← chance, ih, succ, share, Nat.factorial_succ (n+1)]
    have hn := le x n
    cases h : x n
    · simp only [Bool.false_eq_true, ite_false, add_zero,
        show n+1-heads x n = n-heads x n + 1 by omega, Nat.factorial_succ (n-heads x n)]
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring, div_mul_div_comm]
      ring
    · simp only [ite_true, Nat.add_sub_add_right, Nat.factorial_succ (heads x n)]
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring, div_mul_div_comm]
      ring

lemma row (x : ℕ → Bool) (n : ℕ) :
    chance x n = 1 / (((n:ℝ)+1) * n.choose (heads x n)) := by
  have hc : (n.choose (heads x n) : ℝ) * (heads x n)! * (n-heads x n)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le x n)
  have hn := Nat.factorial_pos n
  have hp := Nat.choose_pos (le x n)
  rw [factorial, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

lemma beta (k l : ℕ) :
    (∫ c : ℝ in 0..1, c^k * (1-c)^l) = (k ! : ℝ) * l ! / ((k+l+1)! : ℝ) := by
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (k:ℂ)+1) (t := (l:ℂ)+1) (by simp; positivity) (by simp; positivity)
  rw [show (k:ℂ)+1+(l+1) = ((k+l+1 : ℕ) : ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at hb
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at hb
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos (k+l+1)).ne'), mul_comm]
  exact hb.symm

/-- The order-independent row formula and the uniform mixture. -/
theorem urn_and_secret (x : ℕ → Bool) (n k : ℕ) (hk : heads x n = k) :
    k ≤ n ∧ chance x n = 1 / (((n:ℝ)+1) * n.choose k) ∧
    1 / (((n:ℝ)+1) * n.choose k) = (∫ c : ℝ in 0..1, c^k * (1-c)^(n-k)) ∧
    chance x n = ∫ c in (0:ℝ)..1, fixed x n c := by
  subst k
  have he : chance x n = ∫ c : ℝ in 0..1, c^heads x n * (1-c)^(n-heads x n) := by
    rw [beta, Nat.add_sub_of_le (le x n), factorial]
  refine ⟨le x n, row x n, (row x n).symm.trans he, ?_⟩
  simp_rw [fixed_eq]
  exact he

lemma formula (x : ℕ → Bool) (n : ℕ) :
    fortune x n = 2^n / (((n:ℝ)+1) * n.choose (heads x n)) := by
  rw [fortune, prod_mul_distrib, prod_const, card_range, ← chance, row, mul_one_div]

lemma nine (x : ℕ → Bool) (hx : heads x 12 = 9) :
    fortune x 12 = 4096 / 2860 ∧ |fortune x 12 - 1.43| < 0.005 := by
  rw [formula, hx, show Nat.choose 12 9 = 220 by decide]
  norm_num

/-- For the empirical success rate p, the chance of exactly k successes
under parameter p is at most one, also when p is zero or one. -/
lemma entropy_bound (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    Real.exp (-(binEntropy (k/n : ℝ))*n) * n.choose k ≤ 1 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  by_cases hkn : k = n
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [hkn, hn']
  let p : ℝ := k/n
  have hp : 0 < p := by unfold p; positivity
  have hnp : 0 < (n : ℝ) := by positivity
  have hp1 : p < 1 := by
    unfold p
    rw [div_lt_one hnp]
    exact_mod_cast lt_of_le_of_ne hk hkn
  have hq := sub_pos.mpr hp1
  have hm : p * n = (k : ℝ) := div_mul_cancel₀ _ hnp.ne'
  have hm' : (1-p) * n = ((n-k : ℕ) : ℝ) := by rw [Nat.cast_sub hk]; linarith
  have he : -(binEntropy p)*n = Real.log p * k + Real.log (1-p) * (n-k : ℕ) := by
    rw [binEntropy, log_inv, log_inv]
    linear_combination Real.log p * hm + Real.log (1-p) * hm'
  change Real.exp (-(binEntropy p) * n) * n.choose k ≤ 1
  rw [he, Real.exp_add, Real.exp_mul_natCast, Real.exp_mul_natCast,
    Real.exp_log hp, Real.exp_log hq]
  calc
    _ ≤ ∑ j ∈ range (n+1), p ^ j * (1-p) ^ (n-j) * n.choose j :=
      single_le_sum (f := fun j => p ^ j * (1-p) ^ (n-j) * n.choose j)
        (fun j _ => by positivity) (mem_range.mpr (by omega))
    _ = 1 := by rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]

lemma lower (x : ℕ → Bool) (n : ℕ) (hn : 0 < n) :
    Real.exp ((Real.log 2 - binEntropy (heads x n / n : ℝ)) * n) / (n+1) ≤ fortune x n := by
  have ch : 0 < (n.choose (heads x n) : ℝ) := by exact_mod_cast Nat.choose_pos (le x n)
  rw [formula, div_le_div_iff₀ (by positivity) (by positivity), sub_eq_add_neg, add_mul,
    Real.exp_add, Real.exp_mul_natCast, Real.exp_log two_pos]
  have h := mul_le_mul_of_nonneg_left (entropy_bound n _ hn (le x n))
    (show 0 ≤ (2:ℝ)^n * (n+1) by positivity)
  linarith

lemma growth (x : ℕ → Bool) {c : ℝ} (hc : c ≠ 1/2)
    (hx : Tendsto (fun n : ℕ => (heads x n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fortune x) atTop atTop := by
  have gap : 0 < Real.log 2 - binEntropy c :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by simpa [one_div] using hc))
  obtain ⟨d,hd,hd'⟩ := exists_between gap
  have t : Tendsto (fun n : ℕ => Real.log 2 - binEntropy (heads x n / n : ℝ))
      atTop (𝓝 (Real.log 2 - binEntropy c)) :=
    tendsto_const_nhds.sub (binEntropy_continuous.continuousAt.tendsto.comp hx)
  have ex : Tendsto (fun n : ℕ => Real.exp (d*n) / (n:ℝ)) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_exp_mul_div_rpow_atTop 1 d hd).comp
      tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ (ex.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop (1:ℕ), t.eventually (Ioi_mem_nhds hd')] with n hn h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  refine le_trans ?_ (lower x n hn)
  calc
    _ = Real.exp (d*n) / (2*(n:ℝ)) := by ring
    _ ≤ _ := by
      gcongr
      · exact le_of_lt h
      · linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The measured event that an actual stream begins with this row. -/
def cylinder (X : ℕ → Ω → Bool) (x : ℕ → Bool) (n : ℕ) : Set Ω :=
  ⋂ i ∈ range n, X i ⁻¹' {x i}

omit [MeasurableSpace Ω] in
lemma cylinder_succ (X : ℕ → Ω → Bool) (x : ℕ → Bool) (n : ℕ) :
    cylinder X x (n+1) = cylinder X x n ∩ {ω | X n ω = x n} := by
  ext ω
  simp [cylinder, range_add_one, and_comm]

theorem fixed_probability (X : ℕ → Ω → Bool) (meas : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) {c : ℝ} (prob : ∀ i, P.real {ω | X i ω = true} = c)
    (x : ℕ → Bool) (n : ℕ) : P.real (cylinder X x n) = fixed x n c := by
  unfold cylinder fixed
  rw [Measure.real, hi.measure_inter_preimage_eq_mul (range n)
    (sets := fun i => {x i}) (fun i _ => measurableSet_singleton _), ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i
  · have eq : X i ⁻¹' {false} = {ω | X i ω = true}ᶜ := by ext; simp
    rw [eq]
    change P.real {ω | X i ω = true}ᶜ = 1-c
    rw [measureReal_compl (show MeasurableSet {ω | X i ω = true} from
      (meas i) (measurableSet_singleton _)), probReal_univ, prob]
  · exact prob i

/-- Specify only the white-ball transition, in cross-multiplied form.
The black transition follows by subtracting from the prefix probability. -/
def Urn (P : Measure Ω) (X : ℕ → Ω → Bool) : Prop :=
  ∀ x n, P.real (cylinder X x n ∩ {ω | X n ω = true}) =
    P.real (cylinder X x n) * (((heads x n : ℝ)+1)/(n+2))

lemma urn_probability (X : ℕ → Ω → Bool) (meas : ∀ i, Measurable (X i))
    (hu : Urn P X) (x : ℕ → Bool) (n : ℕ) :
    P.real (cylinder X x n) = chance x n := by
  induction n with
  | zero => simp [cylinder, chance]
  | succ n ih =>
    rw [cylinder_succ, chance, prod_range_succ, ← chance, ← ih, share]
    cases h : x n
    · have eq : cylinder X x n ∩ {ω | X n ω = false} =
          cylinder X x n \ {ω | X n ω = true} := by ext; simp
      have hm : MeasurableSet {ω | X n ω = true} := (meas n) (measurableSet_singleton _)
      have hs := measureReal_sdiff_add_inter (μ := P) (s := cylinder X x n) hm
      rw [hu x n] at hs
      rw [eq, eq_sub_of_add_eq hs]
      simp only [Bool.false_eq_true, ite_false, Nat.cast_sub (le x n)]
      field_simp
      ring
    · exact hu x n

theorem urn_mixture (X : ℕ → Ω → Bool) (meas : ∀ i, Measurable (X i))
    (hu : Urn P X) (x : ℕ → Bool) (n k : ℕ) (hk : heads x n = k) :
    P.real (cylinder X x n) = 1 / (((n:ℝ)+1) * n.choose k) ∧
    1 / (((n:ℝ)+1) * n.choose k) = (∫ c : ℝ in 0..1, c^k * (1-c)^(n-k)) ∧
    P.real (cylinder X x n) = ∫ c in (0:ℝ)..1, fixed x n c := by
  rw [urn_probability X meas hu]
  exact (urn_and_secret x n k hk).2

lemma growth_ae (X : ℕ → Ω → Bool) (meas : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) {c : ℝ} (hc : c ≠ 1/2)
    (prob : ∀ i, P.real {ω | X i ω = true} = c) :
    ∀ᵐ ω ∂P, Tendsto (fortune (fun i => X i ω)) atTop atTop := by
  let u (b : Bool) : ℝ := if b then 1 else 0
  let Y (i : ℕ) := u ∘ X i
  have mu : Measurable u := measurable_of_countable _
  have idd (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
    refine ⟨(meas i).aemeasurable, (meas 0).aemeasurable, Measure.ext_of_singleton fun b => ?_⟩
    rw [Measure.map_apply (meas i) (measurableSet_singleton _),
      Measure.map_apply (meas 0) (measurableSet_singleton _)]
    apply (measureReal_eq_measureReal_iff (measure_ne_top P _) (measure_ne_top P _)).mp
    cases b
    · have eq (j : ℕ) : X j ⁻¹' {false} = {ω | X j ω = true}ᶜ := by ext; simp
      have m (j) : MeasurableSet {ω | X j ω = true} :=
        (meas j) (measurableSet_singleton _)
      rw [eq, eq, measureReal_compl (m i), measureReal_compl (m 0), prob, prob]
    · exact (prob i).trans (prob 0).symm
  have hm : MeasurableSet {ω | X 0 ω = true} := (meas 0) (measurableSet_singleton _)
  have he : Y 0 = Set.indicator {ω | X 0 ω = true} (fun _ => (1:ℝ)) := by
    ext ω
    simp [Y,u,Set.indicator]
  have ih : iIndepFun Y P := hi.comp (fun _ => u) (fun _ => mu)
  have hint : Integrable (Y 0) P := by rw [he]; exact (integrable_const _).indicator hm
  have mean : (∫ ω, Y 0 ω ∂P) = c := by
    rw [he, integral_indicator hm, setIntegral_const, prob, smul_eq_mul, mul_one]
  have sl := strong_law_ae_real Y hint (fun _ _ h => ih.indepFun h)
    (fun i => (idd i).comp mu)
  rw [mean] at sl
  filter_upwards [sl] with ω hw
  apply growth _ hc
  simpa [heads,Y,u] using hw

/-- The finite formula and almost sure divergence for every biased coin,
including the two deterministic endpoint distributions. -/
theorem learner :
    (∀ (x : ℕ → Bool) (n k : ℕ), heads x n = k →
      fortune x n = 2^n / (((n:ℝ)+1) * n.choose k)) ∧
    (∀ (X : ℕ → Ω → Bool), (∀ i, Measurable (X i)) → iIndepFun X P →
      ∀ c : ℝ, c ≠ 1/2 → (∀ i, P.real {ω | X i ω = true} = c) →
      ∀ᵐ ω ∂P, Tendsto (fortune (fun i => X i ω)) atTop atTop) := by
  exact ⟨fun x n _ h => h ▸ formula x n, fun X m i _ hc => growth_ae X m i hc⟩

end Arche.Lessons.Astra.ClaimsStatistics1.Learner
