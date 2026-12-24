import Arche.Lessons.Learning.SharedB
import Arche.Lessons.Learning.Growth
import Arche.Lessons.FiniteChance.Hoeffding

/-! Uniform convergence of frequencies over a class of finite dimension: `prob.learning.vc`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real Filter
open scoped Classical Topology
namespace Arche.Lessons.Learning.Vc
open Shatter SharedB FiniteChance

/-- The frequency `μ_n(A)` of a set in the sample. -/
def freq {X : Type*} {n : ℕ} (x : Fin n → X) (A : Set X) : ℝ := (#{i | x i ∈ A} : ℝ) / n

/-- The number `Δ`, the greatest deviation of a frequency from the probability. -/
def gap {X : Type*} [MeasurableSpace X] (μ : Measure X) (C : Set (Set X)) {n : ℕ}
    (x : Fin n → X) : ℝ := ⨆ A : C, |freq x (A : Set X) - μ.real (A : Set X)|

/-- The number `Δ'`, the greatest difference of the frequencies in two samples. -/
def gap' {X : Type*} (C : Set (Set X)) {n : ℕ} (p : (Fin n → X) × (Fin n → X)) : ℝ :=
  ⨆ A : C, |freq p.1 (A : Set X) - freq p.2 (A : Set X)|

/-- The sign that belongs to an exchange. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-! ### Independent random signs as a finite law -/

/-- All `2^n` choices of signs with the same probability. -/
def coins (n : ℕ) : Space.Law (Fin n → Bool) where
  w _ := 1 / 2 ^ n
  pos _ := by positivity
  total := by simp

lemma avg_prod {n : ℕ} (h : Fin n → Bool → ℝ) :
    Hoeffding.avg (coins n) (fun σ => ∏ i, h i (σ i)) = ∏ i, (h i true + h i false) / 2 := by
  have e : ∑ σ : Fin n → Bool, ∏ i, h i (σ i) = ∏ i, ∑ b, h i b := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Hoeffding.avg, coins, ← mul_sum, e, Fintype.sum_bool, prod_div_distrib]
  simp [div_eq_inv_mul]

lemma avg_one {n : ℕ} (j : Fin n) (h : Bool → ℝ) :
    Hoeffding.avg (coins n) (fun σ => h (σ j)) = (h true + h false) / 2 := by
  have h1 := avg_prod fun i b => if i = j then h b else 1
  simp only [Finset.prod_ite_eq', mem_univ, ite_true] at h1
  rw [h1, prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- Hoeffding's inequality for a sum with random signs and coefficients in `[-1,1]`. -/
lemma signs {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (#{σ : Fin n → Bool | t ≤ ∑ i, sgn (σ i) * a i} : ℝ) / 2 ^ n ≤ exp (-(2 * t ^ 2) / (4 * n)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have ind : Hoeffding.Independent (coins n) fun i (σ : Fin n → Bool) => sgn (σ i) * a i := by
    intro f
    rw [avg_prod fun i b => f i (sgn b * a i)]
    exact prod_congr rfl fun i _ => (avg_one i fun b => f i (sgn b * a i)).symm
  have zero : Hoeffding.avg (coins n) (fun σ => ∑ i, sgn (σ i) * a i) = 0 := by
    have (i : Fin n) := avg_one i fun b => sgn b * a i
    simp only [Hoeffding.avg, mul_sum] at this ⊢
    rw [sum_comm]
    exact sum_eq_zero fun i _ => (this i).trans (by simp [sgn])
  have h := Hoeffding.hoeffding (coins n) |>.2.1 n _ ind (fun _ => -1) (fun _ => 1)
    (fun i σ => by
      have := abs_le.1 (ha i)
      unfold sgn; split_ifs <;> constructor <;> linarith) (4 * n)
    (by simp; ring) (by positivity) t ht
  rw [zero] at h
  simp only [sub_zero, Hoeffding.mass, coins, sum_const, nsmul_eq_mul] at h
  rw [neg_mul] at h
  refine le_trans (le_of_eq ?_) h
  rw [mul_one_div]

/-! ### The suprema and their events -/

section
variable {X : Type*} {n : ℕ}

lemma freq_eq (x : Fin n → X) (A : Set X) : freq x A = hits x A / n := rfl

lemma freq_mem (x : Fin n → X) (A : Set X) : 0 ≤ freq x A ∧ freq x A ≤ 1 := by
  refine ⟨by unfold freq; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast (card_le_univ _).trans (by simp)

lemma lt_sup {C : Set (Set X)} (hC : C.Nonempty) (g : Set X → ℝ) (B : ℝ) (hg : ∀ A, g A ≤ B)
    (e : ℝ) : (e < ⨆ A : C, g A) ↔ ∃ A ∈ C, e < g A := by
  have := hC.to_subtype
  rw [lt_ciSup_iff ⟨B, by rintro _ ⟨A, rfl⟩; exact hg A⟩]
  simp

lemma lt_gap' {C : Set (Set X)} (hC : C.Nonempty) (p : (Fin n → X) × (Fin n → X)) (e : ℝ) :
    e < gap' C p ↔ ∃ A ∈ C, e < |freq p.1 A - freq p.2 A| :=
  lt_sup hC (fun A => |freq p.1 A - freq p.2 A|) 1 (fun A => abs_le.2 (by
    have := freq_mem p.1 A
    have := freq_mem p.2 A
    constructor <;> linarith)) e

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma lt_gap {C : Set (Set X)} (hC : C.Nonempty) (x : Fin n → X) (e : ℝ) :
    e < gap μ C x ↔ ∃ A ∈ C, e < |freq x A - μ.real A| :=
  lt_sup hC (fun A => |freq x A - μ.real A|) 1 (fun A => abs_le.2 (by
    have := freq_mem x A
    have := measureReal_nonneg (μ := μ) (s := A)
    have := measureReal_le_one (μ := μ) (s := A)
    constructor <;> linarith)) e

lemma measurable_freq {A : Set X} (hA : MeasurableSet A) :
    Measurable fun x : Fin n → X => freq x A := (measurable_hits hA).div_const _

omit [IsProbabilityMeasure μ] in
/-- The supremum is a random variable, since the class is countable. -/
lemma measurable_gap {C : Set (Set X)} (hc : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) : Measurable (gap (n := n) μ C) := by
  have := hc.to_subtype
  exact Measurable.iSup fun A => ((measurable_freq (hm A A.2)).sub_const _).norm

lemma measurable_gap' {C : Set (Set X)} (hc : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) : Measurable (gap' (n := n) C) := by
  have := hc.to_subtype
  exact Measurable.iSup fun A => (((measurable_freq (hm A A.2)).comp measurable_fst).sub
    ((measurable_freq (hm A A.2)).comp measurable_snd)).norm

/-! ### The steps of the proof -/

/-- Step 1. The second sample. -/
lemma second {C : Set (Set X)} (hC : C.Nonempty) (hc : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (h2 : 2 ≤ n * ε ^ 2) :
    (sample μ n).real {x | ε < gap μ C x} ≤ 2 * (two μ n).real {p | ε / 2 < gap' C p} := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  refine second_sample μ (measurableSet_lt measurable_const (measurable_gap μ hc hm))
    (measurableSet_lt measurable_const (measurable_gap' hc hm)) fun x hx => ?_
  obtain ⟨A, hA, hx⟩ := (lt_gap μ hC x ε).1 hx
  -- Chebyshev's inequality for the second sample
  have ch : (sample μ n).real {y | n * ε / 2 ≤ |hits y A - n * μ.real A|} ≤ 1 / 2 := by
    refine (chebyshev_hits μ (hm A hA) (by positivity)).trans ?_
    have var : μ.real A * (1 - μ.real A) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ.real A - 1 / 2)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left var hp.le, mul_le_mul_of_nonneg_left h2 hp.le]
  have ms : MeasurableSet {y : Fin n → X | n * ε / 2 ≤ |hits y A - n * μ.real A|} :=
    measurableSet_le measurable_const ((measurable_hits (hm A hA)).sub_const _).norm
  have co := measureReal_compl (μ := sample μ n) ms
  rw [probReal_univ] at co
  have half : 1 / 2 ≤ (sample μ n).real {y : Fin n → X | n * ε / 2 ≤ |hits y A - n * μ.real A|}ᶜ := by
    rw [co]; linarith
  refine half.trans (measureReal_mono ?_)
  -- in the opposite case the two frequencies differ by more than `ε / 2`
  intro y hy
  refine (lt_gap' hC (x, y) _).2 ⟨A, hA, ?_⟩
  have hy' : |freq y A - μ.real A| < ε / 2 := by
    have hy : |hits y A - n * μ.real A| < n * ε / 2 := not_le.1 hy
    rw [show freq y A - μ.real A = (hits y A - n * μ.real A) / n by rw [freq_eq]; field_simp,
      abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith
  have := abs_sub_le (freq x A) (freq y A) (μ.real A)
  change ε / 2 < |freq x A - freq y A|
  linarith

omit [MeasurableSpace X] in
/-- An exchange puts signs into the difference of the frequencies. -/
lemma freq_exchange (p : (Fin n → X) × (Fin n → X)) (A : Set X) (σ : Fin n → Bool) :
    freq (exchange σ p).1 A - freq (exchange σ p).2 A =
      (∑ i, sgn (σ i) * (A.indicator 1 (p.1 i) - A.indicator 1 (p.2 i))) / n := by
  rw [freq_eq, freq_eq, hits_eq, hits_eq, ← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [exchange, sgn, h]

omit [MeasurableSpace X] in
/-- Step 2. Random signs for fixed points. -/
lemma fixed_points {C : Set (Set X)} (hC : C.Nonempty) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε)
    (p : (Fin n → X) × (Fin n → X)) :
    (#{σ : Fin n → Bool | ε / 2 < ⨆ A : C, |(∑ i, sgn (σ i) *
      ((A : Set X).indicator 1 (p.1 i) - (A : Set X).indicator 1 (p.2 i))) / n|} : ℝ) / 2 ^ n ≤
      2 * growth C (2 * n) * exp (-(n * ε ^ 2) / 8) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let a (A : Set X) (i : Fin n) : ℝ := A.indicator 1 (p.1 i) - A.indicator 1 (p.2 i)
  have ha (A i) : |a A i| ≤ 1 := by
    by_cases h1 : p.1 i ∈ A <;> by_cases h2 : p.2 i ∈ A <;>
      simp only [a, Set.indicator_apply, h1, h2, ite_true, ite_false, Pi.one_apply] <;> norm_num
  have sup (σ : Fin n → Bool) : (ε / 2 < ⨆ A : C, |(∑ i, sgn (σ i) * a A i) / n|) ↔
      ∃ A ∈ C, ε / 2 < |(∑ i, sgn (σ i) * a A i) / n| := by
    refine lt_sup hC (fun A => |(∑ i, sgn (σ i) * a A i) / n|) 1 (fun A => ?_) _
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp))
    rw [abs_mul]
    have : |sgn (σ i)| = 1 := by unfold sgn; split_ifs <;> simp
    rw [this, one_mul]; exact ha A i
  change (#{σ : Fin n → Bool | ε / 2 < ⨆ A : C, |(∑ i, sgn (σ i) * a A i) / n|} : ℝ) / 2 ^ n ≤ _
  rw [filter_congr fun σ _ => sup σ]
  refine (union_growth C p (fun A σ => ε / 2 < |(∑ i, sgn (σ i) * a A i) / n|) ?_
    (2 * exp (-(n * ε ^ 2) / 8)) (by positivity) ?_).trans (le_of_eq (by ring))
  · intro A B h1 h2 σ h
    have : a A = a B := by
      funext i
      simp only [a, Set.indicator_apply, h1 i, h2 i]
    rwa [← this]
  · intro A _
    have ex : exp (-(2 * (n * ε / 2) ^ 2) / (4 * n)) = exp (-(n * ε ^ 2) / 8) := by
      congr 1; field_simp; ring
    have up := signs hn (a A) (ha A) (n * ε / 2) (by positivity)
    have down := signs hn (fun i => -a A i) (fun i => by simpa using ha A i) (n * ε / 2)
      (by positivity)
    rw [ex] at up down
    rw [two_mul]
    refine le_trans ?_ (add_le_add up down)
    rw [← add_div]
    gcongr
    rw [← Nat.cast_add]
    refine le_trans ?_ (Nat.cast_le.2 (card_union_le _ _))
    refine Nat.cast_le.2 (card_le_card fun σ hσ => ?_)
    have h := (mem_filter.1 hσ).2
    rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp] at h
    simp only [mem_union, mem_filter, mem_univ, true_and, mul_neg, sum_neg_distrib]
    rcases lt_abs.1 h with h | h
    · left; linarith
    · right; linarith

/-- Step 3. The two samples together. -/
lemma both {C : Set (Set X)} (hC : C.Nonempty) (hc : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    (two μ n).real {p | ε / 2 < gap' C p} ≤ 2 * growth C (2 * n) * exp (-(n * ε ^ 2) / 8) := by
  refine real_le_of_exchange μ (measurableSet_lt measurable_const (measurable_gap' hc hm)) _
    fun p => ?_
  have h := fixed_points hC hn ε hε p
  simpa only [Set.mem_ofPred_eq, gap', freq_exchange] using h

/-- `prob.learning.vc` (a). -/
theorem bound {C : Set (Set X)} (hC : C.Nonempty) (hc : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    (sample μ n).real {x | ε < gap μ C x} ≤ 4 * growth C (2 * n) * exp (-(n * ε ^ 2) / 8) := by
  by_cases h2 : 2 ≤ n * ε ^ 2
  · linarith [second μ hC hc hm hn ε hε h2, both μ hC hc hm hn ε hε]
  · have g : (1 : ℝ) ≤ growth C (2 * n) := by exact_mod_cast one_le_growth hC _
    have e : 1 - 1 / 4 ≤ exp (-(n * ε ^ 2) / 8) := by
      have := add_one_le_exp (-(n * ε ^ 2) / 8)
      push Not at h2
      linarith
    refine measureReal_le_one.trans ?_
    nlinarith

omit [MeasurableSpace X] in
/-- The right side of (a) for a class of dimension `d`. -/
lemma right_side {C : Set (Set X)} {d : ℕ} (h : DimEq C d) (hd : 1 ≤ d) (hn : d ≤ 2 * n) (ε : ℝ) :
    4 * (growth C (2 * n) : ℝ) * exp (-(n * ε ^ 2) / 8) ≤
      4 * (2 * exp 1 * n / d) ^ d * exp (-(n * ε ^ 2) / 8) := by
  have g := Growth.growth_le_pow h.2 hd hn
  rw [show exp 1 * ((2 * n : ℕ) : ℝ) / d = 2 * exp 1 * n / d by push_cast; ring] at g
  gcongr

end

/-- An exponential function with a negative exponent beats each power. -/
lemma vanishes (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => 4 * (2 * exp 1 * n / d) ^ d * exp (-(n * ε ^ 2) / 8)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d (ε ^ 2 / 8) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  have h := h.const_mul (4 * (2 * exp 1 / d) ^ d)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp, rpow_natCast]
  rw [show -(ε ^ 2 / 8) * (n : ℝ) = -(n * ε ^ 2) / 8 by ring]
  ring

/-- `prob.learning.vc.proof`. Uniform convergence of the frequencies for a nonempty countable class
of measurable sets in any probability space, with the sample distributed by the product measure. -/
theorem vc {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {C : Set (Set X)} (hC : C.Nonempty) (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A) :
    (∀ n : ℕ, 1 ≤ n → Measurable (gap (n := n) μ C) ∧ ∀ ε : ℝ, 0 < ε →
      (sample μ n).real {x | ε < gap μ C x} ≤ 4 * growth C (2 * n) * exp (-(n * ε ^ 2) / 8)) ∧
    ∀ d : ℕ, DimEq C d → 1 ≤ d → ∀ ε : ℝ, 0 < ε →
      (∀ n : ℕ, d ≤ 2 * n → 4 * (growth C (2 * n) : ℝ) * exp (-(n * ε ^ 2) / 8) ≤
        4 * (2 * exp 1 * n / d) ^ d * exp (-(n * ε ^ 2) / 8)) ∧
      Tendsto (fun n : ℕ => 4 * (2 * exp 1 * n / d) ^ d * exp (-(n * ε ^ 2) / 8)) atTop (𝓝 0) :=
  ⟨fun _ hn => ⟨measurable_gap μ hc hm, fun ε hε => bound μ hC hc hm hn ε hε⟩,
    fun d h hd ε hε => ⟨fun _ hn => right_side h hd hn ε, vanishes d ε hε⟩⟩

/-- The same bound for independent random points on any probability space. -/
theorem vc_points {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    {C : Set (Set X)} (hC : C.Nonempty) (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Ω → X) (hx : ∀ i, Measurable (x i)) (ind : iIndepFun x P)
    (hμ : ∀ i, P.map (x i) = μ) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ε < ⨆ A : C, |freq (fun i => x i ω) (A : Set X) - μ.real (A : Set X)|} ≤
      4 * growth C (2 * n) * exp (-(n * ε ^ 2) / 8) := by
  refine le_trans (le_of_eq ?_) (bound μ hC hc hm hn ε hε)
  exact transfer μ P x hx ind hμ (measurableSet_lt measurable_const (measurable_gap μ hc hm))

end Arche.Lessons.Learning.Vc
