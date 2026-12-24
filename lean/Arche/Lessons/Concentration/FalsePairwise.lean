import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
namespace Arche.Lessons.Concentration.FalsePairwise

/-- Variables with the values `1` and `-1`, mean `0`, any two of them independent. -/
structure Signs {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin n → Ω → ℝ) :
    Prop where
  measurable : ∀ i, Measurable (X i)
  values : ∀ i ω, X i ω = 1 ∨ X i ω = -1
  mean : ∀ i, ∫ ω, X i ω ∂P = 0
  pairs : Pairwise fun i j => IndepFun (X i) (X j) P

section Two
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

lemma integrable_sign (hX : Measurable X) (vX : ∀ ω, X ω = 1 ∨ X ω = -1) : Integrable X P :=
  Integrable.of_bound hX.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
    rcases vX ω with h | h <;> simp [h])

/-- Two signs with mean `0` whose product has mean `0` are independent. -/
lemma independent (hX : Measurable X) (hY : Measurable Y) (vX : ∀ ω, X ω = 1 ∨ X ω = -1)
    (vY : ∀ ω, Y ω = 1 ∨ Y ω = -1) (mX : ∫ ω, X ω ∂P = 0) (mY : ∫ ω, Y ω ∂P = 0)
    (mXY : ∫ ω, X ω * Y ω ∂P = 0) : IndepFun X Y P := by
  -- on the two values each indicator is an affine function
  let α (S : Set ℝ) : ℝ := (S.indicator 1 1 + S.indicator 1 (-1)) / 2
  let β (S : Set ℝ) : ℝ := (S.indicator 1 1 - S.indicator 1 (-1)) / 2
  have aff (S : Set ℝ) {x : ℝ} (hx : x = 1 ∨ x = -1) : S.indicator 1 x = α S + β S * x := by
    rcases hx with rfl | rfl <;> simp only [α, β] <;> ring
  have iX := integrable_sign (P := P) hX vX
  have iY := integrable_sign (P := P) hY vY
  have iXY : Integrable (fun ω => X ω * Y ω) P := integrable_sign (hX.mul hY) fun ω => by
    rcases vX ω with h | h <;> rcases vY ω with h' | h' <;> simp [h, h']
  have one {Z : Ω → ℝ} (hZ : Measurable Z) (vZ : ∀ ω, Z ω = 1 ∨ Z ω = -1)
      (mZ : ∫ ω, Z ω ∂P = 0) {S : Set ℝ} (hS : MeasurableSet S) : P.real (Z ⁻¹' S) = α S := by
    have iZ := integrable_sign (P := P) hZ vZ
    have : (Z ⁻¹' S).indicator (1 : Ω → ℝ) = fun ω => α S + β S * Z ω := by
      funext ω; rw [← aff S (vZ ω)]; rfl
    rw [← integral_indicator_one (hZ hS), this, integral_add (integrable_const _)
      (iZ.const_mul _), integral_const_mul, mZ]
    simp
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  have : (X ⁻¹' S ∩ Y ⁻¹' T).indicator (1 : Ω → ℝ) =
      fun ω => α S * α T + α S * β T * Y ω + β S * α T * X ω + β S * β T * (X ω * Y ω) := by
    funext ω
    have h : (X ⁻¹' S ∩ Y ⁻¹' T).indicator (1 : Ω → ℝ) ω =
        S.indicator 1 (X ω) * T.indicator 1 (Y ω) := by
      by_cases h1 : X ω ∈ S <;> by_cases h2 : Y ω ∈ T <;> simp [h1, h2]
    rw [h, aff S (vX ω), aff T (vY ω)]; ring
  have lin (a b c d : ℝ) : ∫ ω, (a + b * Y ω + c * X ω + d * (X ω * Y ω)) ∂P = a := by
    have s1 : Integrable (fun ω => a + b * Y ω) P := (integrable_const a).add (iY.const_mul b)
    have s2 : Integrable (fun ω => a + b * Y ω + c * X ω) P := s1.add (iX.const_mul c)
    rw [integral_add s2 (iXY.const_mul d), integral_add s1 (iX.const_mul c),
      integral_add (integrable_const a) (iY.const_mul b), integral_const_mul, integral_const_mul,
      integral_const_mul, mX, mY, mXY]
    simp
  have both : P.real (X ⁻¹' S ∩ Y ⁻¹' T) = P.real (X ⁻¹' S) * P.real (Y ⁻¹' T) := by
    rw [one hX vX mX hS, one hY vY mY hT, ← integral_indicator_one ((hX hS).inter (hY hT)), this]
    exact lin _ _ _ _
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact both

end Two

/-! ### All products of a few signs -/

variable {k : ℕ}

/-- The sign that belongs to a coin. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The product of the signs with places in `A`. -/
def X (A : Finset (Fin k)) (ε : Fin k → Bool) : ℝ := ∏ i ∈ A, sign (ε i)

/-- `k` independent fair coins: all `2^k` outcomes have the same probability. -/
def P (k : ℕ) : Measure (Fin k → Bool) := (2 ^ k : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure (P k) := ⟨by
  simp only [P, smul_apply, smul_eq_mul, Measure.count_apply_finite univ finite_univ]
  simp only [Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

lemma average (F : (Fin k → Bool) → ℝ) : ∫ ε, F ε ∂P k = (2 ^ k : ℝ)⁻¹ * ∑ ε, F ε := by
  rw [P, integral_smul_measure, integral_count]; simp

lemma sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

lemma X_values (A : Finset (Fin k)) (ε) : X A ε = 1 ∨ X A ε = -1 := by
  unfold X
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A h ih =>
    rw [Finset.prod_insert h]
    rcases ih with h | h <;> rw [h] <;> cases ε a <;> simp [sign]

/-- Each product of at least one sign has the mean `0`. -/
lemma X_mean {A : Finset (Fin k)} (hA : A.Nonempty) : ∫ ε, X A ε ∂P k = 0 := by
  obtain ⟨a, ha⟩ := hA
  rw [average]
  have : ∑ ε : Fin k → Bool, X A ε = ∏ i, ∑ b, if i ∈ A then sign b else 1 := by
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, X, Finset.prod_ite_mem, Finset.univ_inter]
  rw [this, Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha, sign]), mul_zero]

/-- `X_A X_B = X_C`, where `C` consists of the elements of exactly one of the two sets. -/
lemma X_mul (A B : Finset (Fin k)) (ε) : X A ε * X B ε = X (symmDiff A B) ε := by
  have e (A : Finset (Fin k)) : X A ε = ∏ i, if i ∈ A then sign (ε i) else 1 := by
    simp only [X, Finset.prod_ite_mem, Finset.univ_inter]
  rw [e, e, e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [Finset.mem_symmDiff, h1, h2, sign_sq]

lemma X_pairs {A B : Finset (Fin k)} (hA : A.Nonempty) (hB : B.Nonempty) (h : A ≠ B) :
    IndepFun (X A) (X B) (P k) := by
  refine independent (measurable_of_finite _) (measurable_of_finite _) (X_values A) (X_values B)
    (X_mean hA) (X_mean hB) ?_
  simp_rw [X_mul]
  exact X_mean (Finset.ne_empty_iff_nonempty.mp fun e => h (symmDiff_eq_bot.mp e))

lemma card_nonempty : Fintype.card {A : Finset (Fin k) // A.Nonempty} = 2 ^ k - 1 := by
  have : (fun A : Finset (Fin k) => A.Nonempty) = fun A => ¬ A = ∅ := by
    funext A; rw [← Finset.ne_empty_iff_nonempty]
  simp only [this, Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_unique]

/-- The `2^k-1` products of at least one sign, in some order. -/
def family (k : ℕ) (i : Fin (2 ^ k - 1)) : (Fin k → Bool) → ℝ :=
  X ((Fintype.equivFinOfCardEq card_nonempty).symm i).1

lemma family_signs (k : ℕ) : Signs (P k) (family k) where
  measurable _ := measurable_of_finite _
  values _ := X_values _
  mean _ := X_mean (Subtype.prop _)
  pairs _ _ h := X_pairs (Subtype.prop _) (Subtype.prop _) fun e =>
    h ((Fintype.equivFinOfCardEq card_nonempty).symm.injective (Subtype.ext e))

/-- With probability `2^{-k}` all signs are `1`, and then the sum is `n = 2^k-1`. -/
lemma family_large (k : ℕ) :
    (2 ^ k : ℝ)⁻¹ ≤ (P k).real {ε | ((2 ^ k - 1 : ℕ) : ℝ) ≤ ∑ i, family k i ε} := by
  have h : {fun _ => true} ⊆ {ε | ((2 ^ k - 1 : ℕ) : ℝ) ≤ ∑ i, family k i ε} := by
    rintro _ rfl
    simp [family, X, sign]
  refine le_trans (le_of_eq ?_) (measureReal_mono h)
  rw [measureReal_def, P]
  simp

/-- prob.concentration.false-pairwise.witness. There is no such constant `c`. -/
theorem refuted : ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Type) (_ : MeasurableSpace Ω)
    (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℝ), Signs P X →
    ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ ∑ i, X i ω} ≤ exp (-c * t ^ 2 / n) := by
  rintro ⟨c, hc, claim⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / c ^ 2)
  have k0 : 0 < k := by
    have : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  have kn : k ≤ 2 ^ k - 1 := by have := Nat.lt_two_pow_self (n := k); omega
  set n := 2 ^ k - 1 with hn
  have hn1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have e : (2 ^ k : ℝ) = n + 1 := by
    have : 2 ^ k = n + 1 := by have := Nat.one_le_two_pow (n := k); omega
    exact_mod_cast this
  have h := (family_large k).trans (claim n hn1 _ _ (P k) inferInstance _ (family_signs k) n n0.le)
  -- so `1/(n+1) ≤ e^{-cn}`
  rw [e, show -c * (n : ℝ) ^ 2 / n = -(c * n) by field_simp, exp_neg,
    inv_le_inv₀ (by positivity) (exp_pos _)] at h
  have big := quadratic_le_exp_of_nonneg (mul_pos hc n0).le
  have : (2 / c ^ 2 : ℝ) < n := hk.trans_le (by exact_mod_cast kn)
  rw [div_lt_iff₀ (by positivity)] at this
  nlinarith [mul_pos hc n0]

/-- What is true: the inequality of Chebyshev needs only pairs. -/
theorem chebyshev {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (h : Signs P X) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ ∑ i, X i ω} ≤ n / t ^ 2 := by
  have mem (i) : MemLp (X i) 2 P := MemLp.of_bound (h.measurable i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by rcases h.values i ω with e | e <;> simp [e])
  have one (i) : variance (X i) P = 1 := by
    rw [variance_eq_sub (mem i), h.mean i]
    have : ∀ ω, X i ω ^ 2 = 1 := fun ω => by rcases h.values i ω with e | e <;> simp [e]
    simp [this]
  have sum : variance (∑ i, X i) P = n := by
    rw [IndepFun.variance_sum (fun i _ => mem i) fun i _ j _ hij => h.pairs hij]
    simp [one]
  have mean : ∫ ω, (∑ i, X i) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (mem i).integrable one_le_two]
    simp [h.mean]
  have cheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => mem i) ht
  rw [mean, sum] at cheb
  have sub : {ω | t ≤ ∑ i, X i ω} ⊆ {ω | t ≤ |(∑ i, X i) ω - 0|} := fun ω hω => by
    simp only [mem_ofPred_eq, sub_zero, Finset.sum_apply] at *
    exact le_trans hω (le_abs_self _)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono sub).trans cheb)

end Arche.Lessons.Concentration.FalsePairwise
