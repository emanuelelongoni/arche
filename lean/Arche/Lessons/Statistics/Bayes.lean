import Arche.Lessons.Statistics.Defs
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
open scoped ENNReal
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.Bayes

section general
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- The number `c(x) = ∫ p_θ(x) dπ(θ)` in `[0,∞]`. -/
def c (π : Measure Θ) (p : Θ → X → ℝ) (x : X) : ℝ≥0∞ := ∫⁻ θ, ENNReal.ofReal (p θ x) ∂π

/-- The posterior `π(A | x) = c(x)⁻¹ ∫_A p_θ(x) dπ(θ)`. -/
def posterior (π : Measure Θ) (p : Θ → X → ℝ) (x : X) : Measure Θ :=
  (c π p x)⁻¹ • π.withDensity fun θ => ENNReal.ofReal (p θ x)

/-- The law of the pair, with the density `p_θ(x)` for `π × μ`. -/
def joint (π : Measure Θ) (μ : Measure X) (p : Θ → X → ℝ) : Measure (Θ × X) :=
  (π.prod μ).withDensity fun q => ENNReal.ofReal (p q.1 q.2)

omit [MeasurableSpace X] in
lemma posterior_apply (π : Measure Θ) (p : Θ → X → ℝ) (x : X) {A : Set Θ} (hA : MeasurableSet A) :
    posterior π p x A = (∫⁻ θ in A, ENNReal.ofReal (p θ x) ∂π) / c π p x := by
  rw [posterior, smul_apply, withDensity_apply _ hA, smul_eq_mul, mul_comm, div_eq_mul_inv]

omit [MeasurableSpace X] in
/-- The posterior is a probability measure where `0 < c(x) < ∞`. -/
lemma posterior_prob {π : Measure Θ} {p : Θ → X → ℝ} {x : X} (h0 : 0 < c π p x)
    (h1 : c π p x < ∞) : IsProbabilityMeasure (posterior π p x) := by
  constructor
  rw [posterior_apply _ _ _ .univ, Measure.restrict_univ]
  exact ENNReal.div_self h0.ne' h1.ne

variable {π : Measure Θ} [IsProbabilityMeasure π] {μ : Measure X} [SigmaFinite μ]
  {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {p : Θ → X → ℝ}

omit [IsProbabilityMeasure π] in
lemma c_measurable [SFinite π] (hp : Measurable (Function.uncurry p)) : Measurable (c π p) :=
  Measurable.lintegral_prod_left' (f := fun q : Θ × X => ENNReal.ofReal (p q.1 q.2)) hp.ennreal_ofReal

omit [∀ θ, IsProbabilityMeasure (P θ)] in
/-- The law of the pair is that of the two-stage choice: first `θ`, then `X` with the law `P_θ`. -/
lemma joint_stage (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, HasDensity μ (P θ) (p θ))
    {A : Set Θ} {B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    joint π μ p (A ×ˢ B) = ∫⁻ θ in A, P θ B ∂π := by
  have m : Measurable fun q : Θ × X => ENNReal.ofReal (p q.1 q.2) := hp.ennreal_ofReal
  rw [joint, withDensity_apply _ (hA.prod hB), ← Measure.prod_restrict, lintegral_prod _ m.aemeasurable]
  exact lintegral_congr fun θ => ((hP θ).law B hB).symm

/-- The exchange of the integrals. -/
lemma joint_swap (hp : Measurable (Function.uncurry p)) {A : Set Θ} {B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    joint π μ p (A ×ˢ B) = ∫⁻ x in B, ∫⁻ θ in A, ENNReal.ofReal (p θ x) ∂π ∂μ := by
  have m : Measurable fun q : Θ × X => ENNReal.ofReal (p q.1 q.2) := hp.ennreal_ofReal
  rw [joint, withDensity_apply _ (hA.prod hB), ← Measure.prod_restrict,
    lintegral_prod_symm _ m.aemeasurable]

/-- Step 1: `∫ c dμ = 1`. -/
lemma total (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, HasDensity μ (P θ) (p θ)) :
    ∫⁻ x, c π p x ∂μ = 1 := by
  have a := joint_stage (π := π) hp hP .univ .univ
  rw [joint_swap hp .univ .univ] at a
  simpa [c] using a

/-- The set where `0 < c < ∞`. -/
def good (π : Measure Θ) (p : Θ → X → ℝ) : Set X := {x | 0 < c π p x ∧ c π p x < ∞}

/-- Step 1: outside of the good set, `c` is `0` or the points are negligible for `μ`. -/
lemma outside (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, HasDensity μ (P θ) (p θ)) :
    ∀ᵐ x ∂μ, x ∉ good π p → c π p x = 0 := by
  have fin : ∀ᵐ x ∂μ, c π p x < ∞ :=
    ae_lt_top (c_measurable hp) (by rw [total hp hP]; exact ENNReal.one_ne_top)
  filter_upwards [fin] with x hx hn
  by_contra h0
  exact hn ⟨pos_iff_ne_zero.2 h0, hx⟩

lemma good_measurable (hp : Measurable (Function.uncurry p)) : MeasurableSet (good π p) :=
  (measurableSet_lt measurable_const (c_measurable hp)).inter
    (measurableSet_lt (c_measurable hp) measurable_const)

/-- Step 1: almost surely `0 < c(X) < ∞`. -/
lemma almostSurely (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, HasDensity μ (P θ) (p θ)) :
    ∀ᵐ q ∂joint π μ p, 0 < c π p q.2 ∧ c π p q.2 < ∞ := by
  have mg := (good_measurable (π := π) hp).compl
  have e : {q : Θ × X | ¬ (0 < c π p q.2 ∧ c π p q.2 < ∞)} = univ ×ˢ (good π p)ᶜ := by
    ext q; simp [good]
  rw [ae_iff, e, joint_swap hp .univ mg, Measure.restrict_univ]
  change ∫⁻ x in (good π p)ᶜ, c π p x ∂μ = 0
  rw [setLIntegral_congr_fun_ae mg (g := fun _ => 0) (outside hp hP)]
  simp

/-- Step 1: the formula of part (a). -/
lemma formula (hp : Measurable (Function.uncurry p)) (hP : ∀ θ, HasDensity μ (P θ) (p θ))
    {A : Set Θ} {B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    joint π μ p (A ×ˢ B) =
      ∫⁻ x in {x ∈ B | 0 < c π p x ∧ c π p x < ∞}, posterior π p x A * c π p x ∂μ := by
  have mg := good_measurable (π := π) hp
  have eB : {x ∈ B | 0 < c π p x ∧ c π p x < ∞} = B ∩ good π p := rfl
  rw [joint_swap hp hA hB, eB, ← lintegral_inter_add_sdiff _ B mg]
  have z : ∫⁻ x in B \ good π p, ∫⁻ θ in A, ENNReal.ofReal (p θ x) ∂π ∂μ = 0 := by
    rw [setLIntegral_congr_fun_ae (hB.diff mg) (g := fun _ => 0)]
    · simp
    · filter_upwards [outside (π := π) hp hP] with x hx hxB
      exact le_antisymm ((setLIntegral_le_lintegral A _).trans_eq (hx hxB.2)) bot_le
  rw [z, add_zero]
  refine setLIntegral_congr_fun (hB.inter mg) fun x hx => ?_
  rw [posterior_apply _ _ _ hA, ENNReal.div_mul_cancel hx.2.1.ne' hx.2.2.ne]

end general

/-- The parameters of a coin. -/
abbrev Par := Ioo (0 : ℝ) 1

/-- The Lebesgue measure on `(0,1)`. -/
def lebesgue : Measure Par := Measure.comap Subtype.val volume

/-- The density of the Beta law on `(0,1)`. -/
def betaDensity (a b t : ℝ) : ℝ :=
  Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) * t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- The Beta law, a measure on `(0,1)`. -/
def betaLaw (a b : ℝ) : Measure Par := lebesgue.withDensity fun t => ENNReal.ofReal (betaDensity a b t)

/-- The constant of the Beta law. -/
def con (a b : ℝ) : ℝ := Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)

lemma con_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < con a b :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))

lemma density_measurable (a b : ℝ) : Measurable fun t : Par => ENNReal.ofReal (betaDensity a b t) := by
  unfold betaDensity; fun_prop

lemma density_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : Par) : 0 ≤ betaDensity a b t := by
  have := (con_pos ha hb).le
  have h0 : 0 ≤ (t : ℝ) := t.2.1.le
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2.le
  exact mul_nonneg (mul_nonneg this (Real.rpow_nonneg h0 _)) (Real.rpow_nonneg h1 _)

/-- The Beta integral: the total mass is `1`. -/
lemma mass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ t : Par, ENNReal.ofReal (betaDensity a b t) ∂lebesgue = 1 := by
  rw [← ProbabilityTheory.lintegral_betaPDF_eq_one ha hb, ProbabilityTheory.lintegral_betaPDF]
  refine (lintegral_subtype_comap measurableSet_Ioo
    fun t : ℝ => ENNReal.ofReal (betaDensity a b t)).trans ?_
  simp [betaDensity, ProbabilityTheory.beta]

lemma betaLaw_prob {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsProbabilityMeasure (betaLaw a b) :=
  ⟨by rw [betaLaw, withDensity_apply _ .univ, Measure.restrict_univ, mass ha hb]⟩

/-- Step 2: a multiple of `t^k (1-t)^l` raises the two exponents of the density. -/
lemma raise {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) (K : ℝ) (t : Par) :
    betaDensity a b t * (K * (t ^ k * (1 - (t : ℝ)) ^ l)) =
      K * (con a b / con (a + k) (b + l)) * betaDensity (a + k) (b + l) t := by
  have h0 : 0 < (t : ℝ) := t.2.1
  have h1 : 0 < 1 - (t : ℝ) := sub_pos.2 t.2.2
  have hc := (con_pos (a := a + k) (b := b + l) (by positivity) (by positivity)).ne'
  change con a b * _ * _ * _ = _ * (con (a + k) (b + l) * _ * _)
  rw [show a + k - 1 = (a - 1) + k by ring, show b + l - 1 = (b - 1) + l by ring,
    Real.rpow_add_natCast h0.ne', Real.rpow_add_natCast h1.ne']
  field_simp

/-- Step 2: the posterior after `k` heads and `l` tails; a constant factor `K` cancels. -/
lemma update {X : Type*} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {K : ℝ} (hK : 0 < K)
    {p : Par → X → ℝ} {x : X} (hp : ∀ t : Par, p t x = K * ((t : ℝ) ^ k * (1 - (t : ℝ)) ^ l)) :
    (0 < c (betaLaw a b) p x ∧ c (betaLaw a b) p x < ∞) ∧
      posterior (betaLaw a b) p x = betaLaw (a + k) (b + l) := by
  have ha' : 0 < a + k := by positivity
  have hb' : 0 < b + l := by positivity
  have mp : Measurable fun t : Par => ENNReal.ofReal (p t x) := by simp_rw [hp]; fun_prop
  set D := K * (con a b / con (a + k) (b + l))
  have hD : 0 < D := mul_pos hK (div_pos (con_pos ha hb) (con_pos ha' hb'))
  -- the constant is not computed but found from the total mass
  have e : (betaLaw a b).withDensity (fun t => ENNReal.ofReal (p t x)) =
      ENNReal.ofReal D • betaLaw (a + k) (b + l) := by
    rw [betaLaw, ← withDensity_mul _ (density_measurable a b) mp, betaLaw,
      ← withDensity_smul _ (density_measurable _ _)]
    congr 1; funext t
    change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal D * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (density_nonneg ha hb t), hp, raise ha hb, ENNReal.ofReal_mul hD.le]
  have hc : c (betaLaw a b) p x = ENNReal.ofReal D := by
    have := congrArg (fun m : Measure Par => m univ) e
    have pr := betaLaw_prob ha' hb'
    simpa [withDensity_apply _ MeasurableSet.univ, c] using this
  have h0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.2 hD).ne'
  refine ⟨by rw [hc]; exact ⟨ENNReal.ofReal_pos.2 hD, ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [posterior, e, hc, smul_smul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_smul]

/-- Step 3: the mean of the Beta law. -/
lemma mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∫ t, (t : ℝ) ∂betaLaw a b = a / (a + b) := by
  have ha' : 0 < a + 1 := by positivity
  have nn : 0 ≤ᵐ[betaLaw a b] fun t : Par => (t : ℝ) := .of_forall fun t => t.2.1.le
  have quot : con a b / con (a + 1) b = a / (a + b) := by
    unfold con
    rw [show a + 1 + b = (a + b) + 1 by ring, Real.Gamma_add_one ha.ne',
      Real.Gamma_add_one (by positivity : a + b ≠ 0)]
    have := (Real.Gamma_pos_of_pos ha).ne'
    have := (Real.Gamma_pos_of_pos hb).ne'
    have := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
    field_simp
  have e (t : Par) : ENNReal.ofReal (betaDensity a b t) * ENNReal.ofReal (t : ℝ) =
      ENNReal.ofReal (a / (a + b)) * ENNReal.ofReal (betaDensity (a + 1) b t) := by
    have := raise ha hb 1 0 1 t
    simp only [pow_one, pow_zero, mul_one, one_mul, Nat.cast_one, Nat.cast_zero, add_zero] at this
    rw [← ENNReal.ofReal_mul (density_nonneg ha hb t), this, quot, ENNReal.ofReal_mul (by positivity)]
  rw [integral_eq_lintegral_of_nonneg_ae nn (by fun_prop), betaLaw,
    lintegral_withDensity_eq_lintegral_mul _ (density_measurable a b) (by fun_prop)]
  simp only [Pi.mul_apply, e]
  rw [lintegral_const_mul _ (density_measurable _ _), mass ha' hb, mul_one,
    ENNReal.toReal_ofReal (by positivity)]

/-- The density of `n` tosses. -/
def tossDensity (n : ℕ) (t : Par) (x : Fin n → Bool) : ℝ := ∏ i, coinMass t (x i)

/-- The probability of `k` heads in `n` tosses, as a density for the counting measure on `ℕ`. -/
def countDensity (n : ℕ) (t : Par) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((t : ℝ) ^ k * (1 - (t : ℝ)) ^ (n - k))

/-- The tosses satisfy the hypotheses of part (a). -/
lemma toss_model (n : ℕ) : Measurable (Function.uncurry (tossDensity n)) ∧
    ∀ t : Par, IsProbabilityMeasure (tosses n t) ∧
      HasDensity (Measure.pi fun _ => .count) (tosses n t) (tossDensity n t) := by
  refine ⟨?_, fun t => ?_⟩
  · change Measurable fun q : Par × (Fin n → Bool) => ∏ i, coinMass q.1 (q.2 i)
    refine Finset.measurable_fun_prod _ fun i _ => ?_
    have m : MeasurableSet {q : Par × (Fin n → Bool) | q.2 i = true} :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const
    exact Measurable.ite m (by fun_prop) (by fun_prop)
  · have ht := Ioo_subset_Icc_self t.2
    have := coin_prob ht
    exact ⟨inferInstance, (coin_density ht).pi n⟩

/-- `countDensity` is the law of the number of heads. -/
lemma count_law (n k : ℕ) (t : Par) :
    (tosses n t).real {x | heads x = k} = countDensity n t k := by
  classical
  have card : (Finset.univ.filter fun x : Fin n → Bool => heads x = k).card = n.choose k := by
    rw [show n.choose k = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card by simp]
    refine Finset.card_nbij' (fun x => Finset.univ.filter fun i => x i = true)
      (fun s i => decide (i ∈ s)) (fun x hx => ?_) (fun s hs => ?_) (fun x _ => ?_) (fun s _ => ?_)
    · have := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      simpa [heads] using this
    · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      simpa [heads] using hs
    · funext i; simp
    · ext i; simp
  rw [← integral_indicator_one (.of_discrete), integral_tosses (Ioo_subset_Icc_self t.2),
    countDensity, ← card, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : heads x = k <;> simp [h]

/-- prob.statistics.bayes.proof. Part (a) for a general model, parts (b) and (c) for coins. -/
theorem bayes {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] (π : Measure Θ)
    [IsProbabilityMeasure π] (μ : Measure X) [SigmaFinite μ] (P : Θ → Measure X)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : Θ → X → ℝ) (hp : Measurable (Function.uncurry p))
    (hP : ∀ θ, HasDensity μ (P θ) (p θ)) :
    -- the law of the pair is the two-stage law, and the posterior is a probability measure
    (∀ A B, MeasurableSet A → MeasurableSet B → joint π μ p (A ×ˢ B) = ∫⁻ θ in A, P θ B ∂π) ∧
    (∀ x, 0 < c π p x → c π p x < ∞ → IsProbabilityMeasure (posterior π p x)) ∧
    -- (a)
    (∀ᵐ q ∂joint π μ p, 0 < c π p q.2 ∧ c π p q.2 < ∞) ∧
    (∀ A B, MeasurableSet A → MeasurableSet B → joint π μ p (A ×ˢ B) =
      ∫⁻ x in {x ∈ B | 0 < c π p x ∧ c π p x < ∞}, posterior π p x A * c π p x ∂μ) ∧
    ∀ a b : ℝ, 0 < a → 0 < b → IsProbabilityMeasure (betaLaw a b) ∧
      -- (b), for the whole sequence and for the number of heads
      (∀ (n : ℕ) (x : Fin n → Bool), posterior (betaLaw a b) (tossDensity n) x =
        betaLaw (a + heads x) (b + n - heads x)) ∧
      (∀ (n k : ℕ) (t : Par), (tosses n t).real {x | heads x = k} = countDensity n t k) ∧
      (∀ n k : ℕ, k ≤ n → posterior (betaLaw a b) (countDensity n) k = betaLaw (a + k) (b + n - k)) ∧
      -- (c)
      ∫ t, (t : ℝ) ∂betaLaw a b = a / (a + b) ∧
      (∀ n k : ℕ, k ≤ n → ∫ t, (t : ℝ) ∂betaLaw (a + k) (b + n - k) = (a + k) / (a + b + n)) ∧
      ∀ n k : ℕ, 1 ≤ n → (a + k) / (a + b + n) =
        (a + b) / (a + b + n) * (a / (a + b)) + n / (a + b + n) * (k / n) := by
  refine ⟨fun A B hA hB => joint_stage hp hP hA hB, fun x => posterior_prob, almostSurely hp hP,
    fun A B hA hB => formula hp hP hA hB, fun a b ha hb => ⟨betaLaw_prob ha hb, fun n x => ?_,
    count_law, fun n k hk => ?_, mean ha hb, fun n k hk => ?_, fun n k hn => ?_⟩⟩
  · have := (update (K := 1) ha hb one_pos (k := heads x) (l := n - heads x) (p := tossDensity n)
      (x := x) (fun t => by rw [one_mul, tossDensity, prod_coinMass])).2
    rwa [Nat.cast_sub (heads_le x), ← add_sub_assoc] at this
  · have := (update ha hb (Nat.cast_pos.2 (Nat.choose_pos hk)) (k := k) (l := n - k)
      (p := countDensity n) (x := k) (fun t => rfl)).2
    rwa [Nat.cast_sub hk, ← add_sub_assoc] at this
  · have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    rw [mean (by positivity) (by linarith)]
    congr 1; ring
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < a + b := by positivity
    field_simp

end Arche.Lessons.Statistics.Bayes
