import Arche.Lessons.Statistics.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.FalseRate

abbrev Pos := {t : ℝ // 0 < t}

/-- The claim `prob.statistics.false-rate`: densities for the Lebesgue measure, and variances in
`[0,∞]`. -/
def Claim : Prop := ∀ (P : Pos → Measure ℝ) (p : Pos → ℝ → ℝ),
  (∀ θ, IsProbabilityMeasure (P θ)) → (∀ θ, HasDensity volume (P θ) (p θ)) →
  ∀ θ : Pos, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ S : (Fin n → ℝ) → ℝ,
    IsUnbiased (fun t => Measure.pi fun _ : Fin n => P t) (fun t => (t : ℝ)) S →
    ENNReal.ofReal (c / n) ≤ eVar[S; Measure.pi fun _ : Fin n => P θ]

/-- The density of the largest of `n` observations; for `n = 1` it is the uniform density. -/
def den (n : ℕ) (θ y : ℝ) : ℝ := if 0 ≤ y ∧ y ≤ θ then n * y ^ (n - 1) / θ ^ n else 0

/-- The uniform density on `[0,θ]`. -/
def p (θ y : ℝ) : ℝ := if 0 ≤ y ∧ y ≤ θ then 1 / θ else 0

lemma p_eq (θ : ℝ) : p θ = den 1 θ := by
  funext y; simp [p, den]

lemma den_nonneg (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (y : ℝ) : 0 ≤ den n θ y := by
  unfold den
  split_ifs with h
  · have := h.1; positivity
  · exact le_rfl

lemma den_eq (n : ℕ) (θ : ℝ) :
    den n θ = (Icc 0 θ).indicator fun y => n * y ^ (n - 1) / θ ^ n := by
  funext y; simp [den, indicator_apply, mem_Icc]

lemma den_measurable (n : ℕ) (θ : ℝ) : Measurable (den n θ) := by
  rw [den_eq]
  exact Measurable.indicator (by fun_prop) measurableSet_Icc

/-- The law with the density `den n θ`. -/
def law (n : ℕ) (θ : ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (den n θ y)

lemma law_density (n : ℕ) {θ : ℝ} (hθ : 0 < θ) : HasDensity volume (law n θ) (den n θ) :=
  ⟨den_nonneg n hθ, den_measurable n θ, fun _ hA => withDensity_apply _ hA⟩

lemma law_apply {n : ℕ} (hn : 1 ≤ n) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) {A : Set ℝ}
    (hA : MeasurableSet A) (hAa : A ∩ Icc 0 θ = Icc 0 a) :
    law n θ A = ENNReal.ofReal ((a / θ) ^ n) := by
  have e (y : ℝ) : ENNReal.ofReal (den n θ y) =
      (Icc 0 θ).indicator (fun y => ENNReal.ofReal (n * y ^ (n - 1) / θ ^ n)) y := by
    rw [den_eq]; by_cases h : y ∈ Icc 0 θ <;> simp [h]
  have ci : IntegrableOn (fun y : ℝ => n * y ^ (n - 1) / θ ^ n) (Icc 0 a) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  rw [law, withDensity_apply _ hA]
  simp_rw [e]
  rw [setLIntegral_indicator measurableSet_Icc, inter_comm, hAa,
    ← ofReal_integral_eq_lintegral_ofReal ci]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    have : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub hn]; simp
    rw [this, Nat.sub_add_cancel hn, div_pow, zero_pow (by omega)]
    field_simp; ring
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have := hy.1
    exact div_nonneg (by positivity) (by positivity)

lemma law_prob {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) : IsProbabilityMeasure (law n θ) :=
  ⟨by rw [law_apply hn hθ hθ.le .univ (univ_inter _), div_self hθ.ne']; simp⟩

/-- The distribution function. -/
lemma law_Iic {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    law n θ (Iic x) = if x < 0 then 0 else ENNReal.ofReal ((min x θ / θ) ^ n) := by
  split_ifs with hx
  · rw [(law_density n hθ).law _ measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic
      (g := fun _ => 0) fun y hy => ?_]
    · simp
    · have : ¬ 0 ≤ y := not_le.2 (lt_of_le_of_lt hy hx)
      simp [den, this]
  · refine law_apply hn hθ (le_min (not_lt.1 hx) hθ.le) measurableSet_Iic ?_
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto

/-- The moments. -/
lemma moment {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Integrable (fun y => y ^ k) (law n θ) ∧ ∫ y, y ^ k ∂law n θ = n / (n + k) * θ ^ k := by
  have e : (fun y => y ^ k * den n θ y) =
      (Icc 0 θ).indicator fun y => n * y ^ (n - 1 + k) / θ ^ n := by
    funext y; rw [den_eq]
    by_cases h : y ∈ Icc 0 θ
    · simp only [h, indicator_of_mem]; rw [pow_add]; ring
    · simp [h]
  constructor
  · rw [(law_density n hθ).integrable_iff, e]
    exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  · rw [(law_density n hθ).integral_eq, e, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hθ.le,
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    have : ((n - 1 + k : ℕ) : ℝ) + 1 = n + k := by push_cast [Nat.cast_sub hn]; ring
    rw [this, show n - 1 + k + 1 = n + k by omega, zero_pow (by omega), pow_add]
    have : (0 : ℝ) < n := by positivity
    field_simp; ring

/-- The largest observation. -/
def M {n : ℕ} (x : Fin n → ℝ) : ℝ := ⨆ i, x i

lemma M_measurable (n : ℕ) : Measurable (M (n := n)) := .iSup fun i => measurable_pi_apply i

lemma M_le {n : ℕ} (hn : 1 ≤ n) (a : ℝ) : (M ⁻¹' Iic a : Set (Fin n → ℝ)) = univ.pi fun _ => Iic a := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext x
  simp [M, ciSup_le_iff (Set.finite_range x).bddAbove, Pi.le_def]

/-- `n` independent observations with the uniform law. -/
abbrev sample (n : ℕ) (θ : ℝ) : Measure (Fin n → ℝ) := Measure.pi fun _ => law 1 θ

/-- `M` has the density `n x^(n-1)/θ^n` on `[0,θ]`. -/
lemma M_law {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) : (sample n θ).map M = law n θ := by
  have := law_prob le_rfl hθ
  have := law_prob hn hθ
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (M_measurable n) measurableSet_Iic, M_le hn, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, law_Iic le_rfl hθ, law_Iic hn hθ]
  split_ifs with h
  · exact zero_pow (by omega)
  · have : 0 ≤ min a θ / θ := div_nonneg (le_min (not_lt.1 h) hθ.le) hθ.le
    rw [pow_one, ENNReal.ofReal_pow this]

lemma M_moment {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Integrable (fun x => M x ^ k) (sample n θ) ∧
      ∫ x, M x ^ k ∂sample n θ = n / (n + k) * θ ^ k := by
  have h := moment hn hθ k
  rw [← M_law hn hθ] at h
  have m : AEStronglyMeasurable (fun y : ℝ => y ^ k) ((sample n θ).map M) := by fun_prop
  rw [integrable_map_measure m (M_measurable n).aemeasurable,
    integral_map (M_measurable n).aemeasurable m] at h
  exact h

/-- The estimator. -/
def S (n : ℕ) (x : Fin n → ℝ) : ℝ := (n + 1) / n * M x

lemma unbiased {n : ℕ} (hn : 1 ≤ n) :
    IsUnbiased (fun t : Pos => sample n t) (fun t => (t : ℝ)) (S n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  refine ⟨(M_measurable n).const_mul _, fun θ => ?_, fun θ => ?_⟩
  · have := (M_moment hn θ.2 1).1
    simp only [pow_one] at this
    exact this.const_mul _
  · have := (M_moment hn θ.2 1).2
    simp only [pow_one, Nat.cast_one] at this
    unfold S
    rw [integral_const_mul, this]
    field_simp

lemma memLp {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) : MemLp (S n) 2 (sample n θ) :=
  ((memLp_two_iff_integrable_sq (M_measurable n).aestronglyMeasurable).2
    (M_moment hn hθ 2).1).const_mul _

lemma variance {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    Var[S n; sample n θ] = θ ^ 2 / (n * (n + 2)) := by
  have := law_prob le_rfl hθ
  have hn0 : (0 : ℝ) < n := by positivity
  have h2 := (M_moment hn hθ 2).2
  push_cast at h2
  have m : ∫ x, S n x ∂sample n θ = θ := (unbiased hn).mean ⟨θ, hθ⟩
  rw [variance_eq_sub (memLp hn hθ), m]
  have e : ∫ x, (S n ^ 2) x ∂sample n θ = ((n + 1 : ℝ) / n) ^ 2 * (n / (n + 2) * θ ^ 2) := by
    rw [← h2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.pow_apply, S]; ring
  rw [e]
  field_simp; ring

/-- prob.statistics.false-rate.witness. The claim is false, for every `θ`, for the uniform laws.
Then the distribution function, the density and the moments of the largest observation, the
unbiased estimator and its variance; and the condition of the theorem of Cramér and Rao fails. -/
theorem falseRate : ¬ Claim ∧
    (∀ θ : ℝ, 0 < θ → HasDensity volume (law 1 θ) (p θ) ∧ IsProbabilityMeasure (law 1 θ)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ, 0 < θ →
      (∀ x, 0 ≤ x → x ≤ θ → (sample n θ).real {y | M y ≤ x} = (x / θ) ^ n) ∧
      HasDensity volume ((sample n θ).map M)
        (fun x => if 0 ≤ x ∧ x ≤ θ then n * x ^ (n - 1) / θ ^ n else 0) ∧
      ∫ x, M x ∂sample n θ = n / (n + 1) * θ ∧ ∫ x, M x ^ 2 ∂sample n θ = n / (n + 2) * θ ^ 2 ∧
      Var[fun x => (n + 1) / n * M x; sample n θ] = ((n + 1) ^ 2 / (n * (n + 2)) - 1) * θ ^ 2 ∧
      Var[fun x => (n + 1) / n * M x; sample n θ] = θ ^ 2 / (n * (n + 2))) ∧
    (∀ n : ℕ, 1 ≤ n → IsUnbiased (fun t : Pos => sample n t) (fun t => (t : ℝ))
      fun x => (n + 1) / n * M x) ∧
    (∀ θ : ℝ, 0 < θ → ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c / n ≤ θ ^ 2 / (n * (n + 2))) ∧
    (∀ θ θ' : ℝ, 0 < θ → θ < θ' → {x | 0 < p θ x} ≠ {x | 0 < p θ' x} ∧ law 1 θ {x | θ < x} = 0) := by
  have no (θ : ℝ) (hθ : 0 < θ) :
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c / n ≤ θ ^ 2 / (n * (n + 2)) := by
    rintro ⟨c, hc, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (θ ^ 2 / c)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have := h n (by exact_mod_cast hn0)
    rw [div_le_div_iff₀ hn0 (by positivity)] at this
    rw [div_lt_iff₀ hc] at hn
    have : c * (n + 2) ≤ θ ^ 2 := by
      by_contra! hlt
      nlinarith
    nlinarith
  refine ⟨fun hc => ?_, fun θ hθ => ⟨?_, law_prob le_rfl hθ⟩, fun n hn θ hθ => ⟨fun x hx hx' => ?_,
    ?_, ?_, ?_, ?_, variance hn hθ⟩, fun n => unbiased, no, fun θ θ' hθ h => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨c, hc0, h⟩ := hc (fun t => law 1 t) (fun t => den 1 t) (fun t => law_prob le_rfl t.2)
      (fun t => law_density 1 t.2) ⟨1, one_pos⟩
    refine no 1 one_pos ⟨c, hc0, fun n hn => ?_⟩
    have := law_prob le_rfl one_pos
    have v := h n hn (S n) (unbiased hn)
    rw [← ofReal_variance (memLp hn one_pos), variance hn one_pos] at v
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 v
  · rw [p_eq]; exact law_density 1 hθ
  · have e : {y : Fin n → ℝ | M y ≤ x} = M ⁻¹' Iic x := rfl
    rw [e, Measure.real, ← Measure.map_apply (M_measurable n) measurableSet_Iic, M_law hn hθ,
      law_Iic hn hθ, ite_eq_right (not_lt.2 hx), min_eq_left hx', ENNReal.toReal_ofReal (by positivity)]
  · rw [M_law hn hθ]; exact law_density n hθ
  · simpa using (M_moment hn hθ 1).2
  · simpa using (M_moment hn hθ 2).2
  · refine (variance hn hθ).trans ?_
    have hn0 : (0 : ℝ) < n := by positivity
    field_simp; ring
  · have h' : θ' ∈ {x | 0 < p θ' x} := by
      have : 0 < θ' := hθ.trans h
      simp [p, this.le, this]
    rw [← he] at h'
    have h' : 0 < p θ θ' := h'
    rw [p, ite_eq_right fun hh => absurd hh.2 (not_le.2 h)] at h'
    exact lt_irrefl _ h'
  · change law 1 θ (Ioi θ) = 0
    rw [(law_density 1 hθ).law _ measurableSet_Ioi, setLIntegral_congr_fun measurableSet_Ioi
      (g := fun _ => 0) fun y hy => ?_]
    · simp
    · have : ¬ y ≤ θ := not_le.2 hy
      simp [den, this]

end Arche.Lessons.Statistics.FalseRate
