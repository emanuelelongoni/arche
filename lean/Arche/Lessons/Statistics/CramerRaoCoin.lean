import Arche.Lessons.Statistics.CramerRao

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.Statistics.Defs Arche.Lessons.Statistics.CramerRao
noncomputable section
namespace Arche.Lessons.Statistics.CramerRaoCoin

lemma unit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht

lemma coinMass_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (b : Bool) : 0 < coinMass t b := by
  cases b
  · simpa [coinMass] using ht.2
  · simpa [coinMass] using ht.1

lemma deriv_coinMass (t : ℝ) (b : Bool) : deriv (fun s => coinMass s b) t = if b then 1 else -1 := by
  cases b <;> simp [coinMass]

/-- The score of one toss: `1/θ` for heads and `-1/(1-θ)` for tails. -/
lemma score_coin {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    score coinMass t b = if b then 1 / t else -(1 / (1 - t)) := by
  rw [score, ite_eq_left (coinMass_pos ht b), dp, deriv_coinMass]
  cases b <;> simp [coinMass, neg_div]

/-- On a finite set the bound (3) follows from the continuity of the derivatives. -/
lemma smooth {n : ℕ} (S : (Fin n → Bool) → ℝ) :
    Smooth (Measure.pi fun _ : Fin n => (Measure.count : Measure Bool)) (Ioo 0 1) (tosses n)
      (prodDensity coinMass n) S := by
  have cd (x : Fin n → Bool) : ContDiff ℝ 1 fun t => prodDensity coinMass n t x := by
    unfold prodDensity
    refine contDiff_prod fun i _ => ?_
    unfold coinMass
    cases x i <;> simp <;> fun_prop
  have pos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : Fin n → Bool) : 0 < prodDensity coinMass n t x :=
    Finset.prod_pos fun i _ => coinMass_pos ht _
  refine ⟨isOpen_Ioo, ordConnected_Ioo, fun t ht => ?_, fun t ht => ?_, fun t ht t' ht' => ?_,
    fun x t _ => (cd x).differentiable one_ne_zero t, fun t ht => ?_⟩
  · have := coin_prob (unit ht); infer_instance
  · have := coin_prob (unit ht); exact (coin_density (unit ht)).pi n
  · ext x; simp [pos t ht, pos t' ht']
  · have ev : ∀ᶠ s in 𝓝 t, ∀ x, |dp (prodDensity coinMass n) s x| <
        |dp (prodDensity coinMass n) t x| + 1 :=
      eventually_all.2 fun x => (((cd x).continuous_deriv le_rfl).abs.tendsto t).eventually_lt_const
        (lt_add_one _)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
    refine ⟨Ioo 0 1 ∩ Metric.ball t ε, inter_subset_left, isOpen_Ioo.inter Metric.isOpen_ball,
      ordConnected_Ioo.inter (convex_ball t ε).ordConnected, ⟨ht, Metric.mem_ball_self hε⟩,
      fun x => |dp (prodDensity coinMass n) t x| + 1, .of_discrete, fun x => by positivity,
      fun s hs x => (hb s hs.2 x).le, .of_finite⟩

/-- The law and the density of one toss are those of a list of length one; here directly. -/
lemma smoothOne : Smooth (.count : Measure Bool) (Ioo 0 1) coin coinMass (fun _ => 0) := by
  refine ⟨isOpen_Ioo, ordConnected_Ioo, fun t ht => coin_prob (unit ht),
    fun t ht => coin_density (unit ht), fun t ht t' ht' => ?_, fun b t _ => ?_, fun t ht => ?_⟩
  · ext x; simp [coinMass_pos ht, coinMass_pos ht']
  · unfold coinMass; cases b <;> simp; fun_prop
  · refine ⟨Ioo 0 1, Subset.rfl, isOpen_Ioo, ordConnected_Ioo, ht, fun _ => 1, .of_discrete,
      fun _ => zero_le_one, fun s _ b => ?_, .of_finite⟩
    rw [dp, deriv_coinMass]; cases b <;> simp

/-- The information of one toss. -/
lemma info_coin {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    info coin coinMass t = ENNReal.ofReal (1 / (t * (1 - t))) := by
  have := coin_prob (unit ht)
  have h0 := ht.1.ne'
  have h1 := (sub_pos.2 ht.2).ne'
  rw [info, ← ofReal_integral_eq_lintegral_ofReal .of_finite (.of_forall fun x => sq_nonneg _),
    (coin_density (unit ht)).integral_eq, integral_count, Fintype.sum_bool, score_coin ht,
    score_coin ht]
  congr 1
  simp only [coinMass, ite_true, Bool.false_eq_true, ite_false]
  field_simp; ring

/-- The proportion of heads. -/
def proportion (n : ℕ) (x : Fin n → Bool) : ℝ := heads x / n

lemma heads_sum {n : ℕ} (x : Fin n → Bool) : (heads x : ℝ) = ∑ i, if x i then (1 : ℝ) else 0 := by
  rw [heads, Finset.card_filter]; push_cast; rfl

lemma proportion_mean {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ x, proportion n x ∂tosses n t = t := by
  have := coin_prob (unit ht)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e (i : Fin n) : ∫ x : Fin n → Bool, (if x i then (1 : ℝ) else 0) ∂tosses n t = t := by
    refine (integral_comp_eval (μ := fun _ : Fin n => coin t) (i := i)
      (f := fun b : Bool => if b then (1 : ℝ) else 0) Measurable.of_discrete.aestronglyMeasurable).trans ?_
    rw [(coin_density (unit ht)).integral_eq, integral_count]
    simp [coinMass]
  simp_rw [proportion, heads_sum]
  rw [integral_div, integral_finsetSum _ fun i _ => .of_finite]
  simp_rw [e]
  simp; field_simp

/-- The example in prob.statistics.cramer-rao: the score and the information of one toss, the bound
`θ(1-θ)/n` for all unbiased estimators from `n ≥ 1` tosses, and the proportion of heads, which is
unbiased and has exactly this variance. -/
theorem coinExample {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    score coinMass t true = 1 / t ∧ score coinMass t false = -(1 / (1 - t)) ∧
    info coin coinMass t = ENNReal.ofReal (1 / t + 1 / (1 - t)) ∧
    1 / t + 1 / (1 - t) = 1 / (t * (1 - t)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ S : (Fin n → Bool) → ℝ, (∀ s ∈ Ioo (0 : ℝ) 1, ∫ x, S x ∂tosses n s = s) →
        Var[S; tosses n t] ≥ t * (1 - t) / n) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∫ x, proportion n x ∂tosses n s = s) ∧
      Var[proportion n; tosses n t] = t * (1 - t) / n := by
  have h0 := ht.1.ne'
  have h1 := (sub_pos.2 ht.2).ne'
  have p0 := ht.1
  have p1 := sub_pos.2 ht.2
  have s : 1 / t + 1 / (1 - t) = 1 / (t * (1 - t)) := by field_simp; ring
  refine ⟨by simp [score_coin ht], by simp [score_coin ht], by rw [s, info_coin ht], s, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨-, sc, iN⟩ := (cramerRao (S := fun _ => 0)).2 smoothOne t ht
    (by rw [info_coin ht]; exact ENNReal.ofReal_lt_top) n
  have iN' : info (tosses n) (prodDensity coinMass n) t = ENNReal.ofReal (n / (t * (1 - t))) := by
    change info (fun s => Measure.pi fun _ : Fin n => coin s) _ t = _
    rw [iN, info_coin ht, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le]
    congr 1; field_simp
  have pos : 0 < n / (t * (1 - t)) := by positivity
  have c1 : 0 < info (tosses n) (prodDensity coinMass n) t := by rw [iN']; simpa using pos
  have c2 : info (tosses n) (prodDensity coinMass n) t < ∞ := by rw [iN']; exact ENNReal.ofReal_lt_top
  have val : 1 / (info (tosses n) (prodDensity coinMass n) t).toReal = t * (1 - t) / n := by
    rw [iN', ENNReal.toReal_ofReal pos.le]; field_simp
  have fin (S : (Fin n → Bool) → ℝ) : ∀ θ ∈ Ioo (0 : ℝ) 1, Integrable (fun x => S x ^ 2) (tosses n θ) :=
    fun θ hθ => by have := coin_prob (unit hθ); exact .of_finite
  refine ⟨fun S hS => ?_, fun s hs => proportion_mean hn hs, ?_⟩
  · rw [← val]
    exact ((cramerRao).1 (smooth S) .of_discrete (fin S)).2.1 hS t ht c1 c2
  · -- the case of equality
    have eq := (((cramerRao).1 (smooth (proportion n)) .of_discrete (fin _)).2.2 t ht c1 c2).2
      ⟨t * (1 - t) / n, by
        filter_upwards [sc] with x hx
        rw [hx, proportion_mean hn ht, proportion, heads_sum]
        have e (i : Fin n) : score coinMass t (x i) =
            ((if x i then (1 : ℝ) else 0) - t) / (t * (1 - t)) := by
          rw [score_coin ht]; cases x i <;> simp <;> field_simp
        simp_rw [e]
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        simp; field_simp⟩
    have d : (fun s => ∫ x, proportion n x ∂tosses n s) =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using proportion_mean hn hs
    rw [eq, d.deriv_eq, deriv_id, one_pow, val]

end Arche.Lessons.Statistics.CramerRaoCoin
