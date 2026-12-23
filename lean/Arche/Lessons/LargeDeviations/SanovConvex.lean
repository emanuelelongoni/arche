import Arche.Lessons.LargeDeviations.Projection

namespace Arche.Lessons.LargeDeviations.SanovConvex
open Finset Real Filter Topology MeasureTheory ProbabilityTheory
open LargeDeviations.Types LargeDeviations.Projection
noncomputable section
set_option linter.deprecated false
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem sum_along {n : ℕ} (x : Fin n → S) (f : S → ℝ) :
    ∑ i, f (x i) = ∑ a, (count x a : ℝ) * f a := by
  simp only [count, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp

omit [DecidableEq S] in
/-- Step 1, the expectation of `H = h(X₁)⋯h(Xₙ)` with `h = p*/q` is `1`. -/
theorem expectation_one {q : S → ℝ} (hq : ∀ a, 0 < q a) (ps : stdSimplex ℝ S) (n : ℕ) :
    ∑ x : Fin n → S, weight q x * ∏ i, (ps.1 (x i) / q (x i)) = 1 := by
  rw [← sum_weight ps.2.2 n]
  refine sum_congr rfl fun x _ => ?_
  rw [weight, weight, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_div_cancel₀ _ (hq _).ne'

/-- Step 1, frequencies in `Γ` force a large value of `H`. -/
theorem large_product {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    (conv : Convex ℝ (Subtype.val '' Γ)) {ps : stdSimplex ℝ S} (hs : IsNearest Γ q ps)
    {n : ℕ} (hn : n ≠ 0) (x : Fin n → S) (hx : freq x ∈ Subtype.val '' Γ) :
    exp (n * kl ps.1 q) ≤ ∏ i, (ps.1 (x i) / q (x i)) := by
  obtain ⟨p, hp, e⟩ := hx
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨h1, -⟩ := pythagoras hq conv hs hp
  have h2 := (at_minimum hq conv hs hp).2
  -- all observations lie in `A`
  have pos (i : Fin n) : 0 < ps.1 (x i) := by
    refine (ps.2.1 _).lt_of_ne' fun h => ?_
    have h3 := h1 _ h
    rw [e, freq, div_eq_zero_iff, or_iff_left hn'.ne', Nat.cast_eq_zero] at h3
    have h4 := (sum_eq_zero_iff.mp h3) i (mem_univ i)
    simp at h4
  have h3 : ∏ i, (ps.1 (x i) / q (x i)) = exp (∑ i, log (ps.1 (x i) / q (x i))) := by
    rw [exp_sum]
    exact prod_congr rfl fun i _ => (exp_log (div_pos (pos i) (hq _))).symm
  rw [h3, exp_le_exp, sum_along x fun a => log (ps.1 a / q a)]
  have h4 : ∑ a, (count x a : ℝ) * log (ps.1 a / q a) =
      n * ∑ a, p.1 a * log (ps.1 a / q a) := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [e, freq]; field_simp
  rw [h4]
  exact mul_le_mul_of_nonneg_left h2 hn'.le

/-- Step 1: part (a), for the product weight. -/
theorem upper {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    (conv : Convex ℝ (Subtype.val '' Γ)) {ps : stdSimplex ℝ S} (hs : IsNearest Γ q ps)
    {n : ℕ} (hn : n ≠ 0) :
    Pr q n (fun x => freq x ∈ Subtype.val '' Γ) ≤ exp (-(n * kl ps.1 q)) := by
  have markov : exp (n * kl ps.1 q) * Pr q n (fun x => freq x ∈ Subtype.val '' Γ) ≤ 1 := by
    rw [← expectation_one hq ps n, Pr, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have w := weight_nonneg (fun a => (hq a).le) x
    split_ifs with h
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (large_product hq conv hs hn x h) w
    · rw [mul_zero]
      exact mul_nonneg w (prod_nonneg fun i _ => div_nonneg (ps.2.1 _) (hq _).le)
  rwa [exp_neg, ← one_div, le_div_iff₀' (exp_pos _)]

/-! ### Step 2: the interior -/

omit [DecidableEq S] in
theorem mem_interior_iff {Γ : Set (stdSimplex ℝ S)} {p : stdSimplex ℝ S} :
    p ∈ interior Γ ↔
      ∃ ε > 0, ∀ r : stdSimplex ℝ S, (∀ a, |r.1 a - p.1 a| < ε) → r ∈ Γ := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine exists_congr fun ε => and_congr_right fun hε => forall_congr' fun r => ?_
  rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]
  simp only [Real.dist_eq]

/-- `(1 - l) p + l r`. -/
def mix (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) (p r : stdSimplex ℝ S) : stdSimplex ℝ S :=
  ⟨(1 - l) • p.1 + l • r.1,
    convex_stdSimplex ℝ S p.2 r.2 (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 l)⟩

omit [DecidableEq S] in
theorem mix_apply (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) (p r : stdSimplex ℝ S) (a : S) :
    (mix l h0 h1 p r).1 a = (1 - l) * p.1 a + l * r.1 a := rfl

omit [DecidableEq S] in
/-- The interior contains a distribution without zeros. -/
theorem exists_pos_interior {Γ : Set (stdSimplex ℝ S)} (h : (interior Γ).Nonempty) :
    ∃ p ∈ interior Γ, ∀ a, 0 < p.1 a := by
  obtain ⟨g, hg⟩ := h
  have hS : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using g.2.2
  have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  let v : stdSimplex ℝ S := ⟨fun _ => 1 / Fintype.card S, fun _ => by positivity, by
    simp [hc.ne']⟩
  obtain ⟨ε, hε, hball⟩ := mem_interior_iff.mp (by rwa [interior_interior] :
    g ∈ interior (interior Γ))
  have l0 : 0 < min (ε / 2) 1 := by positivity
  refine ⟨mix (min (ε / 2) 1) l0.le (min_le_right _ _) g v, hball _ fun a => ?_, fun a => ?_⟩
  · rw [mix_apply, show ∀ l x y : ℝ, (1 - l) * x + l * y - x = l * (y - x) by intros; ring,
      abs_mul, abs_of_pos l0]
    have b1 := (mem_Icc_of_mem_stdSimplex v.2 a)
    have b2 := (mem_Icc_of_mem_stdSimplex g.2 a)
    have : |v.1 a - g.1 a| ≤ 1 := abs_le.mpr ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
    calc _ ≤ min (ε / 2) 1 * 1 := mul_le_mul_of_nonneg_left this l0.le
      _ < ε := by linarith [min_le_left (ε / 2) 1]
  · rw [mix_apply]
    have : 0 < v.1 a := by simp only [v]; positivity
    have h1 := mul_nonneg (sub_nonneg.mpr (min_le_right (ε / 2) 1)) (g.2.1 a)
    linarith [mul_pos l0 this]

omit [DecidableEq S] in
/-- The points between `p*` and an interior point without zeros are interior points. -/
theorem mix_mem_interior {Γ : Set (stdSimplex ℝ S)} (conv : Convex ℝ (Subtype.val '' Γ))
    {ps p₀ : stdSimplex ℝ S} (hs : ps ∈ Γ) (h₀ : p₀ ∈ interior Γ) (pos : ∀ a, 0 < p₀.1 a)
    {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) : mix l l0.le l1 ps p₀ ∈ interior Γ := by
  obtain ⟨ε', hε', hball⟩ := mem_interior_iff.mp h₀
  obtain ⟨ε, hε, hle, hp₀⟩ : ∃ ε > 0, ε ≤ ε' ∧ ∀ a, ε ≤ p₀.1 a := by
    have hS : Nonempty S := by
      by_contra h
      rw [not_nonempty_iff] at h
      simpa using p₀.2.2
    obtain ⟨b, hb⟩ := Finite.exists_min p₀.1
    exact ⟨min ε' (p₀.1 b), lt_min hε' (pos b), min_le_left _ _,
      fun a => (min_le_right _ _).trans (hb a)⟩
  refine mem_interior_iff.mpr ⟨l * ε, mul_pos l0 hε, fun r hr => ?_⟩
  -- `p' = p₀ + (r - p_l) / l`
  have near (a : S) : |(r.1 a - (mix l l0.le l1 ps p₀).1 a) / l| < ε := by
    rw [abs_div, abs_of_pos l0, div_lt_iff₀' l0]; exact hr a
  let p' : stdSimplex ℝ S := ⟨fun a => p₀.1 a + (r.1 a - (mix l l0.le l1 ps p₀).1 a) / l,
    fun a => by linarith [(abs_lt.mp (near a)).1, hp₀ a], by
      rw [sum_add_distrib, ← sum_div, sum_sub_distrib, p₀.2.2, r.2.2,
        (mix l l0.le l1 ps p₀).2.2]; simp⟩
  have hp' : p' ∈ Γ := hball p' fun a => by
    simp only [p', add_sub_cancel_left]; exact (near a).trans_le hle
  obtain ⟨m, hm, e⟩ := conv ⟨ps, hs, rfl⟩ ⟨p', hp', rfl⟩ (sub_nonneg.mpr l1) l0.le
    (sub_add_cancel 1 l)
  have : m = r := by
    refine Subtype.ext (e.trans (funext fun a => ?_))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p', mix_apply]
    field_simp
    ring
  exact this ▸ hm

omit [DecidableEq S] in
/-- Step 2: the infimum over the interior is `D(Γ)`. -/
theorem interior_inf {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)}
    (conv : Convex ℝ (Subtype.val '' Γ)) (h : (interior Γ).Nonempty) {ps : stdSimplex ℝ S}
    (hs : IsNearest Γ q ps) : ⨅ p ∈ interior Γ, D p.1 q = D ps.1 q := by
  refine le_antisymm ?_ (hs.2.trans_le (biInf_mono fun p hp => interior_subset hp))
  obtain ⟨p₀, h₀, pos⟩ := exists_pos_interior h
  let c : ℝ → S → ℝ := fun l => (1 - l) • ps.1 + l • p₀.1
  have cont : Continuous fun l => kl (c l) q := (continuous_kl hq).comp (by fun_prop)
  have lim : Tendsto (fun l => (kl (c l) q : EReal)) (𝓝[>] 0) (𝓝 (D ps.1 q)) := by
    rw [D_eq_of_pos hq]
    have : Tendsto (fun l => kl (c l) q) (𝓝[>] 0) (𝓝 (kl (c 0) q)) :=
      cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have e : c 0 = ps.1 := by simp [c]
    rw [e] at this
    exact (continuous_coe_real_ereal.tendsto _).comp this
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with l hl
  rw [← D_eq_of_pos hq]
  exact iInf₂_le (mix l hl.1.le hl.2 ps p₀) (mix_mem_interior conv hs.1 h₀ pos hl.1 hl.2)

/-- The lower bound of Sanov if the infimum over the interior is known. -/
theorem lower {q : S → ℝ} (hq : ∀ a, 0 < q a) {Γ : Set (stdSimplex ℝ S)} {ps : stdSimplex ℝ S}
    (h : ⨅ p ∈ interior Γ, D p.1 q = D ps.1 q) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, exp (-(n * (kl ps.1 q + η))) ≤
      Pr q n fun x => freq x ∈ Subtype.val '' Γ := by
  obtain ⟨p, hp, h1⟩ : ∃ p ∈ interior Γ, kl p.1 q < kl ps.1 q + η / 2 := by
    by_contra hcon
    push Not at hcon
    have : ((kl ps.1 q + η / 2 : ℝ) : EReal) ≤ (kl ps.1 q : ℝ) := by
      rw [← D_eq_of_pos hq, ← h]
      exact le_iInf₂ fun p hp => by
        rw [D_eq_of_pos hq]; exact EReal.coe_le_coe_iff.mpr (hcon p hp)
    linarith [EReal.coe_le_coe_iff.mp this]
  filter_upwards [sanov_lower hq Γ p hp (half_pos hη)] with n hn
  refine le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg))) hn
  linarith

/-- prob.deviations.sanov.proof. Parts (a) and (b), with `d = D(Γ)`. -/
theorem sanov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace S] [MeasurableSingletonClass S] {X : ℕ → Ω → S} {q : S → ℝ}
    (hq : ∀ a, 0 < q a) (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (law : ∀ i a, μ.real (X i ⁻¹' {a}) = q a)
    {Γ : Set (stdSimplex ℝ S)} (ne : Γ.Nonempty) (closed : IsClosed Γ)
    (conv : Convex ℝ (Subtype.val '' Γ)) :
    ∃ d : ℝ, IsLeast ((fun p : stdSimplex ℝ S => D p.1 q) '' Γ) d ∧
      (∀ n : ℕ, 1 ≤ n → μ.real {ω | emp X n ω ∈ Subtype.val '' Γ} ≤ exp (-(n * d))) ∧
      ((interior Γ).Nonempty →
        Tendsto (fun n : ℕ => 1 / (n : ℝ) * log (μ.real {ω | emp X n ω ∈ Subtype.val '' Γ}))
          atTop (𝓝 (-d))) := by
  obtain ⟨ps, hs, -⟩ := existsUnique_nearest hq ne closed conv
  have tr (n : ℕ) : μ.real {ω | emp X n ω ∈ Subtype.val '' Γ} =
      Pr q n fun x => freq x ∈ Subtype.val '' Γ := by
    rw [← measure_eq hX ind law]
    simp only [emp_eq]
  simp only [tr]
  refine ⟨kl ps.1 q, ⟨⟨ps, hs.1, D_eq_of_pos hq⟩, ?_⟩,
    fun n hn => upper hq conv hs (by omega), fun int => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [← D_eq_of_pos hq, hs.2]
    exact iInf₂_le p hp
  -- Step 3
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lower hq (interior_inf hq conv int hs) (half_pos hη))
  refine ⟨N, fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
  have h1 := hN n hn.le
  have h2 := upper hq conv hs (n := n) (by omega)
  have h3 := (exp_pos _).trans_le h1
  rw [← le_log_iff_exp_le h3] at h1
  rw [← log_le_iff_le_exp h3] at h2
  rw [Real.dist_eq, abs_lt, one_div_mul_eq_div]
  have h4 : -(kl ps.1 q + η / 2) ≤ log (Pr q n fun x => freq x ∈ Subtype.val '' Γ) / n := by
    rw [le_div_iff₀ n0]; linarith
  have h5 : log (Pr q n fun x => freq x ∈ Subtype.val '' Γ) / n ≤ -kl ps.1 q := by
    rw [div_le_iff₀ n0]; linarith
  constructor <;> linarith

end
end Arche.Lessons.LargeDeviations.SanovConvex
