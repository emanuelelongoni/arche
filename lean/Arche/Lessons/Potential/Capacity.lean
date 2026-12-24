import Arche.Lessons.Potential.Energy

/-!
# Logarithmic capacity and the equilibrium measure

`V K` is the infimum of the energies in `EReal`, and `cap K = e^{-V K}` as a real number, with
`e^{-∞} = 0`. Weak convergence is the topology of Mathlib's `ProbabilityMeasure K`.
-/

open MeasureTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Arche.Lessons.Potential.Capacity
open Arche.Lessons.Potential.Energy hiding ker
local notation "ker" => Arche.Lessons.Potential.Energy.ker

/-- The energies of the probability measures on `K`. -/
def energies (K : Set ℂ) : Set EReal :=
  {e | ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ OnSet K μ ∧ I μ μ = e}

/-- The infimum of the energies. -/
def V (K : Set ℂ) : EReal := sInf (energies K)

/-- The logarithmic capacity `e^{-V(K)}`. -/
def cap (K : Set ℂ) : ℝ := (EReal.exp (-V K)).toReal

variable {K : Set ℂ} {R : ℝ}

/-- The truncated kernel `min (M, ln (1/|x-y|))`, written without a case distinction. -/
def kM (M : ℝ) (x y : ℂ) : ℝ := -Real.log (max ‖x - y‖ (rexp (-M)))

lemma kMin (M : ℝ) (x y : ℂ) : ((kM M x y : ℝ) : EReal) = min (M : EReal) (ker x y) := by
  by_cases e : x = y
  · simp [kM, Energy.ker, e, (Real.exp_pos _).le]
  have pd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  simp only [kM, Energy.ker, e, ite_false, one_div, Real.log_inv]
  rw [← EReal.coe_strictMono.monotone.map_min]
  congr 1
  rcases le_total ‖x - y‖ (rexp (-M)) with h | h
  · rw [max_eq_right h, Real.log_exp, neg_neg, min_eq_left]
    have := Real.log_le_log pd h
    rw [Real.log_exp] at this
    linarith
  · rw [max_eq_left h, min_eq_right]
    have := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at this
    linarith

lemma kCont (M : ℝ) : Continuous fun p : ℂ × ℂ => kM M p.1 p.2 := by
  unfold kM
  exact (Continuous.log (by fun_prop) fun p =>
    ((Real.exp_pos (-M)).trans_le (le_max_right _ _)).ne').neg

lemma kMono {M N : ℝ} (h : M ≤ N) (x y : ℂ) : kM M x y ≤ kM N x y := by
  have := min_le_min_right (ker x y) (EReal.coe_le_coe_iff.mpr h)
  rwa [← kMin, ← kMin, EReal.coe_le_coe_iff] at this

/-! ### Step 1 -/

section weak
variable [CompactSpace K]

/-- The image in the plane of a probability measure on `K`. -/
def out (μ : ProbabilityMeasure K) : Measure ℂ := (μ : Measure K).map Subtype.val

instance (μ : ProbabilityMeasure K) : IsProbabilityMeasure (out μ) :=
  inferInstanceAs (IsProbabilityMeasure ((μ : Measure K).map Subtype.val))

omit [CompactSpace K] in
lemma outOn (mK : MeasurableSet K) (μ : ProbabilityMeasure K) : OnSet K (out μ) := by
  unfold OnSet out
  rw [Measure.map_apply measurable_subtypeVal mK.compl]
  simp

/-- Weak convergence of the product measures: clear for `f(x) g(y)`, and by the theorem of Stone
and Weierstrass for every continuous function on `K × K`. -/
lemma prodWeak {m : ℕ → ProbabilityMeasure K} {μ : ProbabilityMeasure K}
    (h : Tendsto m atTop (𝓝 μ)) (F : C(K × K, ℝ)) :
    Tendsto (fun k => ∫ p, F p ∂((m k : Measure K).prod (m k : Measure K))) atTop
      (𝓝 (∫ p, F p ∂((μ : Measure K).prod (μ : Measure K)))) := by
  have one (f : C(K, ℝ)) : Tendsto (fun k => ∫ x, f x ∂(m k : Measure K)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure K))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) (BoundedContinuousFunction.mkOfCompact f)
  -- the functions `f(x) g(y)`
  let T : Submonoid C(K × K, ℝ) :=
    { carrier := {F | ∃ f g : C(K, ℝ), F = f.comp ContinuousMap.fst * g.comp ContinuousMap.snd}
      one_mem' := ⟨1, 1, by ext; simp⟩
      mul_mem' := by
        rintro _ _ ⟨f, g, rfl⟩ ⟨f', g', rfl⟩
        exact ⟨f * f', g * g', by ext; simp; ring⟩ }
  have int (α : ProbabilityMeasure K) (F : C(K × K, ℝ)) :
      Integrable F ((α : Measure K).prod (α : Measure K)) :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Good := {F : C(K × K, ℝ) | Tendsto (fun k => ∫ p, F p ∂((m k : Measure K).prod
    (m k : Measure K))) atTop (𝓝 (∫ p, F p ∂((μ : Measure K).prod (μ : Measure K))))}
  have good : ∀ F ∈ Algebra.adjoin ℝ (T : Set C(K × K, ℝ)), F ∈ Good := by
    intro F hF
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hF
    refine Submodule.span_induction (p := fun F _ => F ∈ Good) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨f, g, rfl⟩
      have pr (α : ProbabilityMeasure K) :
          ∫ p, (f.comp ContinuousMap.fst * g.comp ContinuousMap.snd : C(K × K, ℝ)) p
            ∂((α : Measure K).prod (α : Measure K)) =
          (∫ x, f x ∂(α : Measure K)) * ∫ y, g y ∂(α : Measure K) :=
        integral_prod_mul (fun x => f x) (fun y => g y)
      change Tendsto _ _ _
      simp only [pr]
      exact (one f).mul (one g)
    · change Tendsto _ _ _
      simp
    · intro F G _ _ hF hG
      change Tendsto _ _ _
      simp only [add_apply]
      rw [integral_add (int μ F) (int μ G)]
      simp only [fun k => integral_add (int (m k) F) (int (m k) G)]
      exact Tendsto.add hF hG
    · intro c F _ hF
      change Tendsto _ _ _
      simp only [smul_apply, integral_smul]
      exact Tendsto.const_smul hF c
  have dense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (Algebra.adjoin ℝ (T : Set C(K × K, ℝ))) (by
      intro p q ne
      have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra! c
        exact ne (Prod.ext c.1 c.2)
      rcases this with c | c
      · refine ⟨_, ⟨(⟨fun x => dist x q.1, by fun_prop⟩ : C(K, ℝ)).comp ContinuousMap.fst,
          Algebra.subset_adjoin ⟨(⟨fun x => dist x q.1, by fun_prop⟩ : C(K, ℝ)), 1, by ext; simp⟩, rfl⟩, ?_⟩
        simpa using c
      · refine ⟨_, ⟨(⟨fun x => dist x q.2, by fun_prop⟩ : C(K, ℝ)).comp ContinuousMap.snd,
          Algebra.subset_adjoin ⟨1, (⟨fun x => dist x q.2, by fun_prop⟩ : C(K, ℝ)), by ext; simp⟩, rfl⟩, ?_⟩
        simpa using c)
  have mem : F ∈ closure (Algebra.adjoin ℝ (T : Set C(K × K, ℝ)) : Set C(K × K, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, dense]
    trivial
  -- uniform approximation
  rw [Metric.tendsto_atTop]
  intro ε pe
  obtain ⟨P, hP, close⟩ := Metric.mem_closure_iff.mp mem (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (good P hP) (ε / 3) (by positivity)
  have near (α : ProbabilityMeasure K) : |∫ p, F p ∂((α : Measure K).prod (α : Measure K)) -
      ∫ p, P p ∂((α : Measure K).prod (α : Measure K))| ≤ ε / 3 := by
    rw [← integral_sub (int α F) (int α P)]
    have := norm_integral_le_of_norm_le_const (μ := (α : Measure K).prod (α : Measure K))
      (f := fun p => F p - P p) (C := ε / 3) (Eventually.of_forall fun p => by
        rw [← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist p).trans close.le)
    simpa using this
  refine ⟨N, fun k hk => ?_⟩
  have a := abs_le.mp (near (m k))
  have b := abs_le.mp (near μ)
  have c := abs_lt.mp (Real.dist_eq _ _ ▸ hN k hk)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end weak

/-- The truncated kernel at the level `m - ln R`, moved up by `ln R`: it is not negative. -/
def T (R : ℝ) (m : ℕ) (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (kM (m - Real.log R) p.1 p.2 + Real.log R) ∂(μ.prod μ)

section
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]

lemma kNonneg (pR : 0 < R) (m : ℕ) {x y : ℂ} (h : ‖x - y‖ ≤ R) :
    0 ≤ kM (m - Real.log R) x y + Real.log R := by
  have : max ‖x - y‖ (rexp (-(m - Real.log R))) ≤ R := by
    refine max_le h ?_
    rw [neg_sub, Real.exp_sub, Real.exp_log pR]
    exact div_le_self pR.le (Real.one_le_exp (Nat.cast_nonneg m))
  have := Real.log_le_log ((Real.exp_pos _).trans_le (le_max_right _ _)) this
  unfold kM
  linarith

lemma Tvalue (hμ : OnSet K μ) (pR : 0 < R) (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) (m : ℕ) :
    ((T R m μ : ℝ≥0∞) : EReal) =
      ((∫ p, kM (m - Real.log R) p.1 p.2 ∂(μ.prod μ) : ℝ) : EReal) + ((Real.log R : ℝ) : EReal) := by
  let M := (m : ℝ) - Real.log R
  have nn : 0 ≤ᵐ[μ.prod μ] fun p => kM M p.1 p.2 + Real.log R :=
    (aePair hμ hμ).mono fun p hp => kNonneg pR m (hR _ hp.1 _ hp.2)
  have int : Integrable (fun p : ℂ × ℂ => kM M p.1 p.2) (μ.prod μ) := by
    refine Integrable.of_bound (kCont M).aestronglyMeasurable (|M| + |Real.log R|) ?_
    filter_upwards [nn] with p hp
    have up : kM M p.1 p.2 ≤ M := by
      have := min_le_left (M : EReal) (ker p.1 p.2)
      rwa [← kMin, EReal.coe_le_coe_iff] at this
    simp only [Pi.zero_apply] at hp
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [le_abs_self M, le_abs_self (Real.log R), abs_nonneg M,
      abs_nonneg (Real.log R)]
  unfold T
  have i2 : Integrable (fun p : ℂ × ℂ => kM M p.1 p.2 + Real.log R) (μ.prod μ) :=
    int.add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal i2 nn,
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae nn),
    integral_add int (integrable_const _), ← EReal.coe_add]
  simp [M]

lemma Tmono (m : ℕ) (n : ℕ) (h : m ≤ n) (x y : ℂ) :
    ENNReal.ofReal (kM (m - Real.log R) x y + Real.log R) ≤
      ENNReal.ofReal (kM (n - Real.log R) x y + Real.log R) := by
  have : (m : ℝ) ≤ n := Nat.cast_le.mpr h
  exact ENNReal.ofReal_le_ofReal (add_le_add_left (kMono (by linarith) x y) _)

/-- Monotone convergence for `M → ∞`. -/
lemma Tlimit (μ : Measure ℂ) [IsProbabilityMeasure μ] (pR : 0 < R) :
    Tendsto (fun m => T R m μ) atTop (𝓝 (J R μ μ)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun m => ?_)
    (Eventually.of_forall fun p m n h => Tmono m n h _ _) (Eventually.of_forall fun p => ?_)
  · have := (kCont ((m : ℝ) - Real.log R)).measurable
    exact (this.add_const _).ennreal_ofReal.aemeasurable
  by_cases e : p.1 = p.2
  · have (m : ℕ) : kM (m - Real.log R) p.1 p.2 + Real.log R = m := by
      simp [kM, e, (Real.exp_pos _).le]
    simp only [L, e, ite_true] at this ⊢
    simp only [this]
    exact ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop
  · have pd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (Real.log R - Real.log ‖p.1 - p.2‖)
    filter_upwards [eventually_ge_atTop N] with m hm
    have c : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    have le : rexp (-(m - Real.log R)) ≤ ‖p.1 - p.2‖ := by
      rw [← Real.exp_log pd]
      exact Real.exp_le_exp.mpr (by linarith)
    simp only [L, e, ite_false, kM]
    rw [max_eq_left le, Real.log_div pR.ne' pd.ne']
    congr 1; ring

/-- The integral of the truncated kernel is at most the energy. -/
lemma kLe (hμ : OnSet K μ) (pR : 0 < R) (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) (m : ℕ) :
    ((∫ p, kM (m - Real.log R) p.1 p.2 ∂(μ.prod μ) : ℝ) : EReal) ≤ I μ μ := by
  have le : T R m μ ≤ J R μ μ :=
    (show Monotone fun m => T R m μ from fun m n h =>
      lintegral_mono fun p => Tmono m n h _ _).ge_of_tendsto (Tlimit μ pR) m
  rw [translate hμ hμ pR hR, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _)), ← Tvalue hμ pR hR]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr le

/-- If the integrals of all truncated kernels are at most `B`, then so is the energy. -/
lemma leOf (hμ : OnSet K μ) (pR : 0 < R) (hR : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ R) {B : EReal}
    (h : ∀ m : ℕ, ((∫ p, kM (m - Real.log R) p.1 p.2 ∂(μ.prod μ) : ℝ) : EReal) ≤ B) :
    I μ μ ≤ B := by
  rw [translate hμ hμ pR hR, EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))]
  refine le_of_tendsto ((continuous_coe_ennreal_ereal.tendsto _).comp (Tlimit μ pR))
    (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply]
  rw [Tvalue hμ pR hR]
  exact add_le_add_left (h m) _
end

/-- Integrals over the images in the plane are integrals over `K × K`. -/
lemma pull [CompactSpace K] (M : ℝ) (α : ProbabilityMeasure K) :
    ∫ p, kM M p.1 p.2 ∂((out α).prod (out α)) =
      ∫ p : K × K, kM M p.1 p.2 ∂((α : Measure K).prod (α : Measure K)) := by
  have ms : Measurable (Prod.map (Subtype.val : K → ℂ) (Subtype.val : K → ℂ)) :=
    measurable_subtypeVal.prodMap measurable_subtypeVal
  rw [out, Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
    integral_map ms.aemeasurable (kCont _).aestronglyMeasurable]
  rfl

/-- The truncated kernel is continuous on `K × K`, so its integrals converge. -/
lemma truncLimit [CompactSpace K] (M : ℝ) {m : ℕ → ProbabilityMeasure K}
    {μ : ProbabilityMeasure K} (h : Tendsto m atTop (𝓝 μ)) :
    Tendsto (fun k => ((∫ p, kM M p.1 p.2 ∂((out (m k)).prod (out (m k))) : ℝ) : EReal)) atTop
      (𝓝 ((∫ p, kM M p.1 p.2 ∂((out μ).prod (out μ)) : ℝ) : EReal)) := by
  have cv : Continuous fun p : K × K => ((p.1 : ℂ), (p.2 : ℂ)) := by fun_prop
  have cF : Continuous fun p : K × K => kM M p.1 p.2 := by
    have := Continuous.comp (kCont M) cv
    simpa only [Function.comp_def] using this
  have lim := prodWeak h ⟨_, cF⟩
  simp only [pull]
  exact (continuous_coe_real_ereal.tendsto _).comp lim

/-- ana.potential.capacity.proof, Step 1. The energy can only drop in a weak limit. -/
theorem lower [CompactSpace K] (hK : IsCompact K) {m : ℕ → ProbabilityMeasure K}
    {μ : ProbabilityMeasure K} (h : Tendsto m atTop (𝓝 μ)) :
    I (out μ) (out μ) ≤ liminf (fun k => I (out (m k)) (out (m k))) atTop := by
  obtain ⟨R, pR, hR⟩ := radius hK
  have on := outOn hK.measurableSet
  refine leOf (on μ) pR hR fun j => ?_
  rw [← (truncLimit _ h).liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k => kLe (on (m k)) pR hR j)

/-! ### Step 2 -/

/-- Every probability measure in the plane on `K` comes from one on the space `K`. -/
lemma lift (mK : MeasurableSet K) (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : OnSet K μ) :
    ∃ α : ProbabilityMeasure K, out α = μ := by
  have me := MeasurableEmbedding.subtypeVal mK
  have eq : (μ.comap (Subtype.val : K → ℂ)).map Subtype.val = μ := by
    rw [me.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ)
  have pr : IsProbabilityMeasure (μ.comap (Subtype.val : K → ℂ)) := ⟨by
    rw [← preimage_univ (f := (Subtype.val : K → ℂ)),
      ← Measure.map_apply measurable_subtypeVal MeasurableSet.univ, eq, measure_univ]⟩
  exact ⟨⟨_, pr⟩, eq⟩

lemma energiesNonempty (ne : K.Nonempty) : (energies K).Nonempty := by
  obtain ⟨x, hx⟩ := ne
  exact ⟨_, Measure.dirac x, inferInstance, by simp [OnSet, hx], rfl⟩

/-- ana.potential.capacity.proof, Step 2. The infimum is attained. -/
theorem attained (hK : IsCompact K) (ne : K.Nonempty) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ OnSet K μ ∧ I μ μ = V K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨u, _, lim, mem⟩ := exists_seq_tendsto_sInf (energiesNonempty ne) (OrderBot.bddBelow _)
  choose m pm om em using mem
  choose α hα using fun k => (have := pm k; lift hK.measurableSet (m k) (om k))
  obtain ⟨μ, φ, mφ, hφ⟩ := CompactSpace.tendsto_subseq α
  refine ⟨out μ, inferInstance, outOn hK.measurableSet μ, le_antisymm ?_ ?_⟩
  · have low := lower hK hφ
    simp only [Function.comp_apply, hα, em] at low
    exact low.trans_eq (lim.comp mφ.tendsto_atTop).liminf_eq
  · exact sInf_le ⟨out μ, inferInstance, outOn hK.measurableSet μ, rfl⟩

lemma VnotBot (hK : IsCompact K) (ne : K.Nonempty) : V K ≠ ⊥ := by
  obtain ⟨μ, _, hμ, e⟩ := attained hK ne
  exact e ▸ notBot hK hμ hμ

lemma capPos (hK : IsCompact K) (ne : K.Nonempty) : 0 < cap K ↔ V K ≠ ⊤ := by
  have b := VnotBot hK ne
  rw [cap, ENNReal.toReal_pos_iff, EReal.zero_lt_exp_iff, EReal.exp_lt_top_iff, bot_lt_iff_ne_bot,
    lt_top_iff_ne_top]
  simp [b]

/-! ### Step 3 -/

/-- The mean of two measures. -/
def mean (μ ν : Measure ℂ) : Measure ℂ := (2⁻¹ : ℝ≥0∞) • (μ + ν)

lemma Jsymm (μ ν : Measure ℂ) [SFinite μ] [SFinite ν] : J R ν μ = J R μ ν := by
  unfold J
  rw [← Measure.prod_swap, lintegral_map (LMeas R) measurable_swap]
  refine lintegral_congr fun p => ?_
  simp only [L, Prod.fst_swap, Prod.snd_swap, eq_comm, norm_sub_rev]

lemma Jmean (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    J R (mean μ ν) (mean μ ν) = 4⁻¹ * (J R μ μ + J R ν ν + 2 * J R μ ν) := by
  have s := Jsymm (R := R) μ ν
  unfold J at s ⊢
  rw [mean, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_add, Measure.add_prod,
    Measure.add_prod, lintegral_smul_measure, lintegral_smul_measure, lintegral_add_measure,
    lintegral_add_measure, lintegral_add_measure, s, smul_smul, smul_eq_mul]
  congr 1
  · rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  · ring

/-- ana.potential.capacity.proof, Step 3. Two measures of least finite energy are equal. -/
theorem unique (hK : IsCompact K) (ne : K.Nonempty) (fin : V K ≠ ⊤) (μ ν : Measure ℂ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : OnSet K μ) (hν : OnSet K ν)
    (eμ : I μ μ = V K) (eν : I ν ν = V K) : μ = ν := by
  by_contra dif
  obtain ⟨R, pR, hR⟩ := radius hK
  obtain ⟨_, _, h⟩ := energy hK ne μ ν hμ hν
  obtain ⟨f, le, iff⟩ := h (eμ ▸ fin) (eν ▸ fin)
  have lt := lt_of_le_of_ne le fun e => dif (iff.mp e)
  have : IsProbabilityMeasure (mean μ ν) := ⟨by
    simp [mean, ENNReal.inv_two_add_inv_two]⟩
  have om : OnSet K (mean μ ν) := by
    unfold OnSet at hμ hν ⊢
    simp [mean, hμ, hν]
  obtain ⟨a1, a2⟩ := finiteIff hμ hμ pR hR
  obtain ⟨b1, b2⟩ := finiteIff hν hν pR hR
  obtain ⟨c1, c2⟩ := finiteIff hμ hν pR hR
  obtain ⟨_, d2⟩ := finiteIff om om pR hR
  have j1 := a1.mp (eμ ▸ fin)
  have j2 := b1.mp (eν ▸ fin)
  have j3 := c1.mp f
  have j4 : J R (mean μ ν) (mean μ ν) ≠ ⊤ := by
    rw [Jmean]
    finiteness
  have val : (J R (mean μ ν) (mean μ ν)).toReal =
      4⁻¹ * ((J R μ μ).toReal + (J R ν ν).toReal + 2 * (J R μ ν).toReal) := by
    rw [Jmean, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add j1 j2, ENNReal.toReal_mul]
    simp
  have low : V K ≤ I (mean μ ν) (mean μ ν) := sInf_le ⟨_, this, om, rfl⟩
  have e := eμ.trans eν.symm
  rw [← eμ, d2 j4, a2 j1, EReal.coe_le_coe_iff, val] at low
  rw [a2 j1, b2 j2, EReal.coe_eq_coe_iff] at e
  rw [a2 j1, b2 j2, c2 j3, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_lt_coe_iff] at lt
  linarith

/-! ### Step 4 -/

lemma Vanti {M : Set ℂ} (sub : K ⊆ M) : V M ≤ V K := by
  refine sInf_le_sInf ?_
  rintro _ ⟨μ, p, h, rfl⟩
  exact ⟨μ, p, measure_mono_null (compl_subset_compl.mpr sub) h, rfl⟩

lemma capMono {M : Set ℂ} (hM : IsCompact M) (ne : K.Nonempty) (sub : K ⊆ M) : cap K ≤ cap M := by
  refine ENNReal.toReal_mono ?_ (EReal.exp_monotone (EReal.neg_le_neg_iff.mpr (Vanti sub)))
  simpa using VnotBot hM (ne.mono sub)

/-- The map `x ↦ a + r x`. -/
def sim (a : ℂ) (r : ℝ) (x : ℂ) : ℂ := a + r * x

lemma simCont (a : ℂ) (r : ℝ) : Continuous (sim a r) := by unfold sim; fun_prop

/-- The energy changes by the summand `ln (1/r)`. -/
lemma simEnergy (hK : IsCompact K) (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : OnSet K μ)
    (a : ℂ) {r : ℝ} (pr : 0 < r) :
    IsProbabilityMeasure (μ.map (sim a r)) ∧ OnSet (sim a r '' K) (μ.map (sim a r)) ∧
      I (μ.map (sim a r)) (μ.map (sim a r)) = I μ μ - ((Real.log r : ℝ) : EReal) := by
  have ms := (simCont a r).measurable
  have p : IsProbabilityMeasure (μ.map (sim a r)) := inferInstance
  have on : OnSet (sim a r '' K) (μ.map (sim a r)) := by
    unfold OnSet at hμ ⊢
    rw [Measure.map_apply ms (hK.image (simCont a r)).measurableSet.compl]
    have sub : sim a r ⁻¹' (sim a r '' K)ᶜ ⊆ Kᶜ := fun x hx h => hx (mem_image_of_mem _ h)
    exact measure_mono_null sub hμ
  obtain ⟨R, pR, hR⟩ := radius hK
  have d (x y : ℂ) : ‖sim a r x - sim a r y‖ = r * ‖x - y‖ := by
    have : sim a r x - sim a r y = r * (x - y) := by unfold sim; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg pr.le]
  have hR' : ∀ x ∈ sim a r '' K, ∀ y ∈ sim a r '' K, ‖x - y‖ ≤ r * R := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [d]
    exact mul_le_mul_of_nonneg_left (hR x hx y hy) pr.le
  have j : J (r * R) (μ.map (sim a r)) (μ.map (sim a r)) = J R μ μ := by
    unfold J
    rw [Measure.map_prod_map _ _ ms ms, lintegral_map (LMeas _) (ms.prodMap ms)]
    refine lintegral_congr fun p => ?_
    have inj : sim a r p.1 = sim a r p.2 ↔ p.1 = p.2 := by
      rw [← sub_eq_zero, ← norm_eq_zero, d, mul_eq_zero, norm_eq_zero, sub_eq_zero]
      simp [pr.ne']
    simp only [L, Prod.map_fst, Prod.map_snd, inj, d, mul_div_mul_left _ _ pr.ne']
  refine ⟨p, on, ?_⟩
  rw [translate on on (by positivity) hR', translate hμ hμ pR hR, j, Real.log_mul pr.ne' pR.ne',
    add_comm, EReal.coe_add]
  by_cases h : J R μ μ = ⊤
  · rw [h, EReal.coe_ennreal_top, ← EReal.coe_add, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_sub_coe]
  · rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub,
      ← EReal.coe_sub]
    congr 1; ring

lemma VsimLe (hK : IsCompact K) (ne : K.Nonempty) (a : ℂ) {r : ℝ} (pr : 0 < r) :
    V (sim a r '' K) ≤ V K - ((Real.log r : ℝ) : EReal) := by
  obtain ⟨μ, _, hμ, e⟩ := attained hK ne
  obtain ⟨p, on, f⟩ := simEnergy hK μ hμ a pr
  exact e ▸ sInf_le ⟨_, p, on, f⟩

/-- `V(a + rK) = V(K) - ln r`. -/
lemma Vsim (hK : IsCompact K) (ne : K.Nonempty) (a : ℂ) {r : ℝ} (pr : 0 < r) :
    V (sim a r '' K) = V K - ((Real.log r : ℝ) : EReal) := by
  refine le_antisymm (VsimLe hK ne a pr) ?_
  have back : sim (-(r⁻¹ : ℝ) * a) r⁻¹ '' (sim a r '' K) = K := by
    rw [image_image]
    have : (fun x => sim (-(r⁻¹ : ℝ) * a) r⁻¹ (sim a r x)) = id := by
      ext x
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pr.ne'
      simp only [sim, id]
      push_cast
      field_simp
      ring
    rw [this, image_id]
  have h := VsimLe (hK.image (simCont a r)) (ne.image _) (-(r⁻¹ : ℝ) * a) (inv_pos.mpr pr)
  rw [back, Real.log_inv, EReal.coe_neg, sub_eq_add_neg, neg_neg] at h
  rwa [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]

lemma capSim (hK : IsCompact K) (ne : K.Nonempty) (a : ℂ) {r : ℝ} (pr : 0 < r) :
    cap (sim a r '' K) = r * cap K := by
  have b := VnotBot hK ne
  rw [cap, cap, Vsim hK ne a pr]
  by_cases h : V K = ⊤
  · rw [h, EReal.top_sub_coe]; simp
  · lift V K to ℝ using ⟨h, b⟩ with v
    rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_neg, EReal.exp_coe, EReal.exp_coe,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      show -(v - Real.log r) = Real.log r + -v by ring, Real.exp_add, Real.exp_log pr]

/-- A probability measure on a countable set has infinite energy. -/
lemma countableEnergy (hK : IsCompact K) (cK : K.Countable) (μ : Measure ℂ)
    [IsProbabilityMeasure μ] (hμ : OnSet K μ) : I μ μ = ⊤ := by
  obtain ⟨x, hx⟩ : ∃ x, μ {x} ≠ 0 := by
    by_contra! h
    have z : μ K = 0 := by
      rw [← biUnion_of_singleton K, measure_biUnion_null_iff cK]
      exact fun x _ => h x
    have : μ univ = 0 := by
      rw [← union_compl_self K]
      exact measure_union_null z hμ
    simp at this
  obtain ⟨R, pR, hR⟩ := radius hK
  by_contra fin
  refine (finiteIff hμ hμ pR hR).1.mp fin (top_unique ?_)
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in {x} ×ˢ {x}, ⊤ ∂(μ.prod μ) := by
        rw [setLIntegral_const, Measure.prod_prod, ENNReal.top_mul (mul_ne_zero hx hx)]
    _ = ∫⁻ p in {x} ×ˢ {x}, L R p.1 p.2 ∂(μ.prod μ) := by
        refine setLIntegral_congr_fun ((measurableSet_singleton x).prod
          (measurableSet_singleton x)) fun p hp => ?_
        have h1 : p.1 = x := hp.1
        have h2 : p.2 = x := hp.2
        simp [L, h1, h2]
    _ ≤ J R μ μ := setLIntegral_le_lintegral _ _

/-- ana.potential.capacity.proof. (a) If the capacity is positive there is exactly one
equilibrium measure; (b) monotonicity and the rule for similarities; (c) countable sets have
capacity zero. For capacity zero all probability measures on `K` have infinite energy. -/
theorem capacity (hK : IsCompact K) (ne : K.Nonempty) :
    (0 < cap K → ∃! μ : Measure ℂ, IsProbabilityMeasure μ ∧ OnSet K μ ∧ I μ μ = V K) ∧
    (∀ M : Set ℂ, IsCompact M → K ⊆ M → cap K ≤ cap M) ∧
    (∀ (a : ℂ) (r : ℝ), 0 < r → cap ((fun x => a + r * x) '' K) = r * cap K) ∧
    (K.Countable → cap K = 0) ∧
    (cap K = 0 → ∀ μ : Measure ℂ, IsProbabilityMeasure μ → OnSet K μ → I μ μ = ⊤) := by
  have pos := capPos hK ne
  refine ⟨fun h => ?_, fun M hM sub => capMono hM ne sub, fun a r pr => capSim hK ne a pr,
    fun cK => ?_, fun h μ p hμ => ?_⟩
  · obtain ⟨μ, p, hμ, e⟩ := attained hK ne
    refine ⟨μ, ⟨p, hμ, e⟩, ?_⟩
    rintro ν ⟨q, hν, f⟩
    exact unique hK ne (pos.mp h) ν μ hν hμ f e
  · obtain ⟨μ, p, hμ, e⟩ := attained hK ne
    have t : V K = ⊤ := e ▸ countableEnergy hK cK μ hμ
    simp [cap, t]
  · have t : V K = ⊤ := by
      by_contra f
      exact (pos.mpr f).ne' h
    exact top_unique (t ▸ sInf_le ⟨μ, p, hμ, rfl⟩)

end Arche.Lessons.Potential.Capacity
