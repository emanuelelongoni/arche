import Mathlib.Probability.Moments.Variance
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# The lead after `n` fair tosses

Independent tosses of a fair coin on any probability space, with any set of names `ι` for the tosses.
`true` is heads. The lead is taken over a finite set `s` of tosses, and `n` is their number.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.Lead
open MeasureTheory ProbabilityTheory Finset

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The variables `X i` are independent tosses of a fair coin. `true` is heads. -/
structure FairTosses (μ : Measure Ω) (X : ι → Ω → Bool) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X μ
  heads : ∀ i, μ.real {ω | X i ω = true} = 1 / 2

/-- The number of heads among the tosses in `s`. -/
def heads (X : ι → Ω → Bool) (s : Finset ι) (ω : Ω) : ℕ := #{i ∈ s | X i ω = true}

/-- The number of tails among the tosses in `s`. -/
def tails (X : ι → Ω → Bool) (s : Finset ι) (ω : Ω) : ℕ := #{i ∈ s | X i ω = false}

/-- The number of heads minus the number of tails. -/
def lead (X : ι → Ω → Bool) (s : Finset ι) (ω : Ω) : ℤ := heads X s ω - tails X s ω

/-- `1` for heads and `-1` for tails. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

omit [MeasurableSpace Ω] in
lemma heads_add_tails (X : ι → Ω → Bool) (s : Finset ι) (ω : Ω) :
    heads X s ω + tails X s ω = #s := by
  rw [heads, tails, ← card_filter_add_card_filter_not (s := s) (fun i => X i ω = true)]
  simp

omit [MeasurableSpace Ω] in
/-- If there are `h` heads, the lead is `h - (n - h) = 2 h - n`. -/
lemma lead_eq (X : ι → Ω → Bool) (s : Finset ι) (ω : Ω) :
    lead X s ω = 2 * heads X s ω - #s := by
  have := heads_add_tails X s ω
  unfold lead; omega

omit [MeasurableSpace Ω] in
/-- The lead is a sum of variables that are `1` or `-1`. -/
lemma lead_sum (X : ι → Ω → Bool) (s : Finset ι) (ω : Ω) :
    (lead X s ω : ℝ) = ∑ i ∈ s, sign (X i ω) := by
  have k (i) : sign (X i ω) =
      (if X i ω = true then 1 else 0) - (if X i ω = false then 1 else 0) := by
    cases X i ω <;> simp [sign]
  simp_rw [k, sum_sub_distrib, sum_boole]
  simp [lead, heads, tails]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → Bool}

/-! ## Step 1 -/

omit [IsProbabilityMeasure μ] in
lemma sign_meas (i : ι) (h : FairTosses μ X) : Measurable fun ω => sign (X i ω) :=
  (measurable_of_finite sign).comp (h.meas i)

lemma sign_memLp (i : ι) (h : FairTosses μ X) : MemLp (fun ω => sign (X i ω)) 2 μ := by
  refine MemLp.of_bound (sign_meas i h).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  cases X i ω <;> simp [sign]

lemma tail (i : ι) (h : FairTosses μ X) : μ.real {ω | X i ω = false} = 1 / 2 := by
  have k := probReal_compl_eq_one_sub (μ := μ) (h.meas i (measurableSet_singleton true))
  have e : (X i ⁻¹' {true})ᶜ = {ω | X i ω = false} := by ext; simp
  have e' : X i ⁻¹' {true} = {ω | X i ω = true} := rfl
  rw [e, e', h.heads] at k
  linarith

/-- Each variable has the expectation `0`. -/
lemma sign_mean (i : ι) (h : FairTosses μ X) : ∫ ω, sign (X i ω) ∂μ = 0 := by
  have m : MeasurableSet {ω | X i ω = true} := h.meas i (measurableSet_singleton true)
  have e (ω) : sign (X i ω) = 2 * {ω | X i ω = true}.indicator (fun _ => (1 : ℝ)) ω - 1 := by
    by_cases k : X i ω = true <;> simp [sign, k]
    norm_num
  have int : Integrable ({ω | X i ω = true}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator m
  simp_rw [e]
  rw [integral_sub (int.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_const _ m, h.heads]
  simp

/-- Each variable has the variance `1`. -/
lemma sign_var (i : ι) (h : FairTosses μ X) : Var[fun ω => sign (X i ω); μ] = 1 := by
  rw [variance_eq_integral (sign_meas i h).aemeasurable, sign_mean i h]
  have : ∀ ω, (sign (X i ω) - 0) ^ 2 = 1 := fun ω => by cases X i ω <;> simp [sign]
  simp_rw [this]
  simp

omit [IsProbabilityMeasure μ] in
lemma lead_meas (s : Finset ι) (h : FairTosses μ X) : Measurable fun ω => (lead X s ω : ℝ) := by
  simp_rw [lead_sum]
  exact Finset.measurable_sum _ fun i _ => sign_meas i h

lemma lead_memLp (s : Finset ι) (h : FairTosses μ X) : MemLp (fun ω => (lead X s ω : ℝ)) 2 μ := by
  simp_rw [lead_sum]
  exact memLp_finsetSum _ fun i _ => sign_memLp i h

/-- Expectations are added. -/
lemma lead_mean (s : Finset ι) (h : FairTosses μ X) : ∫ ω, (lead X s ω : ℝ) ∂μ = 0 := by
  simp_rw [lead_sum]
  rw [integral_finsetSum _ fun i _ => (sign_memLp i h).integrable (by norm_num)]
  exact sum_eq_zero fun i _ => sign_mean i h

/-- Variances of independent variables are added. -/
lemma lead_var (s : Finset ι) (h : FairTosses μ X) : Var[fun ω => (lead X s ω : ℝ); μ] = #s := by
  have e : (fun ω => (lead X s ω : ℝ)) = ∑ i ∈ s, fun ω => sign (X i ω) := by
    funext ω; rw [lead_sum, Finset.sum_apply]
  rw [e, IndepFun.variance_sum (fun i _ => sign_memLp i h) fun i _ j _ ij =>
    (h.indep.indepFun ij).comp (measurable_of_finite sign) (measurable_of_finite sign)]
  simp [sign_var _ h]

/-- Part (a), the inequality: Chebyshev with `a = C √n`. -/
lemma lead_far (s : Finset ι) (hs : 1 ≤ #s) (h : FairTosses μ X) {C : ℝ} (hC : 0 < C) :
    μ.real {ω | C * √(#s) ≤ |(lead X s ω : ℝ)|} ≤ 1 / C ^ 2 := by
  have n0 : (0 : ℝ) < #s := by exact_mod_cast hs
  have k := meas_ge_le_variance_div_sq (lead_memLp s h) (mul_pos hC (Real.sqrt_pos.mpr n0))
  rw [lead_mean s h, lead_var s h] at k
  simp only [sub_zero] at k
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) k).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt n0.le]
  field_simp

/-! ## Step 2 -/

/-- The largest chance `2⁻ⁿ (n choose ⌊n/2⌋)`. -/
def b (n : ℕ) : ℝ := (n.choose (n / 2) : ℝ) / 2 ^ n

/-- `b_{2m}` is the product of the fractions `(2i-1)/(2i)`. -/
lemma b_even (m : ℕ) : b (2 * m) = ∏ i ∈ Icc 1 m, (2 * (i : ℝ) - 1) / (2 * i) := by
  induction m with
  | zero => simp [b]
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ← ih]
    have k : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1)) =
        2 * (2 * m + 1) * Nat.centralBinom m := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    simp only [b, Nat.mul_div_cancel_left _ two_pos, ← Nat.centralBinom_eq_two_mul_choose]
    have e : (Nat.centralBinom (m + 1) : ℝ) = 2 * (2 * m + 1) * Nat.centralBinom m / (m + 1) := by
      rw [← k]; field_simp
    rw [e]
    push_cast
    field_simp
    ring

/-- The product of the fractions `(2i+1)/(2i-1)`. -/
lemma telescope (m : ℕ) : ∏ i ∈ Icc 1 m, (2 * (i : ℝ) + 1) / (2 * i - 1) = 2 * m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    push_cast
    have : (2 * ((m : ℝ) + 1) - 1) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    field_simp
    ring

/-- `(2m+1) b_{2m}² ≤ 1`, because each factor `(2i-1)(2i+1)/(2i)²` is at most `1`. -/
lemma b_even_sq (m : ℕ) : (2 * (m : ℝ) + 1) * b (2 * m) ^ 2 ≤ 1 := by
  have e : (2 * (m : ℝ) + 1) * b (2 * m) ^ 2 =
      ∏ i ∈ Icc 1 m, (2 * (i : ℝ) - 1) * (2 * i + 1) / (2 * i) ^ 2 := by
    rw [← telescope, b_even, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [e]
  refine prod_le_one₀ (fun i hi => ?_) fun i hi => ?_ <;>
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  · rw [div_le_one (by positivity)]
    nlinarith

lemma b_nonneg (n : ℕ) : 0 ≤ b n := by unfold b; positivity

lemma b_even_le (m : ℕ) : b (2 * m) ≤ 1 / √(2 * m + 1) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
  exact b_even_sq m

/-- `b_{2m-1} = b_{2m}`. -/
lemma b_odd (m : ℕ) (hm : 1 ≤ m) : b (2 * m - 1) = b (2 * m) := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have k : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
    have a := Nat.choose_succ_succ (2 * m + 1) m
    have c := Nat.choose_symm_half m
    rw [show 2 * (m + 1) = (2 * m + 1).succ by omega, a, Nat.succ_eq_add_one, c]
    omega
  simp only [b, Nat.mul_div_cancel_left _ two_pos, k]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
    show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
  push_cast
  field_simp
  ring

/-- Step 2. -/
theorem b_le (n : ℕ) : b n ≤ 1 / √(n + 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact_mod_cast b_even_le m
  · have e := b_odd (m + 1) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at e
    rw [e]
    refine (b_even_le (m + 1)).trans ?_
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))

/-! ## Step 3 -/

/-- Each list of results has the chance `2⁻ⁿ`. Here `t` is the set of the heads. -/
lemma word (s t : Finset ι) [DecidableEq ι] (h : FairTosses μ X) :
    μ.real (⋂ i ∈ s, {ω | X i ω = decide (i ∈ t)}) = (1 / 2) ^ #s := by
  have k := h.indep.meas_biInter (S := s) (s := fun i => {ω | X i ω = decide (i ∈ t)})
    fun i _ => ⟨{decide (i ∈ t)}, measurableSet_singleton _, rfl⟩
  rw [measureReal_def, k, ENNReal.toReal_prod, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  by_cases c : i ∈ t
  · simpa [c, measureReal_def] using h.heads i
  · simpa [c, measureReal_def] using tail i h

/-- There are `h` heads with the chance `2⁻ⁿ (n choose h)`. -/
theorem heads_law (s : Finset ι) (h : FairTosses μ X) (j : ℕ) :
    μ.real {ω | heads X s ω = j} = ((#s).choose j : ℝ) / 2 ^ #s := by
  classical
  have e : {ω | heads X s ω = j} =
      ⋃ t ∈ s.powersetCard j, ⋂ i ∈ s, {ω | X i ω = decide (i ∈ t)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, mem_powersetCard, exists_prop]
    constructor
    · intro k
      exact ⟨{i ∈ s | X i ω = true}, ⟨filter_subset _ _, k⟩, fun i hi => by simp [hi]⟩
    · rintro ⟨t, ⟨ts, tj⟩, k⟩
      rw [← tj, heads]
      congr 1
      ext i
      simp only [mem_filter]
      exact ⟨fun a => by simpa [k i a.1] using a.2, fun a => ⟨ts a, by simp [k i (ts a), a]⟩⟩
  rw [e, measureReal_biUnion_finset]
  · simp_rw [word s _ h]
    simp [div_eq_mul_inv]
  · intro t ht t' ht' ne
    rw [Function.onFun, Set.disjoint_left]
    intro ω a a'
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at a a'
    refine ne (Finset.ext fun i => ?_)
    have q := (mem_powersetCard.mp ht).1
    have q' := (mem_powersetCard.mp ht').1
    constructor
    · intro m; simpa [m, a i (q m)] using a' i (q m)
    · intro m; simpa [m, a' i (q' m)] using a i (q' m)
  · intro t _
    exact Finset.measurableSet_biInter _ fun i _ => h.meas i (measurableSet_singleton _)

/-- Part (b). The value `k` belongs to at most one number of heads. -/
theorem lead_value (s : Finset ι) (h : FairTosses μ X) (k : ℤ) :
    μ.real {ω | lead X s ω = k} ≤ 1 / √(#s + 1) := by
  by_cases c : ∃ j : ℕ, 2 * (j : ℤ) - #s = k
  · obtain ⟨j, hj⟩ := c
    have e : {ω | lead X s ω = k} = {ω | heads X s ω = j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, lead_eq]
      omega
    rw [e, heads_law s h]
    refine le_trans ?_ (b_le #s)
    unfold b
    gcongr
    exact Nat.choose_le_middle _ _
  · have e : {ω | lead X s ω = k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, lead_eq, Set.mem_empty_iff_false, iff_false]
      exact fun a => c ⟨_, a⟩
    rw [e, measureReal_empty]
    positivity

/-! ## Step 4 -/

/-- At most `r + 1` numbers between `-r` and `r` have the form `2 h - n`. -/
lemma few_values (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ T : Finset ℤ, (#T : ℝ) ≤ r + 1 ∧ ∀ j : ℤ, |((2 * j - n : ℤ) : ℝ)| ≤ r → 2 * j - n ∈ T := by
  refine ⟨(Icc ⌈((n : ℝ) - r) / 2⌉ ⌊((n : ℝ) + r) / 2⌋).image fun j => 2 * j - n, ?_, ?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [Int.card_Icc]
    have a := Int.le_ceil (((n : ℝ) - r) / 2)
    have c := Int.floor_le (((n : ℝ) + r) / 2)
    rw [← Int.cast_natCast, Int.toNat_eq_max]
    push_cast
    exact max_le (by linarith) (by linarith)
  · intro j hj
    push_cast at hj
    obtain ⟨u, v⟩ := abs_le.mp hj
    refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, rfl⟩ <;> linarith

/-- The bound for an interval from `-r` to `r`: at most `r + 1` values, each with a small chance. -/
theorem lead_near (s : Finset ι) (h : FairTosses μ X) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | |(lead X s ω : ℝ)| ≤ r} ≤ (r + 1) / √(#s + 1) := by
  obtain ⟨T, hT, cover⟩ := few_values #s hr
  have sub : {ω | |(lead X s ω : ℝ)| ≤ r} ⊆ ⋃ k ∈ T, {ω | lead X s ω = k} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, exists_eq_right'] at hω ⊢
    rw [lead_eq] at hω ⊢
    exact cover _ hω
  calc μ.real {ω | |(lead X s ω : ℝ)| ≤ r}
      ≤ μ.real (⋃ k ∈ T, {ω | lead X s ω = k}) :=
        measureReal_mono sub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ T, μ.real {ω | lead X s ω = k} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ T, 1 / √(#s + 1) := sum_le_sum fun k _ => lead_value s h k
    _ = #T * (1 / √(#s + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (r + 1) * (1 / √(#s + 1)) := by gcongr
    _ = _ := by ring

/-- Part (c). -/
theorem lead_close (s : Finset ι) (h : FairTosses μ X) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | |(lead X s ω : ℝ)| ≤ δ * √(#s : ℝ)} ≤ δ + 1 / √(#s + 1) := by
  refine (lead_near s h (by positivity)).trans ?_
  have p : 0 < √((#s : ℝ) + 1) := by positivity
  have q : √(#s : ℝ) ≤ √((#s : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  rw [add_div]
  gcongr
  rw [div_le_iff₀ p]
  gcongr

/-- `prob.averages.lead.proof`. All three parts, for any `n ≥ 1` independent fair tosses. -/
theorem lead_bounds (s : Finset ι) (n : ℕ) (hn : 1 ≤ n) (hs : #s = n) (h : FairTosses μ X) :
    (∫ ω, (lead X s ω : ℝ) ∂μ = 0 ∧ Var[fun ω => (lead X s ω : ℝ); μ] = n ∧
      ∀ C : ℝ, 0 < C → μ.real {ω | C * √n ≤ |(lead X s ω : ℝ)|} ≤ 1 / C ^ 2) ∧
    (∀ k : ℤ, μ.real {ω | lead X s ω = k} ≤ 1 / √(n + 1)) ∧
    ∀ δ : ℝ, 0 ≤ δ → μ.real {ω | |(lead X s ω : ℝ)| ≤ δ * √n} ≤ δ + 1 / √(n + 1) := by
  subst hs
  exact ⟨⟨lead_mean s h, lead_var s h, fun C hC => lead_far s hn h hC⟩, lead_value s h,
    fun δ hδ => lead_close s h hδ⟩

end Arche.Lessons.Next.N12Averages.Lead
