import Arche.Lessons.Next.N12Averages.Lead

/-!
# After ten heads

`X 0, X 1, …` are the results of all tosses. The first `k` are heads, and the later ones
`X k, X (k+1), …` are independent fair tosses.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.LeadAfterTen
open MeasureTheory ProbabilityTheory Finset Filter Lead

/-- The first `k` results are heads (with the chance `1`), and the later tosses are independent
tosses of a fair coin. -/
structure AfterHeads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) (X : ℕ → Ω → Bool) :
    Prop where
  first : ∀ i < k, ∀ᵐ ω ∂μ, X i ω = true
  later : FairTosses μ fun j => X (k + j)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {k : ℕ} {X : ℕ → Ω → Bool}

/-- The difference `D` for the `n` later tosses. -/
abbrev D (k : ℕ) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : ℤ := lead (fun j => X (k + j)) (range n) ω

omit [IsProbabilityMeasure μ] in
/-- `L_n = k + D`. -/
lemma lead_split (h : AfterHeads μ k X) (n : ℕ) :
    ∀ᵐ ω ∂μ, (lead X (range (k + n)) ω : ℝ) = k + D k X n ω := by
  have a : ∀ᵐ ω ∂μ, ∀ i, i < k → X i ω = true :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h.first i)
  filter_upwards [a] with ω hω
  rw [lead_sum, lead_sum, sum_range_add,
    sum_congr rfl fun i hi => by rw [hω i (mem_range.mp hi)]]
  simp [sign]

/-! ## Part (a) -/

lemma D_mean (h : AfterHeads μ k X) (n : ℕ) : ∫ ω, (D k X n ω : ℝ) ∂μ = 0 := lead_mean _ h.later

lemma D_int (h : AfterHeads μ k X) (n : ℕ) : Integrable (fun ω => (D k X n ω : ℝ)) μ :=
  (lead_memLp _ h.later).integrable (by norm_num)

theorem mean (h : AfterHeads μ k X) (n : ℕ) : ∫ ω, (lead X (range (k + n)) ω : ℝ) ∂μ = k := by
  rw [integral_congr_ae (lead_split h n), integral_add (integrable_const _) (D_int h n),
    D_mean h n]
  simp

omit [IsProbabilityMeasure μ] in
/-- Exchanging heads and tails gives fair tosses again. -/
lemma swap [IsProbabilityMeasure μ] {Y : ℕ → Ω → Bool} (h : FairTosses μ Y) :
    FairTosses μ fun j ω => !(Y j ω) where
  meas i := (measurable_of_finite not).comp (h.meas i)
  indep := h.indep.comp (fun _ => not) fun _ => measurable_of_finite not
  heads i := by simpa using tail i h

omit [MeasurableSpace Ω] in
/-- Then the difference becomes its negative. -/
lemma swap_lead (Y : ℕ → Ω → Bool) (s : Finset ℕ) (ω : Ω) :
    lead (fun j ω => !(Y j ω)) s ω = -lead Y s ω := by
  simp [lead, heads, tails]

/-- All chances remain: the chance of an event that is described by the lead is the same for any two
lists of fair tosses of the same length. -/
lemma same {Y Z : ℕ → Ω → Bool} (hY : FairTosses μ Y) (hZ : FairTosses μ Z) (s : Finset ℕ)
    (A : Set ℤ) : μ.real {ω | lead Y s ω ∈ A} = μ.real {ω | lead Z s ω ∈ A} := by
  classical
  have key {Y : ℕ → Ω → Bool} (h : FairTosses μ Y) : μ.real {ω | lead Y s ω ∈ A} =
      ∑ j ∈ range (#s + 1) with 2 * ((j : ℕ) : ℤ) - #s ∈ A, ((#s).choose j : ℝ) / 2 ^ #s := by
    have e : {ω | lead Y s ω ∈ A} =
        ⋃ j ∈ ({j ∈ range (#s + 1) | 2 * ((j : ℕ) : ℤ) - #s ∈ A} : Finset ℕ),
          {ω | heads Y s ω = j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, lead_eq, Set.mem_iUnion, mem_filter, mem_range, exists_prop,
        exists_eq_right']
      have := heads_add_tails Y s ω
      exact ⟨fun a => ⟨by omega, a⟩, fun a => a.2⟩
    rw [e, measureReal_biUnion_finset]
    · exact sum_congr rfl fun j _ => heads_law s h j
    · intro i _ j _ ne
      rw [Function.onFun, Set.disjoint_left]
      exact fun ω a b => ne (a.symm.trans b)
    · intro j _
      have : Measurable fun ω => heads Y s ω := by
        simp only [heads, card_filter]
        exact Finset.measurable_sum _ fun i _ =>
          (measurable_of_finite fun b : Bool => if b = true then 1 else 0).comp (h.meas i)
      exact this (measurableSet_singleton j)
  rw [key hY, key hZ]

/-- `L_n < k` and `L_n > k` have the same chance. -/
theorem balanced (h : AfterHeads μ k X) (n : ℕ) :
    μ.real {ω | lead X (range (k + n)) ω < k} = μ.real {ω | (k : ℤ) < lead X (range (k + n)) ω} := by
  have split : ∀ᵐ ω ∂μ, lead X (range (k + n)) ω = k + D k X n ω := by
    filter_upwards [lead_split h n] with ω hω
    exact_mod_cast hω
  have l : μ.real {ω | lead X (range (k + n)) ω < k} = μ.real {ω | D k X n ω ∈ Set.Iio 0} := by
    refine measureReal_congr ?_
    filter_upwards [split] with ω hω
    change lead X (range (k + n)) ω < k ↔ D k X n ω < 0
    omega
  have r : μ.real {ω | (k : ℤ) < lead X (range (k + n)) ω} = μ.real {ω | D k X n ω ∈ Set.Ioi 0} := by
    refine measureReal_congr ?_
    filter_upwards [split] with ω hω
    change (k : ℤ) < lead X (range (k + n)) ω ↔ 0 < D k X n ω
    omega
  rw [l, r, same h.later (swap h.later) (range n)]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, swap_lead, Set.mem_Iio, Set.mem_Ioi, Left.neg_neg_iff]

/-! ## Part (b) -/

/-- If `|L_n| ≤ K`, then `|D| ≤ K + k`. -/
theorem small (h : AfterHeads μ k X) {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    μ.real {ω | |(lead X (range (k + n)) ω : ℝ)| ≤ K} ≤ (K + k + 1) / √(n + 1) := by
  have a : μ.real {ω | |(lead X (range (k + n)) ω : ℝ)| ≤ K} ≤
      μ.real {ω | |(D k X n ω : ℝ)| ≤ K + k} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [lead_split h n] with ω hω
    rw [hω]
    intro q
    obtain ⟨u, v⟩ := abs_le.mp q
    have := Nat.cast_nonneg (α := ℝ) k
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using a.trans (lead_near (range n) h.later (by positivity))

theorem small_limit (h : AfterHeads μ k X) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => μ.real {ω | |(lead X (range (k + n)) ω : ℝ)| ≤ K}) atTop (nhds 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (small h hK) ?_
  refine Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp ?_) _
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-! ## Part (c) -/

omit [MeasurableSpace Ω] in
/-- The share differs from `1/2` by `L_n / (2(k+n))`. -/
lemma share (X : ℕ → Ω → Bool) (N : ℕ) (hN : 1 ≤ N) (ω : Ω) :
    (heads X (range N) ω : ℝ) / N - 1 / 2 = lead X (range N) ω / (2 * N) := by
  have n0 : (N : ℝ) ≠ 0 := by positivity
  rw [lead_eq]
  push_cast [card_range]
  field_simp

/-- `E(D²) = n`, from the variance. -/
lemma D_sq (h : AfterHeads μ k X) (n : ℕ) : ∫ ω, (D k X n ω : ℝ) ^ 2 ∂μ = n := by
  have v := lead_var (range n) h.later
  rw [variance_eq_integral (lead_meas _ h.later).aemeasurable, lead_mean _ h.later] at v
  simpa using v

/-- `E(L_n²) = k² + 2k E(D) + E(D²) = k² + n`. -/
lemma second (h : AfterHeads μ k X) (n : ℕ) :
    ∫ ω, (lead X (range (k + n)) ω : ℝ) ^ 2 ∂μ = k ^ 2 + n := by
  have e : ∀ᵐ ω ∂μ, (lead X (range (k + n)) ω : ℝ) ^ 2 =
      (k ^ 2 + 2 * k * (D k X n ω : ℝ)) + (D k X n ω : ℝ) ^ 2 := by
    filter_upwards [lead_split h n] with ω hω
    rw [hω]; ring
  have i1 : Integrable (fun ω => 2 * (k : ℝ) * (D k X n ω : ℝ)) μ := (D_int h n).const_mul _
  have i2 : Integrable (fun ω => (k : ℝ) ^ 2 + 2 * k * (D k X n ω : ℝ)) μ :=
    (integrable_const _).add i1
  rw [integral_congr_ae e, integral_add i2
    (lead_memLp _ h.later).integrable_sq, integral_add (integrable_const _) i1,
    integral_const_mul, D_mean h n, D_sq h n]
  simp

lemma sq_int (h : AfterHeads μ k X) (n : ℕ) :
    Integrable (fun ω => (lead X (range (k + n)) ω : ℝ) ^ 2) μ := by
  have m : MemLp (fun ω => (k : ℝ) + (D k X n ω : ℝ)) 2 μ :=
    (memLp_const (k : ℝ)).add (lead_memLp _ h.later)
  refine m.integrable_sq.congr ?_
  filter_upwards [lead_split h n] with ω hω
  rw [hω]

/-- Markov's inequality for `L_n²`. -/
theorem share_far (h : AfterHeads μ k X) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    μ.real {ω | ε ≤ |(heads X (range (k + n)) ω : ℝ) / (k + n) - 1 / 2|} ≤
      (k ^ 2 + n) / (4 * ε ^ 2 * (k + n) ^ 2) := by
  have N0 : (0 : ℝ) < (k + n : ℕ) := by exact_mod_cast (by omega : 0 < k + n)
  have m := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω => sq_nonneg (lead X (range (k + n)) ω : ℝ)) (sq_int h n)
    (4 * ε ^ 2 * (k + n : ℕ) ^ 2)
  rw [second h n] at m
  have sub : {ω | ε ≤ |(heads X (range (k + n)) ω : ℝ) / (k + n) - 1 / 2|} ⊆
      {ω | 4 * ε ^ 2 * ((k + n : ℕ) : ℝ) ^ 2 ≤ (lead X (range (k + n)) ω : ℝ) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have s := share X (k + n) (by omega) ω
    rw [Nat.cast_add k n] at s
    rw [s, ← Nat.cast_add, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k + n : ℕ)),
      le_div_iff₀ (by positivity)] at hω
    calc 4 * ε ^ 2 * ((k + n : ℕ) : ℝ) ^ 2 = (ε * (2 * (k + n : ℕ))) ^ 2 := by ring
      _ ≤ |(lead X (range (k + n)) ω : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) hω 2
      _ = _ := sq_abs _
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ?_
  rw [← Nat.cast_add, le_div_iff₀ (by positivity), mul_comm]
  exact m

theorem share_limit (h : AfterHeads μ k X) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ.real {ω | ε ≤ |(heads X (range (k + n)) ω : ℝ) / (k + n) - 1 / 2|})
      atTop (nhds 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (share_far h hk hε) ?_
  -- `k² + n ≤ k (k + n)`, so the bound is at most `k / (4 ε² (k + n))`
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have up (n : ℕ) : ((k : ℝ) ^ 2 + n) / (4 * ε ^ 2 * (k + n) ^ 2) ≤
      (k / (4 * ε ^ 2)) / ((n : ℝ) + k) := by
    have n0 := Nat.cast_nonneg (α := ℝ) n
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((k : ℝ) ^ 2 + n) ≤ k * (k + n) := by nlinarith
    calc ((k : ℝ) ^ 2 + n) * (4 * ε ^ 2 * (n + k)) ≤ (k * (k + n)) * (4 * ε ^ 2 * (n + k)) := by
          gcongr
      _ = _ := by ring
  refine squeeze_zero (fun n => by positivity) up (Tendsto.const_div_atTop ?_ _)
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-! ## Part (d) -/

/-- The average number of heads is `k + n/2`, so the average share is `(k + n/2)/(k + n)`. -/
theorem mean_share (h : AfterHeads μ k X) (hk : 1 ≤ k) (n : ℕ) :
    ∫ ω, (heads X (range (k + n)) ω : ℝ) / (k + n) ∂μ = (k + n / 2) / (k + n) := by
  have N0 : (0 : ℝ) < (k : ℝ) + n := by exact_mod_cast (by omega : 0 < k + n)
  have e (ω) : (heads X (range (k + n)) ω : ℝ) / (k + n) =
      1 / 2 + (2 * ((k : ℝ) + n))⁻¹ * (lead X (range (k + n)) ω : ℝ) := by
    have s := share X (k + n) (by omega) ω
    rw [Nat.cast_add] at s
    rw [eq_add_of_sub_eq s]; ring
  have i : Integrable (fun ω => (lead X (range (k + n)) ω : ℝ)) μ :=
    ((integrable_const (k : ℝ)).add (D_int h n)).congr
      ((lead_split h n).mono fun ω hω => hω.symm)
  simp_rw [e]
  rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul, mean h n]
  simp
  field_simp
  ring

/-- `x.prob.averages.after-ten-heads.solution`. All four parts. In (d) the number of the first ten
heads that are made up for is ten minus the lead. -/
theorem after_heads (hk : 1 ≤ k) (h : AfterHeads μ k X) :
    (∀ n : ℕ, 1 ≤ n → ∫ ω, (lead X (range (k + n)) ω : ℝ) ∂μ = k ∧
      μ.real {ω | lead X (range (k + n)) ω < k} =
        μ.real {ω | (k : ℤ) < lead X (range (k + n)) ω}) ∧
    (∀ K : ℝ, 0 ≤ K →
      (∀ n : ℕ, 1 ≤ n →
        μ.real {ω | |(lead X (range (k + n)) ω : ℝ)| ≤ K} ≤ (K + k + 1) / √(n + 1)) ∧
      Tendsto (fun n : ℕ => μ.real {ω | |(lead X (range (k + n)) ω : ℝ)| ≤ K}) atTop (nhds 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ n : ℕ, 1 ≤ n →
        μ.real {ω | ε ≤ |(heads X (range (k + n)) ω : ℝ) / (k + n) - 1 / 2|} ≤
          (k ^ 2 + n) / (4 * ε ^ 2 * (k + n) ^ 2)) ∧
      Tendsto (fun n : ℕ => μ.real {ω | ε ≤ |(heads X (range (k + n)) ω : ℝ) / (k + n) - 1 / 2|})
        atTop (nhds 0)) ∧
    (k = 10 →
      ∫ ω, (heads X (range (10 + 1000)) ω : ℝ) / 1010 ∂μ = 510 / 1010 ∧
      |(510 / 1010 : ℝ) - 0.505| < 0.0001 ∧
      ∫ ω, (10 - (lead X (range (10 + 1000)) ω : ℝ)) ∂μ = 0) := by
  refine ⟨fun n _ => ⟨mean h n, balanced h n⟩,
    fun K hK => ⟨fun n _ => small h hK n, small_limit h hK⟩,
    fun ε hε => ⟨fun n _ => share_far h hk hε n, share_limit h hk hε⟩, ?_⟩
  rintro rfl
  refine ⟨?_, by norm_num [abs_lt], ?_⟩
  · have a := mean_share h hk 1000
    have e : ((10 : ℕ) : ℝ) + ((1000 : ℕ) : ℝ) = 1010 := by norm_num
    rw [e] at a
    exact a.trans (by norm_num)
  · have i : Integrable (fun ω => (lead X (range (10 + 1000)) ω : ℝ)) μ :=
      ((integrable_const ((10 : ℕ) : ℝ)).add (D_int h 1000)).congr
        ((lead_split h 1000).mono fun ω hω => hω.symm)
    rw [integral_sub (integrable_const _) i, mean h 1000]
    simp

end Arche.Lessons.Next.N12Averages.LeadAfterTen
