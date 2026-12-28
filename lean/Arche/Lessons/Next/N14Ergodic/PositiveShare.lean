import Arche.Lessons.Ergodic.Birkhoff

/-!
Almost every point of a set `A` spends a positive share of its time in `A`, and no positive lower
bound for this share depends on the measure of `A` alone.
-/

open MeasureTheory Filter Topology Set

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.PositiveShare

open Classical in
/-- The number `a_n(x)` of the `i` with `0 ≤ i < n` and `T^i(x) ∈ A`. -/
def a {X : Type*} (T : X → X) (A : Set X) (n : ℕ) (x : X) : ℕ :=
  ((Finset.range n).filter fun i => T^[i] x ∈ A).card

/-- The set `Z` of the points `x` with `a_n(x)/n → 0`. -/
def Z {X : Type*} (T : X → X) (A : Set X) : Set X :=
  {x | Tendsto (fun n : ℕ => (a T A n x : ℝ) / n) atTop (𝓝 0)}

section general

variable {X : Type*} {T : X → X} {A : Set X}

lemma a_eq (n : ℕ) (x : X) : (a T A n x : ℝ) = birkhoffSum T (A.indicator 1) n x := by
  classical
  simp [a, birkhoffSum, indicator_apply]

/-- Step 1: `a_n(T(x))` and `a_n(x)` differ by at most `1`. -/
lemma a_shift (n : ℕ) (x : X) : |(a T A n (T x) : ℝ) - a T A n x| ≤ 1 := by
  rw [a_eq, a_eq, birkhoffSum_apply_sub_birkhoffSum]
  by_cases h1 : T^[n] x ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2]

/-- Step 1: part (a). -/
lemma Z_inv : T ⁻¹' Z T A = Z T A := by
  ext x
  have d : Tendsto (fun n : ℕ => (a T A n (T x) : ℝ) / n - (a T A n x : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_natCast]
    exact div_le_div_of_nonneg_right (a_shift n x) n.cast_nonneg
  constructor
  · intro h
    have t := Tendsto.sub (show Tendsto (fun n : ℕ => (a T A n (T x) : ℝ) / n) atTop (𝓝 0) from h) d
    simp only [sub_sub_cancel, sub_zero] at t
    exact t
  · intro h
    have t := Tendsto.add (show Tendsto (fun n : ℕ => (a T A n x : ℝ) / n) atTop (𝓝 0) from h) d
    simp only [add_sub_cancel, add_zero] at t
    exact t

lemma share_mem (n : ℕ) (x : X) : (a T A n x : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by positivity, div_le_one_of_le₀ ?_ n.cast_nonneg⟩
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- Step 2: a point of `Z` has its whole orbit in `Z`. -/
lemma Z_iter (i : ℕ) : T^[i] ⁻¹' Z T A = Z T A := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ, preimage_comp, ih, Z_inv]

/-- Step 3: part (c). A point that returns only finitely often has bounded `a_n(x)`, so it lies in
`Z`. -/
lemma finitely_often {x : X} (hx : ¬∀ N : ℕ, ∃ n > N, T^[n] x ∈ A) : x ∈ Z T A := by
  classical
  push Not at hx
  obtain ⟨N, hN⟩ := hx
  have b (n : ℕ) : a T A n x ≤ N + 1 := by
    rw [← Finset.card_range (N + 1)]
    refine Finset.card_le_card fun i hi => Finset.mem_range.2 ?_
    by_contra c
    exact hN i (by omega) (Finset.mem_filter.1 hi).2
  refine squeeze_zero (fun n => (share_mem n x).1) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((N : ℝ) + 1))
  exact div_le_div_of_nonneg_right (by exact_mod_cast b n) n.cast_nonneg

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma a_meas (hT : Measurable T) (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun x => (a T A n x : ℝ) / n := by
  simp only [a_eq, birkhoffSum]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_one.indicator hA).comp (hT.iterate i)).div_const _

lemma Z_meas (hT : Measurable T) (hA : MeasurableSet A) : MeasurableSet (Z T A) :=
  measurableSet_tendsto (𝓝 0) (a_meas hT hA)

/-- Step 2: `∫_Z a_n/n = μ(A ∩ Z)`. -/
lemma mean_visits (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Z T A, (a T A n x : ℝ) / n ∂μ = μ.real (A ∩ Z T A) := by
  have hZ := Z_meas h.measurable hA
  have one (i : ℕ) : ∫ x in Z T A, A.indicator (1 : X → ℝ) (T^[i] x) ∂μ = μ.real (A ∩ Z T A) := by
    have m : MeasurableSet (T^[i] ⁻¹' A) := h.measurable.iterate i hA
    have e : (fun x => A.indicator (1 : X → ℝ) (T^[i] x)) = (T^[i] ⁻¹' A).indicator 1 := rfl
    rw [e, integral_indicator_one m, measureReal_restrict_apply m, ← Z_iter (T := T) (A := A) i,
      ← preimage_inter, Z_iter, measureReal_def, measureReal_def,
      (h.iterate i).measure_preimage (hA.inter hZ).nullMeasurableSet]
  have int (i : ℕ) : Integrable (fun x => A.indicator (1 : X → ℝ) (T^[i] x)) (μ.restrict (Z T A)) :=
    (integrable_const (1 : ℝ)).indicator (h.measurable.iterate i hA)
  simp only [a_eq, birkhoffSum]
  rw [integral_div, integral_finsetSum _ fun i _ => int i]
  simp only [one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Step 2: part (b), `μ(A ∩ Z) = 0`. -/
lemma null (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) : μ (A ∩ Z T A) = 0 := by
  have hZ := Z_meas h.measurable hA
  have lim : Tendsto (fun n : ℕ => ∫ x in Z T A, (a T A n x : ℝ) / n ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ.restrict (Z T A))
      (F := fun n x => (a T A n x : ℝ) / n) (f := fun _ => 0) (fun _ => (1 : ℝ))
      (fun n => (a_meas h.measurable hA n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (share_mem n x).1]; exact (share_mem n x).2)
      (ae_restrict_of_forall_mem hZ fun x hx => hx)
    simpa using this
  have z : μ.real (A ∩ Z T A) = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn using (mean_visits h hA hn).symm)) lim
  exact (measureReal_eq_zero_iff).1 z

/-- Part (b) in words: almost every point of `A` spends a positive share of its time in `A`. -/
lemma positive (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, x ∈ A → ∃ l > 0, Tendsto (fun n : ℕ => (a T A n x : ℝ) / n) atTop (𝓝 l) := by
  obtain ⟨g, conv, -⟩ := Arche.Lessons.Ergodic.Birkhoff.birkhoff h
    ((integrable_const (1 : ℝ)).indicator hA : Integrable (A.indicator (1 : X → ℝ)) μ)
  filter_upwards [conv, measure_eq_zero_iff_ae_notMem.1 (null h hA)] with x hx hn hxA
  have t : Tendsto (fun n : ℕ => (a T A n x : ℝ) / n) atTop (𝓝 (g x)) := by
    simp only [a_eq]; exact hx
  refine ⟨g x, lt_of_le_of_ne (ge_of_tendsto' t fun n => (share_mem n x).1) fun e => ?_, t⟩
  exact hn ⟨hxA, by rw [← e] at t; exact t⟩

/-- Step 3: almost every point of `A` returns to `A` infinitely often. -/
lemma returns (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, x ∈ A → ∀ N : ℕ, ∃ n > N, T^[n] x ∈ A := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null h hA)] with x hn hxA
  by_contra c
  exact hn ⟨hxA, finitely_often c⟩

end general

/-! ### Step 4: part (d) -/

/-- `m` points on a cycle and two points at rest. -/
def Pt (m : ℕ) : Type := ZMod m ⊕ Bool

instance (m : ℕ) : MeasurableSpace (Pt m) := ⊤
instance (m : ℕ) : DiscreteMeasurableSpace (Pt m) := ⟨fun _ => trivial⟩
instance (m : ℕ) [NeZero m] : Fintype (Pt m) := inferInstanceAs (Fintype (ZMod m ⊕ Bool))

/-- The points of the cycle. -/
def cy {m : ℕ} (z : ZMod m) : Pt m := Sum.inl z

/-- The two points at rest. -/
def rest {m : ℕ} (b : Bool) : Pt m := Sum.inr b

/-- The motion goes round the cycle and leaves the other two points in place. -/
def rot (m : ℕ) : Pt m ≃ Pt m := (Equiv.addRight (1 : ZMod m)).sumCongr (Equiv.refl Bool)

/-- The weights: `1/(2m)` on the cycle, `1/2 - 1/(2m)` and `1/(2m)` at rest. -/
def w (m : ℕ) : Pt m → ℝ :=
  Sum.elim (fun _ => 1 / (2 * m)) fun b => if b then 1 / 2 - 1 / (2 * m) else 1 / (2 * m)

/-- The measure with these weights. -/
def ν (m : ℕ) [NeZero m] : Measure (Pt m) := ∑ x, ENNReal.ofReal (w m x) • Measure.dirac x

/-- One point of the cycle and the point at rest of the measure `1/2 - 1/(2m)`. -/
def B (m : ℕ) : Set (Pt m) := {cy 0, rest true}

variable {m : ℕ} [NeZero m]

lemma m_pos : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le (n := m)

lemma w_nonneg (x : Pt m) : 0 ≤ w m x := by
  have h : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le <;> linarith [m_pos (m := m)]
  have h' : 0 ≤ 1 / (2 * (m : ℝ)) := by positivity
  rcases x with x | _ | _
  · exact h'
  · exact h'
  · exact sub_nonneg.2 h

lemma ν_apply (s : Set (Pt m)) : ν m s = ∑ x, ENNReal.ofReal (w m x) * s.indicator 1 x := by
  simp [ν]

lemma ν_preserves : MeasurePreserving (rot m) (ν m) (ν m) := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s _
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete), ν_apply, ν_apply,
    ← (rot m).sum_comp fun x => ENNReal.ofReal (w m x) * s.indicator 1 x]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : w m (rot m x) = w m x := by rcases x with x | x <;> rfl
  rw [this]; rfl

lemma ν_prob : IsProbabilityMeasure (ν m) := by
  refine ⟨?_⟩
  rw [ν_apply]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => w_nonneg x, ENNReal.ofReal_eq_one]
  have : ∑ x : Pt m, w m x = ∑ x : ZMod m, w m (Sum.inl x) + ∑ x : Bool, w m (Sum.inr x) :=
    Fintype.sum_sum_type (w m)
  rw [this]
  have := m_pos (m := m)
  simp [w, ZMod.card]
  field_simp
  ring

lemma ν_single (x : Pt m) : ν m {x} = ENNReal.ofReal (w m x) := by
  classical
  rw [ν_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

/-- `μ(A) = 1/2` for every `m`. -/
lemma ν_B : (ν m).real (B m) = 1 / 2 := by
  have d : Disjoint ({cy 0} : Set (Pt m)) {rest true} := by
    rw [disjoint_singleton]; exact Sum.inl_ne_inr
  rw [measureReal_def, B, ← singleton_union, measure_union d MeasurableSet.of_discrete, ν_single,
    ν_single, ← ENNReal.ofReal_add (w_nonneg _) (w_nonneg _),
    ENNReal.toReal_ofReal (add_nonneg (w_nonneg _) (w_nonneg _))]
  simp [w, cy, rest]

/-- The point of the cycle in `A` spends the share `1/m` of its time in `A`. -/
lemma share : Tendsto (fun n : ℕ => (a (rot m) (B m) n (cy 0) : ℝ) / n) atTop
    (𝓝 (1 / (m : ℝ))) := by
  classical
  have orb (i : ℕ) : (rot m)^[i] (cy 0) = cy (i : ZMod m) := by
    induction i with
    | zero => rw [Nat.cast_zero]; rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]; rfl
  have mem (i : ℕ) : (rot m)^[i] (cy 0) ∈ B m ↔ i ≡ 0 [MOD m] := by
    rw [orb, Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact Sum.inl_injective h
      · exact absurd h Sum.inl_ne_inr
    · intro h; rw [h]; exact Or.inl rfl
  have m0 : 0 < m := NeZero.pos m
  have cnt (n : ℕ) : a (rot m) (B m) n (cy 0) = n / m + if 0 < n % m then 1 else 0 := by
    have := Nat.count_modEq_card n m0 0
    rw [Nat.count_eq_card_filter_range, Nat.zero_mod] at this
    rw [← this]
    unfold a
    simp only [mem]
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have lo (n : ℕ) : n ≤ m * a (rot m) (B m) n (cy 0) := by
    rw [cnt]
    have := Nat.div_add_mod n m
    have l := Nat.mod_lt n m0
    split_ifs <;> rw [mul_add] <;> omega
  have hi (n : ℕ) : m * a (rot m) (B m) n (cy 0) ≤ n + m := by
    rw [cnt]
    have := Nat.div_add_mod n m
    split_ifs <;> rw [mul_add] <;> omega
  have up : Tendsto (fun n : ℕ => 1 / (m : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 / m)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 / (m : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ m1 hn', one_mul, mul_comm]
    exact_mod_cast lo n
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_add_div _ _ m1.ne' hn'.ne', div_le_div_iff₀ hn' (by positivity)]
    have : (m : ℝ) * a (rot m) (B m) n (cy 0) ≤ n + m := by exact_mod_cast hi n
    nlinarith

/-- Step 4: no positive lower bound depends on `μ(A)` alone. -/
lemma no_bound : ¬∃ c : ℝ → ℝ, (∀ t, 0 < t → 0 < c t) ∧
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
      (A : Set X), MeasurePreserving T μ μ → MeasurableSet A →
      ∀ᵐ x ∂μ, x ∈ A → ∀ l, Tendsto (fun n : ℕ => (a T A n x : ℝ) / n) atTop (𝓝 l) →
        c (μ.real A) ≤ l := by
  rintro ⟨c, pos, H⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (pos (1 / 2) (by norm_num))
  have : IsProbabilityMeasure (ν (k + 1)) := ν_prob
  have h := H (Pt (k + 1)) (ν (k + 1)) (rot (k + 1)) (B (k + 1)) ν_preserves .of_discrete
  rw [ν_B] at h
  -- the point `0` of the cycle has positive measure, so it is no exception
  have hz : c (1 / 2) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    by_contra bad
    have z := measure_mono_null (singleton_subset_iff.2 (show (cy 0 : Pt (k + 1)) ∈ {x | ¬_}
      from fun g => bad (g (Or.inl rfl) _ share))) (ae_iff.1 h)
    rw [ν_single, ENNReal.ofReal_eq_zero] at z
    have : (0 : ℝ) < 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
    exact absurd z (not_le.2 this)
  push_cast at hz
  linarith

/-- `x.ana.orbit-means.positive-share.solution`. Parts (a) to (d). -/
theorem positive_share :
    (∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
      (A : Set X), MeasurePreserving T μ μ → MeasurableSet A →
      T ⁻¹' Z T A = Z T A ∧
      μ (A ∩ Z T A) = 0 ∧
      (∀ᵐ x ∂μ, x ∈ A → ∃ l > 0, Tendsto (fun n : ℕ => (a T A n x : ℝ) / n) atTop (𝓝 l)) ∧
      ({x | ¬∀ N : ℕ, ∃ n > N, T^[n] x ∈ A} ⊆ Z T A) ∧
      ∀ᵐ x ∂μ, x ∈ A → ∀ N : ℕ, ∃ n > N, T^[n] x ∈ A) ∧
    ¬∃ c : ℝ → ℝ, (∀ t, 0 < t → 0 < c t) ∧
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
        (A : Set X), MeasurePreserving T μ μ → MeasurableSet A →
        ∀ᵐ x ∂μ, x ∈ A → ∀ l, Tendsto (fun n : ℕ => (a T A n x : ℝ) / n) atTop (𝓝 l) →
          c (μ.real A) ≤ l :=
  ⟨fun _ _ _ _ _ _ h hA => ⟨Z_inv, null h hA, positive h hA, fun _ => finitely_often,
    returns h hA⟩, no_bound⟩

end Arche.Lessons.Next.N14Ergodic.PositiveShare
