import Mathlib

/-!
Certificates for claims of the inquiry "derivative first" (batch Deriv2).
-/

namespace Arche.Lessons.Claims.Deriv2

open Real Set Filter Polynomial MeasureTheory
open scoped Topology

/-- `ladder`: the least length of the lines through the inner corner. -/
theorem ladder (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    IsLeast ((fun θ => p / cos θ + q / sin θ) '' Ioo 0 (π / 2))
      ((p ^ ((2 : ℝ) / 3) + q ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ p = a ^ 3 := by
    refine ⟨p ^ ((1 : ℝ) / 3), rpow_pos_of_pos hp _, ?_⟩
    rw [← rpow_natCast, ← rpow_mul hp.le]; norm_num
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ q = b ^ 3 := by
    refine ⟨q ^ ((1 : ℝ) / 3), rpow_pos_of_pos hq _, ?_⟩
    rw [← rpow_natCast, ← rpow_mul hq.le]; norm_num
  have h23 : ∀ x : ℝ, 0 < x → (x ^ 3) ^ ((2 : ℝ) / 3) = x ^ 2 := by
    intro x hx
    rw [← rpow_natCast x 3, ← rpow_mul hx.le, ← rpow_natCast x 2]; norm_num
  rw [h23 a ha, h23 b hb]
  set r := √(a ^ 2 + b ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have hval : (a ^ 2 + b ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 := by
    rw [← hr2, ← rpow_natCast r 2, ← rpow_mul hr0.le, ← rpow_natCast r 3]; norm_num
  rw [hval]
  obtain ⟨c0, hc0, hac⟩ : ∃ c0 : ℝ, 0 < c0 ∧ a = r * c0 :=
    ⟨a / r, div_pos ha hr0, by field_simp⟩
  obtain ⟨s0, hs0, hbs⟩ : ∃ s0 : ℝ, 0 < s0 ∧ b = r * s0 :=
    ⟨b / r, div_pos hb hr0, by field_simp⟩
  have h1 : c0 ^ 2 + s0 ^ 2 = 1 := by
    have : r ^ 2 * (c0 ^ 2 + s0 ^ 2) = r ^ 2 * 1 := by
      rw [mul_one]; nth_rewrite 2 [hr2]; rw [hac, hbs]; ring
    exact mul_left_cancel₀ (by positivity) this
  constructor
  · refine ⟨arctan (b / a), ⟨?_, arctan_lt_pi_div_two _⟩, ?_⟩
    · rw [← arctan_zero]; exact arctan_strictMono (div_pos hb ha)
    · have hsq : √(1 + (b / a) ^ 2) = r / a := by
        rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, hr2]
        field_simp
      simp only [cos_arctan, sin_arctan, hsq]
      have e1 : a ^ 3 / (1 / (r / a)) = a ^ 2 * r := by field_simp
      have e2 : b ^ 3 / (b / a / (r / a)) = b ^ 2 * r := by field_simp
      rw [e1, e2, ← add_mul, ← hr2]; ring
  · rintro _ ⟨θ, ⟨h0, h2⟩, rfl⟩
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    have hcs := sin_sq_add_cos_sq θ
    simp only
    set c := cos θ
    set s := sin θ
    have hD : 0 < c0 * c + s0 * s := by positivity
    have hD1 : c0 * c + s0 * s ≤ 1 := by
      nlinarith [sq_nonneg (c0 - c), sq_nonneg (s0 - s)]
    have key : 1 / (c0 * c + s0 * s) ≤ c0 ^ 3 / c + s0 ^ 3 / s := by
      rw [div_add_div _ _ hc.ne' hs.ne', div_le_div_iff₀ hD (mul_pos hc hs)]
      have : (c0 ^ 3 * s + c * s0 ^ 3) * (c0 * c + s0 * s) - c * s * (c0 ^ 2 + s0 ^ 2) ^ 2
          = c0 * s0 * (c0 * s - s0 * c) ^ 2 := by ring
      rw [h1] at this
      have : 0 ≤ c0 * s0 * (c0 * s - s0 * c) ^ 2 := by positivity
      linarith
    have key1 : 1 ≤ c0 ^ 3 / c + s0 ^ 3 / s :=
      le_trans (by rw [le_div_iff₀ hD]; linarith) key
    have : a ^ 3 / c + b ^ 3 / s = r ^ 3 * (c0 ^ 3 / c + s0 ^ 3 / s) := by
      rw [hac, hbs]; ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) key1

/-- `tangent-list`: a convex differentiable function is recovered from its list of tangents. -/
theorem tangent_list (f : ℝ → ℝ) (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) :
    ∃ fs : ℝ → ℝ, (∀ m ∈ range (deriv f), IsGreatest (range fun y => m * y - f y) (fs m)) ∧
      ∀ x, IsGreatest ((fun m => m * x - fs m) '' range (deriv f)) (f x) := by
  have tangent : ∀ x y, f x + deriv f x * (y - x) ≤ f y := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · have := hc.deriv_le_slope (mem_univ x) (mem_univ y) h (hd x)
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · subst h; simp
    · have := hc.slope_le_deriv (mem_univ y) (mem_univ x) h (hd x)
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  have great : ∀ x, IsGreatest (range fun y => deriv f x * y - f y) (deriv f x * x - f x) := by
    intro x
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := tangent x y
    simp only
    nlinarith
  refine ⟨fun m => sSup (range fun y => m * y - f y), ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    simp only
    rw [(great x).csSup_eq]
    exact great x
  · constructor
    · refine ⟨deriv f x, ⟨x, rfl⟩, ?_⟩
      simp only
      rw [(great x).csSup_eq]; ring
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      simp only
      rw [(great z).csSup_eq]
      have := tangent z x
      nlinarith

/-- `exceptions`: slope zero outside a countable set. -/
theorem exceptions (a b : ℝ) (hab : a < b) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (D : Set ℝ) (hD : D.Countable) (_hsub : D ⊆ Ioo a b)
    (h : ∀ x ∈ Ioo a b \ D, HasDerivAt f 0 x) : f a = f b := by
  have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => (0 : ℝ))
    hab.le hD hf h intervalIntegrable_const
  simp at this
  linarith

/-! ### The staircase -/

noncomputable def stage : ℕ → ℝ → ℝ
  | 0, x => max 0 (min x 1)
  | n + 1, x => (stage n (3 * x) + stage n (3 * x - 2)) / 2

lemma stage_cont (n : ℕ) : Continuous (stage n) := by
  induction n with
  | zero => exact continuous_const.max (continuous_id.min continuous_const)
  | succ n ih =>
    exact ((ih.comp (by fun_prop : Continuous fun x : ℝ => 3 * x)).add
      (ih.comp (by fun_prop : Continuous fun x : ℝ => 3 * x - 2))).div_const 2

lemma stage_mono (n : ℕ) : Monotone (stage n) := by
  induction n with
  | zero => intro x y h; exact max_le_max le_rfl (min_le_min h le_rfl)
  | succ n ih =>
    intro x y h
    have h1 := ih (show 3 * x ≤ 3 * y by linarith)
    have h2 := ih (show 3 * x - 2 ≤ 3 * y - 2 by linarith)
    simp only [stage]; linarith

lemma stage_low (n : ℕ) : ∀ x ≤ 0, stage n x = 0 := by
  induction n with
  | zero => intro x h; simp [stage, min_le_iff, h]
  | succ n ih =>
    intro x h
    simp only [stage, ih (3 * x) (by linarith), ih (3 * x - 2) (by linarith)]; norm_num

lemma stage_high (n : ℕ) : ∀ x, 1 ≤ x → stage n x = 1 := by
  induction n with
  | zero => intro x h; simp [stage, h]
  | succ n ih =>
    intro x h
    simp only [stage, ih (3 * x) (by linarith), ih (3 * x - 2) (by linarith)]; norm_num

lemma stage_mem (n : ℕ) (x : ℝ) : 0 ≤ stage n x ∧ stage n x ≤ 1 := by
  constructor
  · have := stage_mono n (min_le_left x 0)
    rwa [stage_low n _ (min_le_right x 0)] at this
  · have := stage_mono n (le_max_left x 1)
    rwa [stage_high n _ (le_max_right x 1)] at this

lemma stage_step (n : ℕ) : ∀ x, |stage (n + 1) x - stage n x| ≤ 1 * (1 / 2) ^ n := by
  induction n with
  | zero =>
    intro x
    have h1 := stage_mem 1 x
    have h0 := stage_mem 0 x
    simp only [zero_add, pow_zero, mul_one]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h0.1, h0.2]
  | succ n ih =>
    intro x
    have e : stage (n + 1 + 1) x - stage (n + 1) x =
        ((stage (n + 1) (3 * x) - stage n (3 * x)) +
          (stage (n + 1) (3 * x - 2) - stage n (3 * x - 2))) / 2 := by
      conv_lhs => rw [show stage (n + 1 + 1) x =
        (stage (n + 1) (3 * x) + stage (n + 1) (3 * x - 2)) / 2 from rfl,
        show stage (n + 1) x = (stage n (3 * x) + stage n (3 * x - 2)) / 2 from rfl]
      ring
    have hz : stage (n + 1) (3 * x) - stage n (3 * x) = 0 ∨
        stage (n + 1) (3 * x - 2) - stage n (3 * x - 2) = 0 := by
      rcases le_or_gt x (1 / 3) with h | h
      · right
        rw [stage_low _ _ (by linarith), stage_low _ _ (by linarith), sub_self]
      · left
        rw [stage_high _ _ (by linarith), stage_high _ _ (by linarith), sub_self]
    rw [e, abs_div, abs_two, pow_succ]
    rcases hz with h | h
    · rw [h, zero_add]; have := ih (3 * x - 2); linarith
    · rw [h, add_zero]; have := ih (3 * x); linarith

noncomputable def stair (x : ℝ) : ℝ := limUnder atTop fun n => stage n x

lemma stage_tendsto (x : ℝ) : Tendsto (fun n => stage n x) atTop (𝓝 (stair x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n => ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact stage_step n x

lemma stair_cont : Continuous stair := by
  have hu : TendstoUniformly stage stair atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have : Tendsto (fun n : ℕ => (1 : ℝ) * (1 / 2) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 1).div_const (1 - 1 / 2)
      simpa using this
    filter_upwards [this.eventually_lt_const hε] with n hn x
    rw [dist_comm]
    refine lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto (1 / 2) 1 (by norm_num)
      (fun m => ?_) (stage_tendsto x) n) hn
    rw [Real.dist_eq, abs_sub_comm]
    exact stage_step m x
  exact hu.continuous (Frequently.of_forall stage_cont)

lemma stair_mono : Monotone stair := fun x y h =>
  le_of_tendsto_of_tendsto' (stage_tendsto x) (stage_tendsto y) fun n => stage_mono n h

lemma stair_low {x : ℝ} (h : x ≤ 0) : stair x = 0 :=
  tendsto_nhds_unique (stage_tendsto x) (by simp [stage_low _ x h])

lemma stair_high {x : ℝ} (h : 1 ≤ x) : stair x = 1 :=
  tendsto_nhds_unique (stage_tendsto x) (by simp [stage_high _ x h])

lemma stair_eq (x : ℝ) : stair x = (stair (3 * x) + stair (3 * x - 2)) / 2 := by
  have h1 := (stage_tendsto x).comp (tendsto_add_atTop_nat 1)
  have h2 := ((stage_tendsto (3 * x)).add (stage_tendsto (3 * x - 2))).div_const 2
  exact tendsto_nhds_unique h1 h2

def flatSet : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ ∀ᶠ y in 𝓝 x, stair y = stair x}

lemma flat_open : IsOpen flatSet := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, h⟩
  filter_upwards [isOpen_Ioo.mem_nhds hx, h.eventually_nhds, h] with y hy h1 h2
  exact ⟨hy, h1.mono fun z hz => hz.trans h2.symm⟩

lemma flat_volume : volume flatSet = 1 := by
  set U := flatSet with hU
  have hsub : U ⊆ Ioo (0 : ℝ) 1 := fun x hx => hx.1
  have hle : volume U ≤ 1 := by
    calc volume U ≤ volume (Ioo (0 : ℝ) 1) := measure_mono hsub
      _ = 1 := by simp
  have hfin : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  set A := Ioo (1 / 3 : ℝ) (2 / 3)
  set B := (fun x : ℝ => 3 * x) ⁻¹' U
  set C := (fun x : ℝ => 3 * x - 2) ⁻¹' U
  have hB : B ⊆ Ioo (0 : ℝ) (1 / 3) := by
    intro x hx
    have := hsub hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hC : C ⊆ Ioo (2 / 3 : ℝ) 1 := by
    intro x hx
    have := hsub hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hAU : A ⊆ U := by
    intro x hx
    have key : ∀ y ∈ A, stair y = 1 / 2 := by
      intro y hy
      rw [stair_eq, stair_high (by linarith [hy.1]), stair_low (by linarith [hy.2])]
      norm_num
    refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [key y hy, key x hx]
  have hBU : B ⊆ U := by
    intro x hx
    have hx' := hB hx
    refine ⟨⟨hx'.1, by linarith [hx'.2]⟩, ?_⟩
    have h3 : ∀ᶠ y in 𝓝 x, stair (3 * y) = stair (3 * x) :=
      (by fun_prop : Continuous fun y : ℝ => 3 * y).continuousAt.eventually hx.2
    have key : ∀ y ∈ Ioo (0 : ℝ) (1 / 3), stair y = stair (3 * y) / 2 := by
      intro y hy
      rw [stair_eq, stair_low (x := 3 * y - 2) (by linarith [hy.2]), add_zero]
    filter_upwards [h3, isOpen_Ioo.mem_nhds hx'] with y h1 h2
    rw [key y h2, key x hx', h1]
  have hCU : C ⊆ U := by
    intro x hx
    have hx' := hC hx
    refine ⟨⟨by linarith [hx'.1], hx'.2⟩, ?_⟩
    have h3 : ∀ᶠ y in 𝓝 x, stair (3 * y - 2) = stair (3 * x - 2) :=
      (by fun_prop : Continuous fun y : ℝ => 3 * y - 2).continuousAt.eventually hx.2
    have key : ∀ y ∈ Ioo (2 / 3 : ℝ) 1, stair y = (1 + stair (3 * y - 2)) / 2 := by
      intro y hy
      rw [stair_eq, stair_high (x := 3 * y) (by linarith [hy.1])]
    filter_upwards [h3, isOpen_Ioo.mem_nhds hx'] with y h1 h2
    rw [key y h2, key x hx', h1]
  have hBv : volume B = ENNReal.ofReal (1 / 3) * volume U := by
    rw [Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hCv : volume C = ENNReal.ofReal (1 / 3) * volume U := by
    have : C = (fun x : ℝ => x + (-(2 / 3))) ⁻¹' B := by
      ext x
      simp only [C, B, mem_preimage]
      rw [show 3 * (x + -(2 / 3)) = 3 * x - 2 by ring]
    rw [this, measure_preimage_add_right, hBv]
  have hBm : MeasurableSet B := (flat_open.preimage (by fun_prop)).measurableSet
  have hCm : MeasurableSet C := (flat_open.preimage (by fun_prop)).measurableSet
  have d1 : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.1, (hB h2).2]
  have d2 : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_left]
    rintro x (h1 | h1) h2
    · linarith [h1.2, (hC h2).1]
    · linarith [(hB h1).2, (hC h2).1]
  have hsum : volume A + volume B + volume C ≤ volume U := by
    rw [← measure_union d1 hBm, ← measure_union d2 hCm]
    exact measure_mono (union_subset (union_subset hAU hBU) hCU)
  have hAv : volume A = ENNReal.ofReal (1 / 3) := by
    simp only [A, Real.volume_Ioo]; norm_num
  rw [hAv, hBv, hCv] at hsum
  have hu : ENNReal.ofReal (volume U).toReal = volume U := ENNReal.ofReal_toReal hfin
  set u := (volume U).toReal with hudef
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  rw [← hu, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff hu0] at hsum
  have h1 : 1 ≤ u := by linarith
  refine le_antisymm hle ?_
  rw [← hu]
  exact ENNReal.one_le_ofReal.2 h1

/-- `staircase`: the devil's staircase. -/
theorem staircase :
    ∃ f : ℝ → ℝ, ∃ U : Set ℝ, ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
      MonotoneOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧ IsOpen U ∧ U ⊆ Ioo 0 1 ∧ volume U = 1 ∧
      ∀ x ∈ U, HasDerivAt f 0 x := by
  refine ⟨stair, flatSet, stair_cont.continuousOn, ?_, stair_mono.monotoneOn _,
    stair_low le_rfl, stair_high le_rfl, flat_open, fun x hx => hx.1, flat_volume, ?_⟩
  · intro x hx
    have h0 := stair_mono hx.1
    have h1 := stair_mono hx.2
    rw [stair_low le_rfl] at h0
    rw [stair_high le_rfl] at h1
    exact ⟨h0, h1⟩
  · intro x hx
    exact (hasDerivAt_const x (stair x)).congr_of_eventuallyEq hx.2

/-! ### Speed bounds -/

/-- Looking forwards from `x`, as long as the derivative is known on `[x, x + h]`. -/
lemma forward (f f' : ℝ → ℝ) (x h : ℝ) (hh : 0 ≤ h) (s : Set ℝ) (hs : Icc x (x + h) ⊆ s)
    (hd : ∀ y ∈ s, HasDerivWithinAt f (f' y) s y)
    (hl : ∀ y ∈ s, ∀ z ∈ s, |f' y - f' z| ≤ |y - z|) :
    f x + f' x * h - h ^ 2 / 2 ≤ f (x + h) := by
  let g : ℝ → ℝ := fun y => f y - f' x * (y - x) + (y - x) ^ 2 / 2
  have hg : ∀ y ∈ Icc x (x + h),
      HasDerivWithinAt g (f' y - f' x + (y - x)) (Icc x (x + h)) y := by
    intro y hy
    have h1 := (hd y (hs hy)).mono hs
    have h2 : HasDerivWithinAt (fun y => y - x) 1 (Icc x (x + h)) y :=
      (hasDerivWithinAt_id y _).sub_const x
    have h3 := (h1.sub (h2.const_mul (f' x))).add ((h2.pow 2).div_const 2)
    refine h3.congr_deriv ?_
    push_cast
    ring
  have hm : MonotoneOn g (Icc x (x + h)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => f' y - f' x + (y - x))
      (convex_Icc _ _) (fun y hy => (hg y hy).continuousWithinAt)
      (fun y hy => (hg y (interior_subset hy)).mono interior_subset) (fun y hy => ?_)
    have hy' : y ∈ Icc x (x + h) := interior_subset hy
    have := hl y (hs hy') x (hs (left_mem_Icc.2 (by linarith)))
    rw [abs_of_nonneg (by linarith [hy'.1] : 0 ≤ y - x), abs_le] at this
    linarith [this.1]
  have := hm (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  simp only [g, sub_self, mul_zero, add_sub_cancel_left] at this
  linarith

/-- The derivative of a ride that brakes or accelerates from the data of `u`. -/
lemma ride (u : ℝ → ℝ) (hu : Continuous u) (c t : ℝ) :
    HasDerivAt (fun t => c + ∫ s in (0 : ℝ)..t, u s) (u t) t :=
  (hu.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add c

/-- `speed`: between the place and the brake, on the whole line. -/
theorem speed :
    (∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → (∀ x, f x ∈ Icc (-1 : ℝ) 1) →
      (∀ x y, |f' x - f' y| ≤ |x - y|) → ∀ x, |f' x| ≤ √2) ∧
    (∃ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) ∧ (∀ x, f x ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x y, |f' x - f' y| ≤ |x - y|) ∧ f' 0 = √2) := by
  have r2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
  have r0 : (0 : ℝ) < √2 := by positivity
  constructor
  · intro f f' hd hb hl x
    have one : ∀ f f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) → (∀ x, f x ∈ Icc (-1 : ℝ) 1) →
        (∀ x y, |f' x - f' y| ≤ |x - y|) → f' x ≤ √2 := by
      intro f f' hd hb hl
      have h1 := forward f f' x (√2) r0.le univ (subset_univ _)
        (fun y _ => (hd y).hasDerivWithinAt) (fun y _ z _ => hl y z)
      -- the same, looking backwards
      have h2 := forward (fun y => -f (2 * x - y)) (fun y => f' (2 * x - y)) x (√2) r0.le
        univ (subset_univ _)
        (fun y _ => by
          have := ((hd (2 * x - y)).comp y ((hasDerivAt_id y).const_sub (2 * x))).neg
          exact (this.congr_deriv (by ring)).hasDerivWithinAt)
        (fun y _ z _ => by
          have := hl (2 * x - y) (2 * x - z)
          rwa [show 2 * x - y - (2 * x - z) = -(y - z) by ring, abs_neg] at this)
      rw [show 2 * x - (x + √2) = x - √2 by ring, show 2 * x - x = x by ring] at h2
      have a := (hb (x + √2)).2
      have b := (hb (x - √2)).1
      have : f' x * √2 ≤ √2 * √2 := by nlinarith
      exact le_of_mul_le_mul_right this r0
    rw [abs_le]
    refine ⟨?_, one f f' hd hb hl⟩
    have := one (fun y => -f y) (fun y => -f' y) (fun y => (hd y).neg)
      (fun y => ⟨by linarith [(hb y).2], by linarith [(hb y).1]⟩)
      (fun y z => by rw [neg_sub_neg, abs_sub_comm]; exact hl y z)
    linarith
  · obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun s => max 0 (√2 - |s|) := ⟨_, rfl⟩
    have uc : Continuous u := by rw [hu]; fun_prop
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => 0 + ∫ s in (0 : ℝ)..t, u s := ⟨_, rfl⟩
    have hd : ∀ t, HasDerivAt f (u t) t := fun t => by rw [hf]; exact ride u uc 0 t
    have mono : Monotone f := by
      refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
      rw [(hd t).deriv, hu]; exact le_max_left (0 : ℝ) _
    have hI : ∫ s in (0 : ℝ)..√2, u s = 1 := by
      have : ∫ s in (0 : ℝ)..√2, u s = ∫ s in (0 : ℝ)..√2, (√2 - s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le r0.le] at hs
        simp only [hu]
        rw [abs_of_nonneg hs.1, max_eq_right (by linarith [hs.2])]
      rw [this, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
      simp [r2]
      norm_num
    have odd : ∀ t, f (-t) = -f t := by
      intro t
      have h := intervalIntegral.integral_comp_neg u (a := 0) (b := t)
      have e : (fun x => u (-x)) = u := by funext x; simp [hu]
      rw [e, neg_zero] at h
      simp only [hf, zero_add]
      rw [h, intervalIntegral.integral_symm]
    have top : ∀ t, √2 ≤ t → f t = 1 := by
      intro t ht
      have : ∫ s in (√2)..t, u s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro s hs
          rw [uIcc_of_le ht] at hs
          simp only [hu]
          rw [abs_of_nonneg (le_trans r0.le hs.1), max_eq_left (by linarith [hs.1])]
      simp only [hf, zero_add]
      rw [← intervalIntegral.integral_add_adjacent_intervals (uc.intervalIntegrable 0 (√2))
        (uc.intervalIntegrable (√2) t), hI, this, add_zero]
    have le1 : ∀ t, f t ≤ 1 := by
      intro t
      have := mono (le_max_left t (√2))
      rwa [top _ (le_max_right _ _)] at this
    refine ⟨f, u, hd, fun t => ⟨?_, le1 t⟩, fun x y => ?_, ?_⟩
    · have := le1 (-t)
      rw [odd] at this
      linarith
    · simp only [hu]
      rw [max_comm 0, max_comm 0 (√2 - |y|)]
      refine le_trans (abs_max_sub_max_le_abs (√2 - |x|) (√2 - |y|) (0 : ℝ)) ?_
      rw [show √2 - |x| - (√2 - |y|) = |y| - |x| by ring, abs_sub_comm x y]
      exact abs_abs_sub_abs_le_abs_sub _ _
    · simp [hu]

/-- `speed-at-the-start`: the ride begins at the time `0`. -/
theorem speed_at_the_start :
    (∀ f f' : ℝ → ℝ, (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x) →
      (∀ x ∈ Ici (0 : ℝ), f x ∈ Icc (-1 : ℝ) 1) →
      (∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), |f' x - f' y| ≤ |x - y|) →
      ∀ x ∈ Ici (0 : ℝ), |f' x| ≤ 2) ∧
    (∃ f f' : ℝ → ℝ, (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x) ∧
      (∀ x ∈ Ici (0 : ℝ), f x ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), |f' x - f' y| ≤ |x - y|) ∧ f' 0 = 2) := by
  constructor
  · intro f f' hd hb hl x hx
    have one : ∀ f f' : ℝ → ℝ, (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' x) (Ici 0) x) →
        (∀ x ∈ Ici (0 : ℝ), f x ∈ Icc (-1 : ℝ) 1) →
        (∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), |f' x - f' y| ≤ |x - y|) → f' x ≤ 2 := by
      intro f f' hd hb hl
      have h1 := forward f f' x 2 (by norm_num) (Ici 0)
        (fun y hy => le_trans (show (0 : ℝ) ≤ x from hx) hy.1) hd hl
      have a := (hb (x + 2) (show (0 : ℝ) ≤ x + 2 by have : (0 : ℝ) ≤ x := hx; linarith)).2
      have b := (hb x hx).1
      linarith
    rw [abs_le]
    refine ⟨?_, one f f' hd hb hl⟩
    have := one (fun y => -f y) (fun y => -f' y) (fun y hy => (hd y hy).neg)
      (fun y hy => ⟨by linarith [(hb y hy).2], by linarith [(hb y hy).1]⟩)
      (fun y hy z hz => by rw [neg_sub_neg, abs_sub_comm]; exact hl y hy z hz)
    linarith
  · obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun s => max 0 (2 - s) := ⟨_, rfl⟩
    have uc : Continuous u := by rw [hu]; fun_prop
    obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => -1 + ∫ s in (0 : ℝ)..t, u s := ⟨_, rfl⟩
    have hd : ∀ t, HasDerivAt f (u t) t := fun t => by rw [hf]; exact ride u uc (-1) t
    have mono : Monotone f := by
      refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
      rw [(hd t).deriv, hu]; exact le_max_left (0 : ℝ) _
    have f0 : f 0 = -1 := by simp [hf]
    have hI : ∫ s in (0 : ℝ)..2, u s = 2 := by
      have : ∫ s in (0 : ℝ)..2, u s = ∫ s in (0 : ℝ)..2, (2 - s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
        simp only [hu]
        rw [max_eq_right (by linarith [hs.2])]
      rw [this, intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
      norm_num
    have top : ∀ t, 2 ≤ t → f t = 1 := by
      intro t ht
      have : ∫ s in (2 : ℝ)..t, u s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro s hs
          rw [uIcc_of_le ht] at hs
          simp only [hu]
          rw [max_eq_left (by linarith [hs.1])]
      simp only [hf]
      rw [← intervalIntegral.integral_add_adjacent_intervals (uc.intervalIntegrable 0 2)
        (uc.intervalIntegrable 2 t), hI, this]
      norm_num
    refine ⟨f, u, fun x _ => (hd x).hasDerivWithinAt, fun t ht => ⟨?_, ?_⟩,
      fun x _ y _ => ?_, by simp [hu]⟩
    · rw [← f0]; exact mono ht
    · have := mono (le_max_left t 2)
      rwa [top _ (le_max_right _ _)] at this
    · simp only [hu]
      rw [max_comm 0, max_comm 0 (2 - y)]
      refine le_trans (abs_max_sub_max_le_abs (2 - x) (2 - y) (0 : ℝ)) ?_
      rw [show 2 - x - (2 - y) = y - x by ring, abs_sub_comm]

/-- `train`: somewhere the second derivative is at least `4` in size. -/
theorem train (f f' f'' : ℝ → ℝ)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x)
    (f0 : f 0 = 0) (f1 : f 1 = 1) (d0 : f' 0 = 0) (d1 : f' 1 = 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, 4 ≤ |f'' t| := by
  by_contra hc
  push Not at hc
  have at_int : ∀ (g g' : ℝ → ℝ), (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' x) (Icc 0 1) x) →
      ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := fun g g' h x hx =>
    (h x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have c1 : ContinuousOn f (Icc 0 1) := fun x hx => (h1 x hx).continuousWithinAt
  have c2 : ContinuousOn f' (Icc 0 1) := fun x hx => (h2 x hx).continuousWithinAt
  have bd : ∀ x ∈ Ioo (0 : ℝ) 1, -4 < f'' x ∧ f'' x < 4 := fun x hx =>
    abs_lt.1 (hc x (Ioo_subset_Icc_self hx))
  -- the speed is below `4 t` and below `4 (1 - t)`
  have A : StrictAntiOn (fun x : ℝ => f' x - 4 * x) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (c2.sub (by fun_prop)) fun x hx => ?_
    rw [interior_Icc] at hx
    have : HasDerivAt (fun x : ℝ => f' x - 4 * x) (f'' x - 4) x := by
      exact ((at_int f' f'' h2 x hx).sub ((hasDerivAt_id x).const_mul 4)).congr_deriv (by ring)
    rw [this.deriv]; linarith [(bd x hx).2]
  have B : StrictMonoOn (fun x : ℝ => f' x + 4 * x) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (c2.add (by fun_prop)) fun x hx => ?_
    rw [interior_Icc] at hx
    have : HasDerivAt (fun x : ℝ => f' x + 4 * x) (f'' x + 4) x := by
      exact ((at_int f' f'' h2 x hx).add ((hasDerivAt_id x).const_mul 4)).congr_deriv (by ring)
    rw [this.deriv]; linarith [(bd x hx).1]
  have sA : ∀ x ∈ Ioo (0 : ℝ) 1, f' x < 4 * x := by
    intro x hx
    have := A (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hx) hx.1
    simp only [d0] at this
    linarith
  have sB : ∀ x ∈ Ioo (0 : ℝ) 1, f' x < 4 * (1 - x) := by
    intro x hx
    have := B (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2
    simp only [d1] at this
    linarith
  have half1 : f (1 / 2) < 1 / 2 := by
    have sub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
    have M : StrictMonoOn (fun x : ℝ => 2 * x ^ 2 - f x) (Icc 0 (1 / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (ContinuousOn.sub (by fun_prop : ContinuousOn (fun x : ℝ => 2 * x ^ 2) _) (c1.mono sub)) fun x hx => ?_
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
      have : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - f x) (4 * x - f' x) x := by
        exact (((hasDerivAt_pow 2 x).const_mul 2).sub (at_int f f' h1 x hx')).congr_deriv
          (by push_cast; ring)
      rw [this.deriv]; linarith [sA x hx']
    have := M (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
      (by norm_num : (0 : ℝ) < 1 / 2)
    simp only [f0] at this
    norm_num at this ⊢
    linarith
  have half2 : 1 / 2 < f (1 / 2) := by
    have sub : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
    have M : StrictAntiOn (fun x : ℝ => f x + 2 * (1 - x) ^ 2) (Icc (1 / 2) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (ContinuousOn.add (c1.mono sub) (by fun_prop : ContinuousOn (fun x : ℝ => 2 * (1 - x) ^ 2) _)) fun x hx => ?_
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hx.1, hx.2⟩
      have : HasDerivAt (fun x : ℝ => f x + 2 * (1 - x) ^ 2) (f' x - 4 * (1 - x)) x := by
        exact ((at_int f f' h1 x hx').add
          ((((hasDerivAt_id x).const_sub 1).pow 2).const_mul 2)).congr_deriv
          (by simp only [id]; push_cast; ring)
      rw [this.deriv]; linarith [sB x hx']
    have := M (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
      (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [f1] at this
    norm_num at this ⊢
    linarith
  linarith

/-- `real-zeros`: the derivative of a split real polynomial splits. -/
theorem real_zeros (p : ℝ[X]) (hn : 2 ≤ p.natDegree) (hs : p.Splits) : p.derivative.Splits := by
  rw [splits_iff_card_roots]
  have h1 := Polynomial.card_roots_le_derivative p
  rw [splits_iff_card_roots.1 hs] at h1
  have h2 := Polynomial.card_roots' p.derivative
  have h3 := Polynomial.natDegree_derivative_le p
  omega

/-- `inside`: the theorem of Gauss and Lucas. -/
theorem inside (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (z : ℂ) (hz : p.derivative.IsRoot z) :
    z ∈ convexHull ℝ {w : ℂ | p.IsRoot w} := by
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  have hd : p.derivative ≠ 0 := by
    intro h
    have := derivative_eq_zero.1 h
    omega
  have h0 : 0 < p.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  have mem : z ∈ p.derivative.rootSet ℂ := by
    rw [mem_rootSet]; exact ⟨hd, by simpa using hz⟩
  have := Polynomial.rootSet_derivative_subset_convexHull_rootSet h0 mem
  have e : p.rootSet ℂ = {w : ℂ | p.IsRoot w} := by
    ext w
    rw [mem_rootSet]
    simp [hp]
  rwa [e] at this

end Arche.Lessons.Claims.Deriv2
