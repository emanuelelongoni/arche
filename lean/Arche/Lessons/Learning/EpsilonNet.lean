import Arche.Lessons.Learning.SharedB
import Arche.Lessons.Learning.Growth
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.UniformOn

/-! A small random sample meets all large sets of a class of finite dimension:
`prob.learning.epsilon-net`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped Classical
namespace Arche.Lessons.Learning.EpsilonNet
open Shatter SharedB

/-- The event `E`: some `A` in the class with `μ(A) ≥ ε` contains none of the points. -/
def Miss {X : Type*} [MeasurableSpace X] (μ : Measure X) (C : Set (Set X)) (ε : ℝ) {m : ℕ}
    (x : Fin m → X) : Prop := ∃ A ∈ C, ε ≤ μ.real A ∧ ∀ i, x i ∉ A

/-- The event `E'`: some `A` in the class contains no point of the first sample and at least
`ε m / 2` points of the second. -/
def Miss' {X : Type*} (C : Set (Set X)) (ε : ℝ) {m : ℕ} (p : (Fin m → X) × (Fin m → X)) : Prop :=
  ∃ A ∈ C, (∀ i, p.1 i ∉ A) ∧ ε * m / 2 ≤ hits p.2 A

section
variable {X : Type*} {m : ℕ}

/-- Step 2 for one set. Each pair that meets `A` has to be in one of its two orders. -/
lemma one_set (ε : ℝ) (p : (Fin m → X) × (Fin m → X)) (A : Set X) :
    (#{σ : Fin m → Bool | (∀ i, (exchange σ p).1 i ∉ A) ∧ ε * m / 2 ≤ hits (exchange σ p).2 A} : ℝ)
      / 2 ^ m ≤ 2 ^ (-(ε * m / 2)) := by
  let I : Finset (Fin m) := {i | p.1 i ∈ A ∨ p.2 i ∈ A}
  by_cases ex : ∃ σ : Fin m → Bool, (∀ i, (exchange σ p).1 i ∉ A) ∧
      ε * m / 2 ≤ hits (exchange σ p).2 A
  swap
  · push Not at ex
    rw [filter_eq_empty_iff.2 fun σ _ h => absurd h.2 (not_le.2 (ex σ h.1))]
    simp only [card_empty, Nat.cast_zero, zero_div]
    positivity
  obtain ⟨τ, -, hτ⟩ := ex
  -- the set `I` is large
  have large : ε * m / 2 ≤ #I := by
    refine hτ.trans (Nat.cast_le.2 (card_le_card fun i hi => ?_))
    have hi := (mem_filter.1 hi).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    cases h : τ i <;> simp only [exchange, h] at hi
    · exact Or.inr (by simpa using hi)
    · exact Or.inl (by simpa using hi)
  -- the order of each pair in `I` is prescribed
  have sub : ({σ : Fin m → Bool | (∀ i, (exchange σ p).1 i ∉ A) ∧
      ε * m / 2 ≤ hits (exchange σ p).2 A} : Finset _) ⊆
      Fintype.piFinset fun i => if i ∈ I then {decide (p.1 i ∈ A)} else univ := by
    intro σ hσ
    have h := (mem_filter.1 hσ).2.1
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases hi : i ∈ I
    · have hI := (mem_filter.1 hi).2
      have := h i
      rw [ite_eq_left hi, mem_singleton]
      cases e : σ i <;> simp only [exchange, e] at this
      · simp at this; simp [this]
      · simp at this; simp [hI.resolve_right this]
    · simp [hi]
  have count : #(Fintype.piFinset fun i => if i ∈ I then {decide (p.1 i ∈ A)} else univ) * 2 ^ #I =
      2 ^ m := by
    have two : (2 : ℕ) ^ #I = ∏ i, if i ∈ I then 2 else 1 := by simp [Finset.prod_ite_mem]
    rw [Fintype.card_piFinset, two, ← prod_mul_distrib]
    rw [prod_congr rfl (g := fun _ => 2) fun i _ => by by_cases h : i ∈ I <;> simp [h]]
    simp
  have hs : (#{σ : Fin m → Bool | (∀ i, (exchange σ p).1 i ∉ A) ∧
      ε * m / 2 ≤ hits (exchange σ p).2 A} : ℝ) * 2 ^ #I ≤ 2 ^ m := by
    rw [← Nat.cast_ofNat (R := ℝ), ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← count]
    exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (card_le_card sub))
  calc _ ≤ ((2 : ℝ) ^ #I)⁻¹ := by
        rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        exact hs
    _ = 2 ^ (-(#I : ℝ)) := by rw [rpow_neg two_pos.le, rpow_natCast]
    _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg large)

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma measurable_none {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {x : Fin m → X | ∀ i, x i ∉ A} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have h : MeasurableSet ((fun f : Fin m → X => f i) ⁻¹' Aᶜ) := measurable_pi_apply i hA.compl
  exact h

omit [IsProbabilityMeasure μ] in
lemma measurable_miss {C : Set (Set X)} (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A)
    (ε : ℝ) : MeasurableSet {x : Fin m → X | Miss μ C ε x} := by
  have : {x : Fin m → X | Miss μ C ε x} = ⋃ A ∈ C, {x | ε ≤ μ.real A ∧ ∀ i, x i ∉ A} := by
    ext x; simp only [Miss, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [this]
  exact MeasurableSet.biUnion hc fun A hA => (MeasurableSet.const _).inter (measurable_none (hm A hA))

lemma measurable_miss' {C : Set (Set X)} (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A)
    (ε : ℝ) : MeasurableSet {p : (Fin m → X) × (Fin m → X) | Miss' C ε p} := by
  have : {p : (Fin m → X) × (Fin m → X) | Miss' C ε p} =
      ⋃ A ∈ C, {p | (∀ i, p.1 i ∉ A) ∧ ε * m / 2 ≤ hits p.2 A} := by
    ext x; simp only [Miss', Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [this]
  exact MeasurableSet.biUnion hc fun A hA => (measurable_fst (measurable_none (hm A hA))).inter
    (measurableSet_le measurable_const ((measurable_hits (hm A hA)).comp measurable_snd))

/-- Step 1. The second sample hits a large set often. -/
lemma second {C : Set (Set X)} (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A)
    (ε : ℝ) (hε : 0 < ε) (h8 : 8 / ε ≤ m) :
    (sample μ m).real {x | Miss μ C ε x} ≤ 2 * (two μ m).real {p | Miss' C ε p} := by
  have h8' : 8 ≤ m * ε := (div_le_iff₀ hε).1 h8
  have hp : (0 : ℝ) < m := by
    by_contra h
    nlinarith
  refine second_sample μ (measurable_miss μ hc hm ε) (measurable_miss' hc hm ε) fun x hx => ?_
  obtain ⟨A, hA, hμ, hx⟩ := hx
  have pos : 0 < μ.real A := hε.trans_le hμ
  have big : 8 ≤ m * μ.real A := h8'.trans (by gcongr)
  have ch : (sample μ m).real {y | m * μ.real A / 2 ≤ |hits y A - m * μ.real A|} ≤ 1 / 2 := by
    refine (chebyshev_hits μ (hm A hA) (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hp pos, mul_pos (mul_pos hp pos) pos]
  have ms : MeasurableSet {y : Fin m → X | m * μ.real A / 2 ≤ |hits y A - m * μ.real A|} :=
    measurableSet_le measurable_const ((measurable_hits (hm A hA)).sub_const _).norm
  have co := measureReal_compl (μ := sample μ m) ms
  rw [probReal_univ] at co
  have half : 1 / 2 ≤
      (sample μ m).real {y : Fin m → X | m * μ.real A / 2 ≤ |hits y A - m * μ.real A|}ᶜ := by
    rw [co]; linarith
  refine half.trans (measureReal_mono fun y hy => ?_)
  have hy : |hits y A - m * μ.real A| < m * μ.real A / 2 := not_le.1 hy
  refine ⟨A, hA, hx, ?_⟩
  have := (abs_lt.1 hy).1
  have : ε * m ≤ m * μ.real A := by rw [mul_comm]; gcongr
  change ε * m / 2 ≤ hits y A
  linarith

/-- Part (a). Steps 2 and 3: the mean over all exchanges. -/
theorem part_a {C : Set (Set X)} (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A)
    (ε : ℝ) (hε : 0 < ε) (h8 : 8 / ε ≤ m) :
    (sample μ m).real {x | Miss μ C ε x} ≤ 2 * growth C (2 * m) * 2 ^ (-(ε * m / 2)) := by
  have h : (two μ m).real {p | Miss' C ε p} ≤ growth C (2 * m) * 2 ^ (-(ε * m / 2)) := by
    refine real_le_of_exchange μ (measurable_miss' hc hm ε) _ fun p => ?_
    refine union_growth C p (fun A σ => (∀ i, (exchange σ p).1 i ∉ A) ∧
      ε * m / 2 ≤ hits (exchange σ p).2 A) ?_ _ (by positivity)
      fun A _ => by convert one_set ε p A
    intro A B h1 h2 σ h
    have e1 (i) : (exchange σ p).1 i ∈ A ↔ (exchange σ p).1 i ∈ B := by
      unfold exchange; dsimp only; split_ifs
      exacts [h2 i, h1 i]
    have e2 (i) : (exchange σ p).2 i ∈ A ↔ (exchange σ p).2 i ∈ B := by
      unfold exchange; dsimp only; split_ifs
      exacts [h1 i, h2 i]
    simpa only [hits, e1, e2] using h
  linarith [second μ hc hm ε hε h8]
end

/-! ### The numerical estimate -/

lemma log_two_gt : (0.69 : ℝ) < log 2 := by linarith [log_two_gt_d9]

/-- `13 u ≥ 16 e log₂ u` for `u ≥ 13`. -/
lemma linear_log (u : ℝ) (hu : 13 ≤ u) : 16 * exp 1 * logb 2 u ≤ 13 * u := by
  have l2 := log_two_gt
  have he := exp_one_lt_d9
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => 13 * x - 16 * exp 1 * logb 2 x)
      (13 - 16 * exp 1 / (x * log 2)) x := by
    have h := ((hasDerivAt_id' x).const_mul 13).sub
      (((hasDerivAt_log hx.ne').div_const (log 2)).const_mul (16 * exp 1))
    exact HasDerivAt.congr_deriv (f := fun x => 13 * x - 16 * exp 1 * logb 2 x) h (by field_simp)
  have mono : MonotoneOn (fun x => 13 * x - 16 * exp 1 * logb 2 x) (Set.Ici 13) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    all_goals
      rw [interior_Ici] at hx
      have hx : (13 : ℝ) < x := hx
    · exact (hd x (by linarith)).differentiableAt.differentiableWithinAt
    · rw [(hd x (by linarith)).deriv]
      have : 16 * exp 1 / (x * log 2) < 5 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
  have at13 : 16 * exp 1 * logb 2 13 < 161 := by
    have : logb 2 13 ≤ 211 / 57 := by
      have h : logb 2 ((13 : ℝ) ^ 57) ≤ logb 2 ((2 : ℝ) ^ 211) :=
        logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num)
      rw [logb_pow, logb_pow, logb_self_eq_one one_lt_two] at h
      push_cast at h
      linarith
    nlinarith [exp_pos 1]
  have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  dsimp only at this
  linarith

/-- The second condition of part (b) gives `ε m / 4 ≥ d log₂ (2 e m / d)`. -/
lemma sample_size (ε : ℝ) (hε : 0 < ε) (h1 : ε < 1) (d : ℝ) (hd : 1 ≤ d) (m : ℝ)
    (hm : 8 * d / ε * logb 2 (13 / ε) ≤ m) :
    d * logb 2 (2 * exp 1 * m / d) ≤ ε * m / 4 := by
  have l2 := log_two_gt
  have hd0 : 0 < d := by linarith
  set u := 13 / ε with hu
  have u13 : 13 < u := by rw [hu, lt_div_iff₀ hε]; linarith
  have L : 3 < logb 2 u := by
    rw [lt_logb_iff_rpow_lt one_lt_two (by linarith)]
    norm_num; linarith
  have L0 : 0 < logb 2 u := by linarith
  set m₀ := 8 * d / ε * logb 2 u with hm₀
  have six : 6 * d / ε < m₀ := by
    have : 6 * d / ε = 8 * d / ε * (3 / 4) := by ring
    rw [this, hm₀]
    gcongr; linarith
  have six0 : 0 < 6 * d / ε := by positivity
  have hd' (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => ε * x / 4 - d * logb 2 (2 * exp 1 * x / d))
      (ε / 4 - d / (x * log 2)) x := by
    have h0 : 2 * exp 1 * x / d ≠ 0 := by positivity
    have h := (((hasDerivAt_id' x).const_mul ε).div_const 4).sub
      (((((hasDerivAt_id' x).const_mul (2 * exp 1)).div_const d).log h0 |>.div_const
        (log 2)).const_mul d)
    exact HasDerivAt.congr_deriv (f := fun x => ε * x / 4 - d * logb 2 (2 * exp 1 * x / d)) h
      (by field_simp)
  have mono : MonotoneOn (fun x => ε * x / 4 - d * logb 2 (2 * exp 1 * x / d)) (Set.Ici m₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd' x (by linarith [Set.mem_Ici.1 hx])).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    all_goals
      rw [interior_Ici] at hx
      have hx : m₀ < x := hx
    · exact (hd' x (by linarith)).differentiableAt.differentiableWithinAt
    · rw [(hd' x (by linarith)).deriv]
      have x0 : 0 < x := by linarith
      have : 6 * d < x * ε := (div_lt_iff₀ hε).1 (six.trans hx)
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have start : 0 ≤ ε * m₀ / 4 - d * logb 2 (2 * exp 1 * m₀ / d) := by
    have e1 : ε * m₀ / 4 = d * (2 * logb 2 u) := by rw [hm₀]; field_simp; ring
    have e2 : 2 * exp 1 * m₀ / d = 16 * exp 1 * logb 2 u / ε := by rw [hm₀]; field_simp; ring
    have key : logb 2 (16 * exp 1 * logb 2 u / ε) ≤ 2 * logb 2 u := by
      rw [← Nat.cast_ofNat (n := 2), ← logb_pow]
      refine logb_le_logb_of_le (by norm_num)
        (div_pos (mul_pos (by positivity) L0) hε) ?_
      have := linear_log u u13.le
      rw [div_le_iff₀ hε]
      have e : u ^ 2 * ε = 13 * u := by rw [hu]; field_simp
      rw [e]; exact this
    rw [e1, e2, ← mul_sub]
    exact mul_nonneg hd0.le (by linarith)
  have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hm) hm
  dsimp only at this
  linarith

/-- Part (b). -/
theorem part_b {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ}
    {C : Set (Set X)} (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A)
    (ε δ : ℝ) (hε : 0 < ε) (h1 : ε < 1) (hδ : 0 < δ) (d : ℕ) (hC : DimEq C d) (hd : 1 ≤ d)
    (m1 : 4 / ε * logb 2 (2 / δ) ≤ m) (m2 : 8 * d / ε * logb 2 (13 / ε) ≤ m) :
    (sample μ m).real {x | Miss μ C ε x} ≤ δ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have L : 3 < logb 2 (13 / ε) := by
    rw [lt_logb_iff_rpow_lt one_lt_two (by positivity), lt_div_iff₀ hε]
    norm_num; linarith
  have h24 : 24 * d / ε ≤ m := by
    refine le_trans ?_ m2
    rw [show 24 * (d : ℝ) / ε = 8 * d / ε * 3 by ring]
    gcongr
  have h24' : 24 * d ≤ m * ε := (div_le_iff₀ hε).1 h24
  have h8 : 8 / ε ≤ m := by rw [div_le_iff₀ hε]; linarith
  have m0 : (0 : ℝ) < m := by by_contra h; nlinarith
  have h2 : d ≤ 2 * m := by
    have : (d : ℝ) ≤ 2 * m := by nlinarith
    exact_mod_cast this
  have g := Growth.growth_le_pow hC.2 hd h2
  rw [show exp 1 * ((2 * m : ℕ) : ℝ) / d = 2 * exp 1 * m / d by push_cast; ring] at g
  have first : (2 : ℝ) ^ (-(ε * m / 4)) ≤ δ / 2 := by
    rw [rpow_neg two_pos.le, ← inv_div 2 δ]
    refine inv_anti₀ (by positivity) ?_
    rw [← logb_le_iff_le_rpow one_lt_two (by positivity)]
    have : 4 / ε * logb 2 (2 / δ) = 4 * logb 2 (2 / δ) / ε := by ring
    rw [this, div_le_iff₀ hε] at m1
    linarith
  have snd : (2 * exp 1 * m / d) ^ d ≤ (2 : ℝ) ^ (ε * m / 4) := by
    rw [← logb_le_iff_le_rpow one_lt_two (by positivity), logb_pow]
    exact sample_size ε hε h1 d hd' m m2
  calc _ ≤ 2 * growth C (2 * m) * (2 : ℝ) ^ (-(ε * m / 2)) := part_a μ hc hm ε hε h8
    _ ≤ 2 * (2 : ℝ) ^ (ε * m / 4) * (2 : ℝ) ^ (-(ε * m / 2)) := by
        gcongr; exact g.trans snd
    _ = 2 * (2 : ℝ) ^ (-(ε * m / 4)) := by
        rw [mul_assoc, ← rpow_add two_pos]; congr 2; ring
    _ ≤ δ := by linarith

/-- The last paragraph of the statement: a finite set with the uniform distribution. -/
theorem finite_net {X : Type*} [Finite X] (C : Set (Set X)) (d : ℕ) (hC : DimEq C d) (hd : 1 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (h1 : ε < 1) :
    ∃ N : Finset X, #N ≤ ⌈8 * d / ε * logb 2 (13 / ε)⌉₊ ∧
      ∀ A ∈ C, ε * Nat.card X ≤ A.ncard → ∃ y ∈ N, y ∈ A := by
  have := Fintype.ofFinite X
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  obtain ⟨S, -, hS⟩ := hC.1
  obtain ⟨s, -⟩ := card_pos.1 (by omega : 0 < #S)
  have ne : Nonempty X := ⟨s⟩
  let μ : Measure X := uniformOn Set.univ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have value (A : Set X) : μ.real A = A.ncard / Nat.card X := by
    have := uniformOn_univ (Ω := X) (s := A)
    rw [measureReal_def, this, ENNReal.toReal_div, Measure.count_apply_finite _ A.toFinite,
      Set.ncard_eq_toFinset_card _ A.toFinite]
    simp
  set m := ⌈8 * d / ε * logb 2 (13 / ε)⌉₊
  have hm : 8 * d / ε * logb 2 (13 / ε) ≤ m := Nat.le_ceil _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have L : 3 < logb 2 (13 / ε) := by
    rw [lt_logb_iff_rpow_lt one_lt_two (by positivity), lt_div_iff₀ hε]
    norm_num; linarith
  have h := part_b μ (m := m) C.to_countable (fun _ _ => trivial) ε (1 / 2) hε h1
    (by norm_num) d hC hd (by
      refine le_trans ?_ hm
      have : logb 2 (2 / (1 / 2)) = 2 := by
        rw [show (2 : ℝ) / (1 / 2) = 2 ^ (2 : ℝ) by norm_num, logb_rpow two_pos (by norm_num)]
      rw [this, div_mul_eq_mul_div, div_mul_eq_mul_div]
      have : 8 ≤ 8 * d * logb 2 (13 / ε) := by nlinarith
      gcongr <;> linarith) hm
  have ex : ∃ x : Fin m → X, ¬ Miss μ C ε x := by
    by_contra! all
    rw [show {x : Fin m → X | Miss μ C ε x} = Set.univ from Set.eq_univ_of_forall all,
      probReal_univ] at h
    norm_num at h
  obtain ⟨x, hx⟩ := ex
  refine ⟨univ.image x, card_image_le.trans (by simp), fun A hA hs => ?_⟩
  by_contra! no
  refine hx ⟨A, hA, ?_, fun i => no _ (mem_image_of_mem x (mem_univ i))⟩
  rw [value, le_div_iff₀ (by exact_mod_cast Nat.card_pos)]
  exact hs

/-- `prob.learning.epsilon-net.proof`. Parts (a) and (b) for a nonempty countable class of measurable
sets in any probability space, and the last paragraph on finite sets. -/
theorem epsilon_net :
    (∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (C : Set (Set X)),
      C.Nonempty → C.Countable → (∀ A ∈ C, MeasurableSet A) →
      ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ m : ℕ,
      MeasurableSet {x : Fin m → X | Miss μ C ε x} ∧
      (8 / ε ≤ m → (sample μ m).real {x | Miss μ C ε x} ≤
        2 * growth C (2 * m) * 2 ^ (-(ε * m / 2))) ∧
      ∀ d : ℕ, DimEq C d → 1 ≤ d → 4 / ε * logb 2 (2 / δ) ≤ m →
        8 * d / ε * logb 2 (13 / ε) ≤ m → (sample μ m).real {x | Miss μ C ε x} ≤ δ) ∧
    ∀ (X : Type*) [Finite X] (C : Set (Set X)) (d : ℕ), DimEq C d → 1 ≤ d →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : Finset X, #N ≤ ⌈8 * d / ε * logb 2 (13 / ε)⌉₊ ∧
        ∀ A ∈ C, ε * Nat.card X ≤ A.ncard → ∃ y ∈ N, y ∈ A :=
  ⟨fun _ _ μ _ _ _ hc hm ε δ hε h1 hδ _ _ => ⟨measurable_miss μ hc hm ε, part_a μ hc hm ε hε,
    fun d hC hd => part_b μ hc hm ε δ hε h1 hδ d hC hd⟩, fun _ _ => finite_net⟩

/-- Both parts for independent random points on any probability space. -/
theorem points {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ] {C : Set (Set X)}
    (hc : C.Countable) (hm : ∀ A ∈ C, MeasurableSet A) (ε : ℝ) {m : ℕ} (x : Fin m → Ω → X)
    (hx : ∀ i, Measurable (x i)) (ind : iIndepFun x P) (hμ : ∀ i, P.map (x i) = μ) :
    P.real {ω | Miss μ C ε fun i => x i ω} = (sample μ m).real {x | Miss μ C ε x} :=
  transfer μ P x hx ind hμ (measurable_miss μ hc hm ε)

end Arche.Lessons.Learning.EpsilonNet
