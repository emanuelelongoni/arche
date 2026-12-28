import Mathlib

/-!
Goemans–Williamson. Formalised: part (a), with the existence of the largest value `W*` by
compactness; the inequality of step 3; and the deduction of (b) and (c) from the probability of a
separation (step 2), for any probability distribution of `r` with that property. Not formalised:
step 2 itself, that a uniformly distributed unit vector separates two unit vectors with the
probability `θ/π`. So (b) and (c) are not certified. Signs are booleans; the pairs `i < j` are a
finset of pairs.
-/

namespace Arche.Lessons.Complexity.GoemansWilliamson

open Real

/-- The numbers at `θ₀ = 2.331`: `0.72469 < sin θ₀ < 0.72470` and `cos θ₀ > -0.68908`,
from the alternating partial sums of the Taylor series. -/
lemma sin_lower : (0.72469 : ℝ) < sin 2.331 := by
  have := Real.sum_lt_sin_of_pos (x := 2.331) (by norm_num) (n := 8) (by decide) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

lemma sin_upper : sin 2.331 < (0.72470 : ℝ) := by
  have := Real.sin_lt_sum_of_pos (x := 2.331) (by norm_num) (n := 7) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

lemma cos_lower : (-0.68908 : ℝ) < cos 2.331 := by
  have := Real.sum_lt_cos (x := 2.331) (by norm_num) (n := 8) (by decide) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith


lemma concave_cos : ConcaveOn ℝ (Set.Icc 0 (π / 2)) cos := by
  have h := (strictConcaveOn_sin_Icc.concaveOn).translate_right (π / 2)
  have e : (sin ∘ fun z => π / 2 + z) = cos := by
    funext z; simp only [Function.comp, add_comm (π / 2) z, sin_add_pi_div_two]
  rw [e] at h
  refine h.subset (fun x hx => ?_) (convex_Icc _ _)
  simp only [Set.mem_preimage, Set.mem_Icc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2, pi_pos]

lemma convex_cos : ConvexOn ℝ (Set.Icc (π / 2) π) cos := by
  have h := (strictConcaveOn_sin_Icc.concaveOn.neg).translate_right (-(π / 2))
  have e : ((-sin) ∘ fun z => -(π / 2) + z) = cos := by
    funext z
    simp only [Function.comp, Pi.neg_apply, neg_add_eq_sub, sin_sub_pi_div_two, neg_neg]
  rw [e] at h
  refine h.subset (fun x hx => ?_) (convex_Icc _ _)
  simp only [Set.mem_preimage, Set.mem_Icc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2, pi_pos]

/-- Step 3. For `0 ≤ θ ≤ π`, `θ/π ≥ 0.878 (1 - cos θ)/2`. On `[0, π/2]` the function `1 - cos`
is convex and lies below its chord `2θ/π`; on `[π/2, π]` it is concave and lies below its tangent
at `θ₀ = 2.331`, which is below `0.7247 θ`; and `0.878 · 0.7247/2 < 0.31815 < 1/π`. -/
lemma angle_vs_cos (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0.878 * ((1 - cos θ) / 2) ≤ θ / π := by
  have pipos := pi_pos
  rcases le_total θ (π / 2) with h | h
  · -- the chord
    set b := 2 * θ / π
    have hb0 : 0 ≤ b := by positivity
    have hb1 : b ≤ 1 := by rw [div_le_one pipos]; linarith
    have := concave_cos.2 (show (0 : ℝ) ∈ Set.Icc 0 (π / 2) by constructor <;> linarith)
      (show π / 2 ∈ Set.Icc 0 (π / 2) by constructor <;> linarith) (show 0 ≤ 1 - b by linarith) hb0
      (by ring)
    simp only [smul_eq_mul, cos_zero, cos_pi_div_two, mul_zero, add_zero, mul_one, zero_add] at this
    have hθ : b * (π / 2) = θ := by simp only [b]; field_simp
    rw [hθ] at this
    have c1 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
    have : (1 - cos θ) / 2 ≤ θ / π := by
      have : θ / π = b / 2 := by simp only [b]; ring
      rw [this]; linarith
    nlinarith
  · -- the tangent at `θ₀ = 2.331`
    have hθ0 : (2.331 : ℝ) ∈ Set.Icc (π / 2) π := by
      constructor <;> linarith [pi_lt_d2, pi_gt_three]
    have tangent : cos 2.331 - sin 2.331 * (θ - 2.331) ≤ cos θ := by
      have hd := hasDerivAt_cos (2.331 : ℝ)
      rcases lt_trichotomy θ 2.331 with hl | he | hg
      · have := convex_cos.slope_le_of_hasDerivAt ⟨h, hπ⟩ hθ0 hl hd
        rw [slope_def_field, div_le_iff₀ (by linarith)] at this
        nlinarith
      · rw [he]; simp
      · have := convex_cos.le_slope_of_hasDerivAt hθ0 ⟨h, hπ⟩ hg hd
        rw [slope_def_field, le_div_iff₀ (by linarith)] at this
        nlinarith
    have s1 := sin_lower
    have s2 := sin_upper
    have c0 := cos_lower
    -- the bracket `1 - cos θ₀ - θ₀ sin θ₀` is negative, so `1 - cos θ ≤ 0.7247 θ`
    have lin : 1 - cos θ ≤ 0.7247 * θ := by nlinarith
    have e : 0.3182 * θ ≤ θ / π := by rw [le_div_iff₀ pipos]; nlinarith [pi_lt_d4]
    have f : (0.878 : ℝ) * ((1 - cos θ) / 2) ≤ 0.878 * (0.7247 * θ / 2) := by linarith
    linarith


/-! ### Cuts and vectors -/

open Finset MeasureTheory InnerProductGeometry

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (w : Fin n → Fin n → ℝ)

/-- The pairs `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

/-- The weight of the cut `ε`. -/
def cutw (ε : Fin n → Bool) : ℝ := ∑ p ∈ pairs n, if ε p.1 ≠ ε p.2 then w p.1 p.2 else 0

/-- The largest weight of a cut. -/
noncomputable def M : ℝ := univ.sup' univ_nonempty (cutw w)

/-- `W(v_1, …, v_n)`. -/
noncomputable def W (v : Fin n → E n) : ℝ := ∑ p ∈ pairs n, w p.1 p.2 * ((1 - inner ℝ (v p.1) (v p.2)) / 2)

/-- Tuples of unit vectors. -/
def Units (n : ℕ) : Set (Fin n → E n) := {v | ∀ i, ‖v i‖ = 1}

/-- `W` has a largest value on the tuples of unit vectors (for `n ≥ 1`), since it is continuous
and the tuples of unit vectors form a compact set. -/
lemma exists_max (hn : 1 ≤ n) : ∃ v ∈ Units n, ∀ u ∈ Units n, W w u ≤ W w v := by
  have hc : IsCompact (Units n) := by
    have : Units n = Set.pi Set.univ (fun _ => Metric.sphere (0 : E n) 1) := by
      ext v; simp [Units]
    rw [this]; exact isCompact_univ_pi (fun _ => isCompact_sphere _ _)
  have hne : (Units n).Nonempty :=
    ⟨fun _ => EuclideanSpace.single ⟨0, hn⟩ 1, fun _ => by simp⟩
  have hW : Continuous (W w) := by
    unfold W
    fun_prop
  obtain ⟨v, hv, hmax⟩ := hc.exists_isMaxOn hne hW.continuousOn
  exact ⟨v, hv, fun u hu => hmax hu⟩

/-- Step 1. A cut is a tuple of unit vectors `v_i = ε_i e`, with `W = ` the weight of the cut. -/
lemma cut_as_vectors (hn : 1 ≤ n) (ε : Fin n → Bool) : ∃ v ∈ Units n, W w v = cutw w ε := by
  let e : E n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let s : Fin n → ℝ := fun i => if ε i then 1 else -1
  refine ⟨fun i => s i • e, fun i => ?_, ?_⟩
  · rw [norm_smul, he]; simp only [s]; split_ifs <;> simp
  · unfold W cutw
    refine sum_congr rfl (fun p _ => ?_)
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he]
    simp only [s, conj_trivial]
    by_cases h1 : ε p.1 <;> by_cases h2 : ε p.2 <;> simp [h1, h2]

/-- Part (a): `M ≤ W*`, where `W*` is the value at a maximising tuple. -/
lemma part_a (hn : 1 ≤ n) : ∃ v ∈ Units n, (∀ u ∈ Units n, W w u ≤ W w v) ∧ M w ≤ W w v := by
  obtain ⟨v, hv, hmax⟩ := exists_max w hn
  refine ⟨v, hv, hmax, ?_⟩
  obtain ⟨ε, -, hε⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin n → Bool)) (cutw w)
  obtain ⟨u, hu, hW⟩ := cut_as_vectors w hn ε
  rw [M, hε, ← hW]; exact hmax u hu

/-! ### From the probability of a separation to (b) and (c) -/

/-- The signs given by the vector `r`. -/
noncomputable def sgn (v : Fin n → E n) (r : E n) : Fin n → Bool := fun i => decide (0 ≤ inner ℝ r (v i))

/-- The vectors `r` that separate `a` and `b`. -/
def sep (a b : E n) : Set (E n) := {r | decide (0 ≤ inner ℝ r a) ≠ decide (0 ≤ inner ℝ r b)}

lemma sep_measurable (a b : E n) : MeasurableSet (sep a b) := by
  have h : ∀ c : E n, MeasurableSet {r : E n | 0 ≤ inner ℝ r c} := fun c =>
    (isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  have : sep a b = ({r | 0 ≤ inner ℝ r a} \ {r | 0 ≤ inner ℝ r b}) ∪
      ({r | 0 ≤ inner ℝ r b} \ {r | 0 ≤ inner ℝ r a}) := by
    ext r; simp only [sep, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, ne_eq, decide_eq_decide]
    tauto
  rw [this]; exact ((h a).diff (h b)).union ((h b).diff (h a))

/-- Step 4: if each pair is separated with the probability `θ/π`, the mean weight of the cut is
at least `0.878 W`. The weight of the cut is a sum over the pairs, and means can be added. -/
lemma cut_point (v : Fin n → E n) (r : E n) :
    cutw w (sgn v r) = ∑ p ∈ pairs n, w p.1 p.2 * (sep (v p.1) (v p.2)).indicator 1 r := by
  unfold cutw
  refine sum_congr rfl (fun p _ => ?_)
  by_cases h : r ∈ sep (v p.1) (v p.2)
  · rw [Set.indicator_of_mem h]; simp only [sep, Set.mem_ofPred_eq] at h; simp [sgn, h]
  · rw [Set.indicator_of_notMem h]; simp only [sep, Set.mem_ofPred_eq, not_not] at h; simp [sgn, h]

lemma integrable_cut (v : Fin n → E n) (μ : Measure (E n)) [IsProbabilityMeasure μ] :
    Integrable (fun r => cutw w (sgn v r)) μ := by
  simp_rw [cut_point]
  have hi : ∀ p ∈ pairs n, Integrable (fun r => w p.1 p.2 * (sep (v p.1) (v p.2)).indicator 1 r) μ :=
    fun p _ => ((integrable_const (1 : ℝ)).indicator (sep_measurable _ _)).const_mul _
  exact integrable_finsetSum _ hi

lemma mean_from_separation (hw : ∀ i j, 0 ≤ w i j) (v : Fin n → E n) (hv : v ∈ Units n)
    (μ : Measure (E n)) [IsProbabilityMeasure μ]
    (hsep : ∀ i j, μ.real (sep (v i) (v j)) = angle (v i) (v j) / π) :
    0.878 * W w v ≤ ∫ r, cutw w (sgn v r) ∂μ := by
  simp_rw [cut_point]
  have hi : ∀ p ∈ pairs n, Integrable (fun r => w p.1 p.2 * (sep (v p.1) (v p.2)).indicator 1 r) μ :=
    fun p _ => ((integrable_const (1 : ℝ)).indicator (sep_measurable _ _)).const_mul _
  rw [integral_finsetSum (pairs n) hi]
  simp_rw [integral_const_mul, integral_indicator_one (sep_measurable _ _), hsep]
  unfold W; rw [mul_sum]
  refine sum_le_sum (fun p _ => ?_)
  have hc : inner ℝ (v p.1) (v p.2) = cos (angle (v p.1) (v p.2)) := by
    rw [cos_angle, hv p.1, hv p.2]; simp
  rw [hc]
  have := angle_vs_cos _ (angle_nonneg (v p.1) (v p.2)) (angle_le_pi (v p.1) (v p.2))
  have := hw p.1 p.2
  nlinarith

/-- Step 5: the mean weight is at most the largest weight `M`. -/
lemma mean_le_M (v : Fin n → E n) (μ : Measure (E n)) [IsProbabilityMeasure μ] :
    ∫ r, cutw w (sgn v r) ∂μ ≤ M w := by
  have : ∀ r, cutw w (sgn v r) ≤ M w := fun r => le_sup' (cutw w) (mem_univ _)
  calc ∫ r, cutw w (sgn v r) ∂μ ≤ ∫ _r, M w ∂μ := integral_mono (integrable_cut w v μ)
        (integrable_const _) this
    _ = M w := by simp

/-- logic.complexity.goemans-williamson.proof, without step 2. Part (a), the inequality of
step 3, and (b), (c) for every probability distribution of `r` under which each pair is
separated with the probability `θ/π`. The atom is not certified: step 2 is missing. -/
theorem partial_certificate (hw : ∀ i j, 0 ≤ w i j) (hn : 1 ≤ n) :
    (∃ v ∈ Units n, (∀ u ∈ Units n, W w u ≤ W w v) ∧ M w ≤ W w v) ∧
    (∀ θ, 0 ≤ θ → θ ≤ π → 0.878 * ((1 - cos θ) / 2) ≤ θ / π) ∧
    ∀ (μ : Measure (E n)) [IsProbabilityMeasure μ],
      (∀ v ∈ Units n, ∀ i j, μ.real (sep (v i) (v j)) = angle (v i) (v j) / π) →
      (∀ v ∈ Units n, 0.878 * W w v ≤ ∫ r, cutw w (sgn v r) ∂μ) ∧
      ∃ v ∈ Units n, (∀ u ∈ Units n, W w u ≤ W w v) ∧ 0.878 * W w v ≤ M w ∧ M w ≤ W w v := by
  refine ⟨part_a w hn, angle_vs_cos, fun μ _ hsep => ⟨fun v hv => mean_from_separation w hw v hv μ (hsep v hv), ?_⟩⟩
  obtain ⟨v, hv, hmax, hM⟩ := part_a w hn
  exact ⟨v, hv, hmax, (mean_from_separation w hw v hv μ (hsep v hv)).trans (mean_le_M w v μ), hM⟩

end Arche.Lessons.Complexity.GoemansWilliamson
