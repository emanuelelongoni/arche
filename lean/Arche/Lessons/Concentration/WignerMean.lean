import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Arche.Lessons.Concentration.WignerWalks

/-!
The means of products of independent random variables, one factor for each step of a walk. The
index set `E` is the set of edges, and `e t` is the edge of the step `t`.
-/

namespace Arche.Lessons.Concentration.WignerMean

set_option linter.unusedSectionVars false

open Finset MeasureTheory ProbabilityTheory WignerWalks

/-- The inequality between the two means bounds a product by the powers of its factors. -/
theorem prod_le {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∏ i, |x i| ≤ (∑ i, |x i| ^ Fintype.card ι) / Fintype.card ι := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have := Real.geom_mean_le_arith_mean_weighted univ (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (fun i => |x i| ^ Fintype.card ι) (fun _ _ => by positivity) (by simp)
    (fun _ _ => by positivity)
  rw [← mul_sum, inv_mul_eq_div] at this
  refine le_trans (le_of_eq (prod_congr rfl fun i _ => ?_)) this
  exact (Real.pow_rpow_inv_natCast (abs_nonneg _) Fintype.card_ne_zero).symm

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq E]

/-- The hypotheses of Wigner's theorem for a family of random variables: independent, mean `0`,
variance `1`, and for each `k` a common bound for the absolute moments of order `k`. -/
structure Entries (X : E → Ω → ℝ) (C : ℕ → ℝ) (μ : Measure Ω) : Prop where
  nonneg : ∀ k, 0 ≤ C k
  meas : ∀ s, Measurable (X s)
  indep : iIndepFun X μ
  mean : ∀ s, ∫ ω, X s ω ∂μ = 0
  square : ∀ s, ∫ ω, X s ω ^ 2 ∂μ = 1
  integrable : ∀ k s, Integrable (fun ω => |X s ω| ^ k) μ
  bound : ∀ k s, ∫ ω, |X s ω| ^ k ∂μ ≤ C k

variable {X : E → Ω → ℝ} {C : ℕ → ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The product along a walk. -/
def term (X : E → Ω → ℝ) (e : ι → E) (ω : Ω) : ℝ := ∏ t, X (e t) ω

theorem term_measurable (h : Entries X C μ) (e : ι → E) : Measurable (term X e) :=
  Finset.measurable_fun_prod _ fun t _ => h.meas (e t)

theorem term_sum (e : ι → E) (f : κ → E) (ω : Ω) :
    term X (Sum.elim e f) ω = term X e ω * term X f ω := by
  simp [term, Fintype.prod_sum_type]

theorem major_integrable (h : Entries X C μ) (e : ι → E) :
    Integrable (fun ω => (∑ t, |X (e t) ω| ^ Fintype.card ι) / Fintype.card ι) μ :=
  (integrable_finsetSum _ fun t _ => h.integrable _ (e t)).div_const _

theorem term_integrable [Nonempty ι] (h : Entries X C μ) (e : ι → E) :
    Integrable (term X e) μ := by
  refine (major_integrable h e).mono' (term_measurable h e).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, term, abs_prod]
  exact prod_le _

/-- Hölder's bound for the mean of a product of `k` entries, equal or not. -/
theorem term_bound [Nonempty ι] (h : Entries X C μ) (e : ι → E) :
    |∫ ω, term X e ω ∂μ| ≤ C (Fintype.card ι) := by
  calc |∫ ω, term X e ω ∂μ| ≤ ∫ ω, |term X e ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (∑ t, |X (e t) ω| ^ Fintype.card ι) / Fintype.card ι ∂μ := by
      refine integral_mono (term_integrable h e).abs (major_integrable h e) fun ω => ?_
      change |∏ t, X (e t) ω| ≤ _
      rw [abs_prod]
      exact prod_le _
    _ = (∑ t, ∫ ω, |X (e t) ω| ^ Fintype.card ι ∂μ) / Fintype.card ι := by
      rw [integral_div, integral_finsetSum _ fun t _ => h.integrable _ (e t)]
    _ ≤ (∑ _t : ι, C (Fintype.card ι)) / Fintype.card ι := by
      gcongr with t; exact h.bound _ _
    _ = C (Fintype.card ι) := by
      rw [sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- By independence the mean of the product is a product over the edges. -/
theorem factor (h : Entries X C μ) (e : ι → E) (A : Finset E) (hA : ∀ t, e t ∈ A) :
    ∫ ω, term X e ω ∂μ = ∏ s ∈ A, ∫ ω, X s ω ^ uses e s ∂μ := by
  have h1 (ω) : term X e ω = ∏ s : A, X s ω ^ uses e s := by
    rw [prod_coe_sort A fun s => X s ω ^ uses e s, term,
      ← prod_fiberwise_of_maps_to (s := univ) (t := A) (g := e) fun t _ => hA t]
    refine prod_congr rfl fun s _ => ?_
    rw [uses, ← prod_const]
    refine prod_congr rfl fun t ht => ?_
    rw [(mem_filter.mp ht).2]
  simp_rw [h1]
  have hi : iIndepFun (fun s : A => X s) μ := h.indep.precomp Subtype.val_injective
  rw [hi.integral_fun_prod_comp
    (f := fun (s : A) (x : ℝ) => x ^ uses e s) (fun s => (h.meas s).aemeasurable)
    (fun s => (measurable_id.pow_const _).aestronglyMeasurable)]
  exact prod_coe_sort A fun s => ∫ ω, X s ω ^ uses e s ∂μ

/-- An edge that is used exactly once makes the mean `0`. -/
theorem once (h : Entries X C μ) (e : ι → E) (s : E) (hs : uses e s = 1) :
    ∫ ω, term X e ω ∂μ = 0 := by
  have hmem : s ∈ univ.image e := by
    obtain ⟨t, ht⟩ := card_pos.mp (by rw [uses] at hs; omega : 0 < #{t | e t = s})
    exact mem_image.mpr ⟨t, mem_univ t, (mem_filter.mp ht).2⟩
  rw [factor h e (univ.image e) fun t => mem_image_of_mem _ (mem_univ t)]
  refine prod_eq_zero hmem ?_
  simpa [hs] using h.mean s

/-- If each edge is used exactly twice, the mean is `1`. -/
theorem twice (h : Entries X C μ) (e : ι → E) (he : ∀ t, uses e (e t) = 2) :
    ∫ ω, term X e ω ∂μ = 1 := by
  rw [factor h e (univ.image e) fun t => mem_image_of_mem _ (mem_univ t)]
  refine prod_eq_one fun s hs => ?_
  obtain ⟨t, -, rfl⟩ := mem_image.mp hs
  rw [he t]; exact h.square _

/-- Two walks without a common edge have the covariance `0`. -/
theorem apart (h : Entries X C μ) (e : ι → E) (f : κ → E) (hd : ∀ t t', e t ≠ f t') :
    ∫ ω, term X e ω * term X f ω ∂μ = (∫ ω, term X e ω ∂μ) * ∫ ω, term X f ω ∂μ := by
  simp_rw [← term_sum]
  set A := univ.image e ∪ univ.image f
  have he (t) : e t ∈ A := mem_union_left _ (mem_image_of_mem _ (mem_univ t))
  have hf (t) : f t ∈ A := mem_union_right _ (mem_image_of_mem _ (mem_univ t))
  rw [factor h (Sum.elim e f) A (by rintro (t | t); exacts [he t, hf t]), factor h e A he,
    factor h f A hf, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  rw [uses_sum]
  have : uses e s = 0 ∨ uses f s = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ := card_pos.mp (Nat.pos_of_ne_zero hcon.1)
    obtain ⟨t', ht'⟩ := card_pos.mp (Nat.pos_of_ne_zero hcon.2)
    exact hd t t' ((mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm)
  rcases this with h0 | h0 <;> simp [h0]

/-- The covariance is also `0` if some edge is used only once in both walks together. -/
theorem lonely (h : Entries X C μ) (e : ι → E) (f : κ → E) (s : E)
    (hs : uses (Sum.elim e f) s = 1) :
    ∫ ω, term X e ω * term X f ω ∂μ = (∫ ω, term X e ω ∂μ) * ∫ ω, term X f ω ∂μ := by
  have h1 := once h (Sum.elim e f) s hs
  simp_rw [term_sum] at h1
  rw [h1]
  rw [uses_sum] at hs
  rcases (by omega : uses e s = 1 ∨ uses f s = 1) with h2 | h2
  · rw [once h e s h2, zero_mul]
  · rw [once h f s h2, mul_zero]

end Arche.Lessons.Concentration.WignerMean
