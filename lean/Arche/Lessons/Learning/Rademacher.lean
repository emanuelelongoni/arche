import Arche.Lessons.Learning.SharedB
import Arche.Lessons.Learning.McDiarmid
import Arche.Lessons.Learning.Contraction

/-! Generalisation measured by random signs: `prob.learning.rademacher`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
namespace Arche.Lessons.Learning.Rademacher
open SharedB Contraction

variable {X : Type*} {n : ℕ}

/-- The set of the vectors `(f(x_1), …, f(x_n))`. -/
def vectors (F : Set (X → ℝ)) (x : Fin n → X) : Set (Fin n → ℝ) := (fun f i => f (x i)) '' F

/-- The number `R_n`, the expectation of the Rademacher average of `F(x)`. -/
def Rn [MeasurableSpace X] (μ : Measure X) (F : Set (X → ℝ)) (n : ℕ) : ℝ :=
  ∫ x : Fin n → X, Contraction.average (vectors F x) ∂sample μ n

/-- The gap `Φ(x)`. -/
def gap [MeasurableSpace X] (μ : Measure X) (F : Set (X → ℝ)) (x : Fin n → X) : ℝ :=
  ⨆ f : F, (∫ y, (f : X → ℝ) y ∂μ - 1 / n * ∑ i, (f : X → ℝ) (x i))

/-- The greatest difference of the means in two samples. -/
def diff (F : Set (X → ℝ)) (p : (Fin n → X) × (Fin n → X)) : ℝ :=
  ⨆ f : F, 1 / (n : ℝ) * ∑ i, ((f : X → ℝ) (p.2 i) - (f : X → ℝ) (p.1 i))

/-- The supremum for one choice of signs. -/
def signed (F : Set (X → ℝ)) (s : Fin n → Bool) (x : Fin n → X) : ℝ :=
  ⨆ f : F, 1 / (n : ℝ) * ∑ i, sign (s i) * (f : X → ℝ) (x i)

/-! ### Suprema of bounded numbers -/

lemma sup_abs {ι : Type*} [Nonempty ι] (u : ι → ℝ) (B : ℝ) (h : ∀ i, |u i| ≤ B) :
    |⨆ i, u i| ≤ B := by
  have bd : BddAbove (Set.range u) := ⟨B, by rintro _ ⟨i, rfl⟩; exact (abs_le.1 (h i)).2⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨j⟩
  exact abs_le.2 ⟨(abs_le.1 (h j)).1.trans (le_ciSup bd j), ciSup_le fun i => (abs_le.1 (h i)).2⟩

lemma le_sup {ι : Type*} (u : ι → ℝ) (B : ℝ) (h : ∀ i, |u i| ≤ B) (i : ι) : u i ≤ ⨆ i, u i :=
  le_ciSup ⟨B, by rintro _ ⟨i, rfl⟩; exact (abs_le.1 (h i)).2⟩ i

lemma integral_preserving {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y}
    {ν' : Measure Z} {g : Y → Z} (h : MeasurePreserving g ν ν') {φ : Z → ℝ} (hφ : Measurable φ) :
    ∫ y, φ (g y) ∂ν = ∫ z, φ z ∂ν' := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hφ.aestronglyMeasurable]

/-- A mean of `n` numbers in `[-1,1]` lies in `[-1,1]`. -/
lemma mean_abs (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) : |1 / (n : ℝ) * ∑ i, a i| ≤ 1 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, ← div_eq_inv_mul, abs_div, abs_of_pos hp, div_le_one hp]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ha i).trans (by simp))

lemma average_vectors (F : Set (X → ℝ)) (x : Fin n → X) :
    Contraction.average (vectors F x) = mean fun s => signed F s x := by
  unfold Contraction.average
  congr 1
  funext s
  exact ((Set.imageFactorization_surjective (f := fun (f : X → ℝ) i => f (x i)) (s := F)).iSup_comp
    (g := fun a : ↥(vectors F x) => 1 / (n : ℝ) * ∑ i, sign (s i) * (a : Fin n → ℝ) i)).symm

section
variable {F : Set (X → ℝ)} (hv : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n)
include hv hn

lemma signed_term (s : Fin n → Bool) (x : Fin n → X) (f : F) :
    |1 / (n : ℝ) * ∑ i, sign (s i) * (f : X → ℝ) (x i)| ≤ 1 :=
  mean_abs hn _ fun i => by
    have := hv f f.2 (x i)
    rw [abs_mul, abs_sign, one_mul]
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩

lemma diff_term (p : (Fin n → X) × (Fin n → X)) (f : F) :
    |1 / (n : ℝ) * ∑ i, ((f : X → ℝ) (p.2 i) - (f : X → ℝ) (p.1 i))| ≤ 1 :=
  mean_abs hn _ fun i => by
    have h1 := hv f f.2 (p.1 i)
    have h2 := hv f f.2 (p.2 i)
    exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

/-- An exchange puts signs into the differences, and the supremum of a sum is at most the sum of
the suprema. -/
lemma diff_exchange (hne : F.Nonempty) (p : (Fin n → X) × (Fin n → X)) (s : Fin n → Bool) :
    diff F (exchange (fun i => !s i) p) ≤ signed F s p.2 + signed F (fun i => !s i) p.1 := by
  have := hne.to_subtype
  refine ciSup_le fun f => ?_
  have e : 1 / (n : ℝ) * ∑ i, ((f : X → ℝ) ((exchange (fun i => !s i) p).2 i) -
      (f : X → ℝ) ((exchange (fun i => !s i) p).1 i)) =
      1 / (n : ℝ) * ∑ i, sign (s i) * (f : X → ℝ) (p.2 i) +
        1 / (n : ℝ) * ∑ i, sign (!s i) * (f : X → ℝ) (p.1 i) := by
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    cases h : s i <;> simp [exchange, sign, h] <;> ring
  rw [e]
  exact add_le_add (le_sup _ 1 (signed_term hv hn s p.2) f)
    (le_sup _ 1 (signed_term hv hn (fun i => !s i) p.1) f)

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

omit hn in
lemma integral_mem {f : X → ℝ} (hf : f ∈ F) (hm : Measurable f) :
    Integrable f μ ∧ 0 ≤ ∫ y, f y ∂μ ∧ ∫ y, f y ∂μ ≤ 1 := by
  have i : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (hv f hf y).1]; exact (hv f hf y).2)
  refine ⟨i, integral_nonneg fun y => (hv f hf y).1, ?_⟩
  exact (integral_mono i (integrable_const 1) fun y => (hv f hf y).2).trans (by simp)

lemma gap_term (hm : ∀ f ∈ F, Measurable f) (x : Fin n → X) (f : F) :
    |∫ y, (f : X → ℝ) y ∂μ - 1 / n * ∑ i, (f : X → ℝ) (x i)| ≤ 1 := by
  have h := (integral_mem hv μ f.2 (hm f f.2)).2
  have h1 : 1 / (n : ℝ) * ∑ i, (f : X → ℝ) (x i) ≤ 1 := (abs_le.1 (mean_abs hn _ fun i => by
    have := hv f f.2 (x i)
    exact abs_le.2 ⟨by linarith [this.1], this.2⟩)).2
  have h0 : 0 ≤ 1 / (n : ℝ) * ∑ i, (f : X → ℝ) (x i) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => (hv f f.2 (x i)).1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit hv hn [IsProbabilityMeasure μ] in
lemma measurable_mean {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x : Fin n → X => 1 / (n : ℝ) * ∑ i, f (x i) :=
  (Finset.measurable_fun_sum _ fun i _ => hf.comp (measurable_pi_apply i)).const_mul _

omit hv hn [IsProbabilityMeasure μ] in
lemma measurable_gap (hc : F.Countable) (hm : ∀ f ∈ F, Measurable f) :
    Measurable (gap (n := n) μ F) := by
  have := hc.to_subtype
  exact Measurable.iSup fun f => (measurable_mean (hm f f.2)).const_sub _

omit hv hn in
lemma measurable_diff (hc : F.Countable) (hm : ∀ f ∈ F, Measurable f) :
    Measurable (diff (n := n) F) := by
  have := hc.to_subtype
  refine Measurable.iSup fun f => Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ => ?_) _
  have := hm f f.2
  fun_prop

omit hv hn in
lemma measurable_signed (hc : F.Countable) (hm : ∀ f ∈ F, Measurable f) (s : Fin n → Bool) :
    Measurable (signed F s) := by
  have := hc.to_subtype
  refine Measurable.iSup fun f => Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ => ?_) _
  have := hm f f.2
  fun_prop

/-- Step 1. The second sample. -/
lemma second (hne : F.Nonempty) (hc : F.Countable) (hm : ∀ f ∈ F, Measurable f) :
    ∫ x, gap μ F x ∂sample μ n ≤ ∫ p, diff F p ∂two μ n := by
  have := hne.to_subtype
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have mD := measurable_diff (n := n) hc hm
  have bD (p) : ‖diff (n := n) F p‖ ≤ 1 := sup_abs _ 1 (diff_term hv hn p)
  have iD : Integrable (diff F) (two μ n) :=
    Integrable.of_bound mD.aestronglyMeasurable 1 (ae_of_all _ bD)
  have iG : Integrable (gap μ F) (sample μ n) :=
    Integrable.of_bound (measurable_gap μ hc hm).aestronglyMeasurable 1
      (ae_of_all _ fun x => sup_abs _ 1 (gap_term hv hn μ hm x))
  rw [integral_prod _ iD]
  refine integral_mono iG iD.integral_prod_left fun x => ciSup_le fun f => ?_
  obtain ⟨fi, -, -⟩ := integral_mem hv μ f.2 (hm f f.2)
  have ie (i : Fin n) : Integrable (fun y : Fin n → X => (f : X → ℝ) (y i)) (sample μ n) :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable fi
  have it (i : Fin n) : Integrable (fun y : Fin n → X => (f : X → ℝ) (y i) - (f : X → ℝ) (x i))
      (sample μ n) := (ie i).sub (integrable_const _)
  have each (i : Fin n) : ∫ y, ((f : X → ℝ) (y i) - (f : X → ℝ) (x i)) ∂sample μ n =
      ∫ y, (f : X → ℝ) y ∂μ - (f : X → ℝ) (x i) := by
    rw [integral_sub (ie i) (integrable_const _)]
    have := integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) (f := (f : X → ℝ))
      (hm f f.2).aestronglyMeasurable
    rw [this]
    simp
  have eq : ∫ y, (f : X → ℝ) y ∂μ - 1 / n * ∑ i, (f : X → ℝ) (x i) =
      ∫ y, 1 / (n : ℝ) * ∑ i, ((f : X → ℝ) (y i) - (f : X → ℝ) (x i)) ∂sample μ n := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => it i]
    simp only [each, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [eq]
  refine integral_mono ((integrable_finsetSum _ fun i _ => it i).const_mul _)
    (Integrable.of_bound (mD.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun y => bD (x, y))) fun y => le_sup _ 1 (diff_term hv hn (x, y)) f

/-- Step 2, part (a). The mean over all signs. -/
theorem part_a (hne : F.Nonempty) (hc : F.Countable) (hm : ∀ f ∈ F, Measurable f) :
    ∫ x, gap μ F x ∂sample μ n ≤ 2 * Rn μ F n := by
  have := hne.to_subtype
  have mS := measurable_signed (n := n) hc hm
  have iS (s : Fin n → Bool) : Integrable (signed F s) (sample μ n) :=
    Integrable.of_bound (mS s).aestronglyMeasurable 1
      (ae_of_all _ fun x => sup_abs _ 1 (signed_term hv hn s x))
  have iD : Integrable (diff F) (two μ n) :=
    Integrable.of_bound (measurable_diff hc hm).aestronglyMeasurable 1
      (ae_of_all _ fun p => sup_abs _ 1 (diff_term hv hn p))
  have i1 (s : Fin n → Bool) : Integrable (fun p => signed F s p.1) (two μ n) :=
    (measurePreserving_fst (μ := sample μ n) (ν := sample μ n)).integrable_comp_of_integrable (iS s)
  have i2 (s : Fin n → Bool) : Integrable (fun p => signed F s p.2) (two μ n) :=
    (measurePreserving_snd (μ := sample μ n) (ν := sample μ n)).integrable_comp_of_integrable (iS s)
  have i3 (s : Fin n → Bool) :
      Integrable (fun p => signed F s p.2 + signed F (fun i => !s i) p.1) (two μ n) :=
    (i2 s).add (i1 _)
  have e1 (s : Fin n → Bool) : ∫ p, signed F s p.1 ∂two μ n = ∫ x, signed F s x ∂sample μ n := by
    exact integral_preserving (measurePreserving_fst (μ := sample μ n) (ν := sample μ n)) (mS s)
  have e2 (s : Fin n → Bool) : ∫ p, signed F s p.2 ∂two μ n = ∫ x, signed F s x ∂sample μ n := by
    exact integral_preserving (measurePreserving_snd (μ := sample μ n) (ν := sample μ n)) (mS s)
  have flip (G : (Fin n → Bool) → ℝ) :
      ∑ s : Fin n → Bool, G (fun i => !s i) = ∑ s, G s := by
    have inv : Function.Involutive fun (s : Fin n → Bool) i => !s i := fun s => by simp
    exact Equiv.sum_comp inv.toPerm G
  have eR : Rn μ F n = (∑ s : Fin n → Bool, ∫ x, signed F s x ∂sample μ n) / 2 ^ n := by
    unfold Rn
    simp only [average_vectors, mean]
    rw [integral_div, integral_finsetSum _ fun s _ => iS s]
  calc _ ≤ ∫ p, diff F p ∂two μ n := second hv hn μ hne hc hm
    _ = ∫ p, (∑ s : Fin n → Bool, diff F (exchange (fun i => !s i) p)) / 2 ^ n ∂two μ n := by
        rw [mean_exchange μ _ iD]
        exact integral_congr_ae (ae_of_all _ fun p =>
          congrArg (· / (2 : ℝ) ^ n) (flip fun s => diff F (exchange s p)).symm)
    _ ≤ ∫ p, (∑ s : Fin n → Bool, (signed F s p.2 + signed F (fun i => !s i) p.1)) / 2 ^ n
          ∂two μ n := by
        refine integral_mono ((integrable_finsetSum _ fun s _ =>
          (exchange_preserving μ _).integrable_comp_of_integrable iD).div_const _)
          ((integrable_finsetSum _ fun s _ => i3 s).div_const _) fun p => ?_
        exact div_le_div_of_nonneg_right (sum_le_sum fun s _ => diff_exchange hv hn hne p s)
          (by positivity)
    _ = 2 * Rn μ F n := by
        rw [integral_div, integral_finsetSum _ fun s _ => i3 s]
        simp only [integral_add (i2 _) (i1 _), e1, e2, sum_add_distrib]
        rw [flip fun s => ∫ x, signed F s x ∂sample μ n, eR]
        ring

/-- If one point of the sample is changed, the gap changes by at most `1/n`. -/
lemma gap_change (hne : F.Nonempty) (hm : ∀ f ∈ F, Measurable f) (i : Fin n) (x y : Fin n → X)
    (h : ∀ j, j ≠ i → x j = y j) : |gap μ F x - gap μ F y| ≤ 1 / n := by
  have := hne.to_subtype
  have one (x y : Fin n → X) (h : ∀ j, j ≠ i → x j = y j) : gap μ F x ≤ gap μ F y + 1 / n := by
    refine ciSup_le fun f => ?_
    have s : ∑ j, (f : X → ℝ) (y j) - ∑ j, (f : X → ℝ) (x j) =
        (f : X → ℝ) (y i) - (f : X → ℝ) (x i) := by
      rw [← sum_sub_distrib]
      exact sum_eq_single i (fun j _ hj => by rw [h j hj, sub_self]) (by simp)
    have b : (f : X → ℝ) (y i) - (f : X → ℝ) (x i) ≤ 1 := by
      linarith [(hv f f.2 (y i)).2, (hv f f.2 (x i)).1]
    have g := le_sup _ 1 (gap_term hv hn μ hm y) f
    have : 1 / (n : ℝ) * (∑ j, (f : X → ℝ) (y j) - ∑ j, (f : X → ℝ) (x j)) ≤ 1 / n := by
      rw [s]; exact mul_le_of_le_one_right (by positivity) b
    unfold gap
    linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [one y x fun j hj => (h j hj).symm]
  · linarith [one x y h]

/-- Step 3, part (b). Concentration of the gap. -/
theorem part_b (hne : F.Nonempty) (hc : F.Countable) (hm : ∀ f ∈ F, Measurable f)
    (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) :
    1 - δ ≤ (sample μ n).real {x | ∀ f ∈ F, ∫ y, f y ∂μ ≤
      1 / n * ∑ i, f (x i) + 2 * Rn μ F n + √(log (1 / δ) / (2 * n))} := by
  have := hne.to_subtype
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have l : 0 < log (1 / δ) := log_pos (by rwa [lt_div_iff₀ hδ, one_mul])
  set r := √(log (1 / δ) / (2 * n))
  have sq : r ^ 2 = log (1 / δ) / (2 * n) := sq_sqrt (by positivity)
  have mG := measurable_gap (n := n) μ hc hm
  have tot : ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by simp; field_simp
  have conc := McDiarmid.mcdiarmid (fun _ : Fin n => μ) (gap μ F) mG 1
    (fun x => sup_abs _ 1 (gap_term hv hn μ hm x)) (fun _ => 1 / n)
    (gap_change hv hn μ hne hm) (by rw [tot]; positivity) r (sqrt_nonneg _)
  rw [tot, show -2 * r ^ 2 / (1 / (n : ℝ)) = -log (1 / δ) by rw [sq]; field_simp, exp_neg,
    exp_log (by positivity), one_div, inv_inv] at conc
  have ms : MeasurableSet {x : Fin n → X | r ≤ gap μ F x - ∫ y, gap μ F y ∂sample μ n} :=
    measurableSet_le measurable_const (mG.sub_const _)
  have co := measureReal_compl (μ := sample μ n) ms
  rw [probReal_univ] at co
  refine le_trans (by rw [co]; linarith [conc]) (measureReal_mono
    (s₁ := {x : Fin n → X | r ≤ gap μ F x - ∫ y, gap μ F y ∂sample μ n}ᶜ) fun x hx f hf => ?_)
  have hx : gap μ F x - ∫ y, gap μ F y ∂sample μ n < r := not_le.1 hx
  have a := part_a hv hn μ hne hc hm
  have g : ∫ y, f y ∂μ - 1 / n * ∑ i, f (x i) ≤ gap μ F x :=
    le_sup _ 1 (gap_term hv hn μ hm x) ⟨f, hf⟩
  linarith
end

/-- `prob.learning.rademacher.proof`. Both parts for a nonempty countable class of measurable
functions with values in `[0,1]` on any probability space. The gap and the Rademacher average of
the values are random variables. -/
theorem rademacher [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Set (X → ℝ)) (hne : F.Nonempty) (hc : F.Countable) (hm : ∀ f ∈ F, Measurable f)
    (hv : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (gap (n := n) μ F) (sample μ n) ∧
    Integrable (fun x : Fin n → X => Contraction.average (vectors F x)) (sample μ n) ∧
    ∫ x, gap μ F x ∂sample μ n ≤ 2 * Rn μ F n ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → 1 - δ ≤ (sample μ n).real {x | ∀ f ∈ F, ∫ y, f y ∂μ ≤
      1 / n * ∑ i, f (x i) + 2 * Rn μ F n + √(log (1 / δ) / (2 * n))} := by
  have := hne.to_subtype
  refine ⟨Integrable.of_bound (measurable_gap μ hc hm).aestronglyMeasurable 1
      (ae_of_all _ fun x => sup_abs _ 1 (gap_term hv hn μ hm x)), ?_,
    part_a hv hn μ hne hc hm, part_b hv hn μ hne hc hm⟩
  simp only [average_vectors, mean]
  exact (integrable_finsetSum _ fun s _ => Integrable.of_bound
    (measurable_signed hc hm s).aestronglyMeasurable 1
    (ae_of_all _ fun x => sup_abs _ 1 (signed_term hv hn s x))).div_const _

end Arche.Lessons.Learning.Rademacher
