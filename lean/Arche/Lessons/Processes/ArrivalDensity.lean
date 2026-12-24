import Arche.Lessons.Processes.Poisson
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The joint density of the arrival times `S₁, …, Sₙ` and the probability of `N_t = n`: the first step
of the proof by uniform points.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Arche.Lessons.Processes.ArrivalDensity
open Shared Poisson
noncomputable section

variable {r : ℝ≥0} {n : ℕ} {t : ℝ}

/-! A volume -/

/-- `Dₙ = {0 < s₁ < ⋯ < sₙ ≤ t}`. -/
def ordered (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := {s | StrictMono s ∧ ∀ i, s i ∈ Ioc 0 t}

/-- The arrival times `S₁, …, Sₙ`. -/
def times (n : ℕ) (x : ℕ → ℝ) (i : Fin n) : ℝ := arrival x (i + 1)

/-- The matrix of the map from the waiting times to the arrival times. -/
def triangle (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if j ≤ i then 1 else 0

/-- `sᵢ = r₁ + ⋯ + rᵢ`. -/
def sums (v : Fin n → ℝ) : Fin n → ℝ := (triangle n).mulVecLin v

lemma sums_apply (v : Fin n → ℝ) (i : Fin n) : sums v i = ∑ j ∈ Finset.Iic i, v j := by
  simp [sums, triangle, Matrix.mulVec, dotProduct, Finset.sum_ite, Finset.filter_ge_eq_Iic]

lemma sums_eq (x : ℕ → ℝ) : sums (fun i : Fin n => x i) = times n x := by
  funext i
  rw [sums_apply, times, arrival]
  refine Finset.sum_bij (fun j _ => (j : ℕ)) (fun j hj => ?_) (fun a _ b _ h => Fin.ext h)
    (fun j hj => ?_) fun _ _ => rfl
  · have := Fin.le_def.mp (Finset.mem_Iic.mp hj); simp; omega
  · have := Finset.mem_range.mp hj
    exact ⟨⟨j, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr (by simp; omega)), rfl⟩

/-- The map has the determinant `1`, so it preserves the volume. -/
lemma sums_volume : MeasurePreserving (sums : (Fin n → ℝ) → Fin n → ℝ) := by
  have d : (triangle n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [triangle]
    · intro i j hij; simpa [triangle] using hij
  refine ⟨(LinearMap.continuous_of_finiteDimensional (triangle n).mulVecLin).measurable, ?_⟩
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := triangle n) (by rw [d]; exact one_ne_zero)
  rw [d] at this
  exact (by simpa using this : Measure.map (triangle n).mulVecLin volume = volume)

/-- For ordered positive `sᵢ` the differences `rᵢ` are positive. -/
lemma pos_of_ordered {v : Fin n → ℝ} (h : sums v ∈ ordered n t) (i : Fin n) : 0 < v i := by
  have e : sums v i = v i + ∑ j ∈ Finset.Iio i, v j := by
    rw [sums_apply, ← Finset.insert_Iio, Finset.sum_insert (by simp)]
  rcases Nat.eq_zero_or_pos i with z | z
  · have : Finset.Iio i = ∅ := by
      ext j; simp [Fin.le_def, z]
    rw [this, Finset.sum_empty, add_zero] at e
    exact e ▸ (h.2 i).1
  · let j : Fin n := ⟨i - 1, by omega⟩
    have : Finset.Iio i = Finset.Iic j := by
      ext l; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, j]; omega
    rw [this, ← sums_apply] at e
    have := h.1 (show j < i from Fin.lt_def.mpr (by simp only [j]; omega))
    linarith

lemma sum_le_of_ordered {v : Fin n → ℝ} (ht : 0 ≤ t) (h : sums v ∈ ordered n t) : ∑ i, v i ≤ t := by
  cases n with
  | zero => simpa using ht
  | succ n =>
    have := (h.2 (Fin.last n)).2
    rwa [sums_apply, show Finset.Iic (Fin.last n) = Finset.univ by ext; simp [Fin.le_last]] at this

/-- An integral of a product over all coordinates is the product of the integrals. -/
lemma lintegral_product (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ v : Fin n → ℝ, ∏ i, f i (v i) = ∏ i, ∫⁻ y, f i y := by
  induction n with
  | zero => rw [volume_pi, Measure.pi_of_empty]; simp
  | succ n ih =>
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have m : Measurable fun z : Fin n → ℝ => ∏ j, f j.succ (z j) :=
      Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
    have := e.lintegral_comp (f := fun z : ℝ × (Fin n → ℝ) => f 0 z.1 * ∏ j, f j.succ (z.2 j))
      (((hf 0).comp measurable_fst).mul (m.comp measurable_snd))
    rw [Fin.prod_univ_succ, ← ih _ fun j => hf _, ← lintegral_prod_mul (hf 0).aemeasurable
      m.aemeasurable]
    refine Eq.trans (lintegral_congr fun v => ?_) this
    rw [Fin.prod_univ_succ]; rfl

/-- The density of `(T₁, …, Tₙ)` is the product of the densities. -/
lemma density (hr : 0 < r) : Measure.pi (fun _ : Fin n => expMeasure r) =
    volume.withDensity fun v => ∏ i, exponentialPDF r (v i) := by
  have := prob_exp hr
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have := lintegral_product (n := n) (fun i => (s i).indicator (exponentialPDF r))
    fun i => (measurable_expPDF r).indicator (hs i)
  have e (i : Fin n) : expMeasure r (s i) = ∫⁻ y, (s i).indicator (exponentialPDF r) y := by
    rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]; rfl
  simp only [e]
  rw [← this]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ univ.pi s
  · rw [indicator_of_mem hv]
    exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hv i trivial) _).symm
  · rw [indicator_of_notMem hv]
    obtain ⟨i, hi⟩ : ∃ i, v i ∉ s i := by simpa [Set.mem_pi] using hv
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm

/-- `Tₙ₊₁` and the first `n` waiting times. -/
lemma prefix_law (hr : 0 < r) (n : ℕ) :
    (seqLaw r).map (fun x => (x n, fun i : Fin n => x i)) =
      (expMeasure r).prod (Measure.pi fun _ : Fin n => expMeasure r) := by
  have := prob_exp hr
  have a := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => expMeasure r)
    (f := fun i : Fin (n + 1) => (i : ℕ)) Fin.val_injective
  rw [show Measure.infinitePi (fun _ : Fin (n + 1) => expMeasure r) = Measure.pi _ from
    Measure.infinitePi_eq_pi _] at a
  have b := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => expMeasure r) (Fin.last n)
  rw [← b.map_eq, ← a, Measure.map_map b.measurable
    (measurable_pi_iff.mpr fun i => measurable_pi_apply _)]
  congr 1
  funext x
  refine Prod.ext (by simp [MeasurableEquiv.piFinSuccAbove]) ?_
  funext i
  simp [MeasurableEquiv.piFinSuccAbove, Fin.init]

/-- **Step 1.** For measurable `A ⊆ Dₙ` the probability of `N_t = n` and `(S₁, …, Sₙ) ∈ A` is
`e^{-rt} rⁿ vol(A)`. -/
theorem volume_formula (hr : 0 < r) (ht : 0 ≤ t) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (sub : A ⊆ ordered n t) : seqLaw r {x | count x t = n ∧ times n x ∈ A} =
      ENNReal.ofReal (Real.exp (-(r * t)) * r ^ n) * volume A := by
  have := prob_exp hr
  have ms := (sums_volume (n := n)).measurable
  have mV : Measurable fun v : Fin n → ℝ => ∑ i, v i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  -- `N_t = n` means that also `Tₙ₊₁ > t - Sₙ`
  let E : Set (ℝ × (Fin n → ℝ)) := {z | sums z.2 ∈ A ∧ t - ∑ i, z.2 i < z.1}
  have mE : MeasurableSet E := ((ms.comp measurable_snd) hA).inter
    (measurableSet_lt ((mV.comp measurable_snd).const_sub t) measurable_fst)
  have e : {x | count x t = n ∧ times n x ∈ A} =ᵐ[seqLaw r]
      (fun x : ℕ → ℝ => (x n, fun i : Fin n => x i)) ⁻¹' E := by
    filter_upwards [good_seq hr] with x h
    change count x t = n ∧ times n x ∈ A ↔ sums (fun i : Fin n => x i) ∈ A ∧ _
    have s : ∑ i : Fin n, x i = arrival x n := by rw [arrival, Finset.sum_range]
    rw [sums_eq, count_eq h ht, arrival_succ, s]
    constructor
    · rintro ⟨⟨_, b⟩, c⟩; exact ⟨c, by linarith⟩
    · rintro ⟨c, b⟩
      have := sum_le_of_ordered (v := fun i : Fin n => x i) ht (sums_eq x ▸ sub c)
      exact ⟨⟨s ▸ this, by linarith⟩, c⟩
  have mp : Measurable fun x : ℕ → ℝ => (x n, fun i : Fin n => x i) :=
    (measurable_pi_apply n).prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
  have mD : Measurable fun v : Fin n → ℝ => ∏ i, exponentialPDF r (v i) :=
    Finset.measurable_prod _ fun i _ => (measurable_expPDF r).comp (measurable_pi_apply i)
  rw [measure_congr e, ← Measure.map_apply mp mE, prefix_law hr, Measure.prod_apply_symm mE,
    density hr, lintegral_withDensity_eq_lintegral_mul _ mD (measurable_measure_prodMk_right mE)]
  -- the product of the densities is constant
  have const (v : Fin n → ℝ) : ((fun v : Fin n → ℝ => ∏ i, exponentialPDF r (v i)) * fun v =>
      expMeasure r ((fun a => (a, v)) ⁻¹' E)) v =
        (sums ⁻¹' A).indicator (fun _ => ENNReal.ofReal (Real.exp (-(r * t)) * r ^ n)) v := by
    rw [Pi.mul_apply]
    by_cases hv : sums v ∈ A
    · have o := sub hv
      have : (fun a => (a, v)) ⁻¹' E = Ioi (t - ∑ i, v i) := by ext a; simp [E, hv]
      rw [indicator_of_mem (show v ∈ sums ⁻¹' A from hv), this,
        exp_tail hr (sub_nonneg.mpr (sum_le_of_ordered ht o)),
        Finset.prod_congr rfl fun i _ => exponentialPDF_of_nonneg (pos_of_ordered o i).le,
        ← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by positivity),
        Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 1
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← Real.exp_add, mul_comm]
      congr 2
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    · have : (fun a => (a, v)) ⁻¹' E = ∅ := by ext a; simp [E, hv]
      rw [indicator_of_notMem (show v ∉ sums ⁻¹' A from hv), this, measure_empty, mul_zero]
  rw [lintegral_congr const, lintegral_indicator_const (ms hA), sums_volume.measure_preimage
    hA.nullMeasurableSet]

end
end Arche.Lessons.Processes.ArrivalDensity
