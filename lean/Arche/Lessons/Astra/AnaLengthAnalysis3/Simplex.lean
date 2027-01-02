import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Astra.AnaLengthAnalysis3.Simplex

open Set MeasureTheory Matrix
open scoped ENNReal

variable {n : ℕ}

/-- The part of the unit cube in which the coordinates are in increasing order. -/
def D (n : ℕ) : Set (Fin n → ℝ) := {x | x ∈ Icc 0 1 ∧ Monotone x}

private theorem measurable_D : MeasurableSet (D n) := by
  have E : D n = Icc 0 1 ∩ ⋂ i, ⋂ j, ⋂ _ : i ≤ j, {x : Fin n → ℝ | x i ≤ x j} := by
    ext x; simp [D, Monotone]
  rw [E]
  exact measurableSet_Icc.inter (.iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))

private theorem tie {i j : Fin n} (h : i ≠ j) :
    volume {x : Fin n → ℝ | x i = x j} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have proper : LinearMap.ker L ≠ ⊤ := by
    intro e
    have mem : (Pi.single i 1 : Fin n → ℝ) ∈ LinearMap.ker L := e ▸ Submodule.mem_top
    simp [L, h.symm] at mem
  exact measure_mono_null (fun x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx))
    (Measure.addHaar_submodule volume _ proper)

/-- The n! coordinate orders cover the cube, with overlaps in hyperplanes. -/
theorem ordered_volume (n : ℕ) : volume (D n) = 1 / (n.factorial : ℝ≥0∞) := by
  let R (σ : Equiv.Perm (Fin n)) := (fun x : Fin n → ℝ => x ∘ σ) ⁻¹' D n
  have cover : (⋃ σ, R σ) = Icc 0 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨σ, hσ⟩ := mem_iUnion.mp hx
      exact ⟨fun i => by simpa using hσ.1.1 (σ.symm i), fun i => by simpa using hσ.1.2 (σ.symm i)⟩
    · rintro ⟨l, r⟩
      exact mem_iUnion.mpr ⟨Tuple.sort x, ⟨fun i => l _, fun i => r _⟩, Tuple.monotone_sort x⟩
  have overlap : Pairwise (Function.onFun (AEDisjoint volume) R) := by
    intro σ τ h
    obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext h)
    refine measure_mono_null ?_ (tie hi)
    rintro x ⟨p, q⟩
    have e : x ∘ σ = x ∘ τ := (Tuple.comp_sort_eq_comp_iff_monotone.mpr p.2).trans
      (Tuple.comp_sort_eq_comp_iff_monotone.mpr q.2).symm
    exact congrFun e i
  have vol (σ : Equiv.Perm (Fin n)) : volume (R σ) = volume (D n) := by
    have mp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm
    rw [← mp.measure_preimage measurable_D.nullMeasurableSet]
    have eq : (fun x : Fin n → ℝ => x ∘ σ) = MeasurableEquiv.piCongrLeft
        (fun _ : Fin n => ℝ) σ.symm := by
      funext x i
      simpa using (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin n => ℝ) σ.symm x (σ i)).symm
    unfold R; rw [eq]
  have meas (σ : Equiv.Perm (Fin n)) : MeasurableSet (R σ) :=
    measurable_D.preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i))
  have count := measure_iUnion₀ overlap (fun σ => (meas σ).nullMeasurableSet)
  rw [cover, Real.volume_Icc_pi, tsum_fintype] at count
  rw [ENNReal.eq_div_iff (by positivity) (by finiteness)]
  simpa [vol, Fintype.card_perm] using count.symm

/-- B maps a tuple to its partial sums. -/
def B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j ≤ i then 1 else 0

private theorem det_B : (B n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [B]
  · intro i j h
    exact ite_eq_right (not_le.mpr (show i < j from h))

private theorem partial_sum (t : Fin n → ℝ) (i : Fin n) :
    (B n).mulVecLin t i = ∑ j ∈ Finset.Iic i, t j := by
  have h : Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i := by ext; simp
  simp [mulVec, dotProduct, B, ← Finset.sum_filter, h]

def weights (n : ℕ) : Set (Fin n → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

private theorem sorted_weights : (B n).mulVecLin '' weights n = D n := by
  ext x
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i j ij => ?_⟩
    · rw [partial_sum]
      exact Finset.sum_nonneg fun j _ => ht j
    · rw [partial_sum]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => ht j) ht'
    · rw [partial_sum, partial_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr ij)
        fun j _ _ => ht j
  · rintro ⟨⟨l, r⟩, m⟩
    have d : LinearMap.det (B n).mulVecLin ≠ 0 := by rw [Matrix.det_mulVecLin, det_B]; norm_num
    obtain ⟨t, ht⟩ := ((B n).mulVecLin.equivOfDetNeZero d).surjective x
    change (B n).mulVecLin t = x at ht
    have e (i : Fin n) : ∑ j ∈ Finset.Iic i, t j = x i := (partial_sum t i).symm.trans (congrFun ht i)
    refine ⟨t, ⟨fun i => ?_, ?_⟩, ht⟩
    · have h : Finset.Iic i = insert i (Finset.Iio i) := by
        ext j; simp [le_iff_eq_or_lt]
      have f := e i
      rw [h, Finset.sum_insert (by simp)] at f
      by_cases p : (Finset.Iio i).Nonempty
      · let j := (Finset.Iio i).max' p
        have ji : j < i := Finset.mem_Iio.mp (Finset.max'_mem _ p)
        have g : Finset.Iio i = Finset.Iic j := by
          ext k
          exact ⟨fun hk => Finset.mem_Iic.mpr (Finset.le_max' _ _ hk),
            fun hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt ji)⟩
        rw [g, e j] at f
        linarith [m ji.le]
      · rw [Finset.not_nonempty_iff_eq_empty.mp p, Finset.sum_empty, add_zero] at f
        exact f.symm ▸ l i
    · cases n with
      | zero => simp
      | succ k =>
        have s := e ⊤
        rw [Finset.Iic_top] at s
        exact s.trans_le (r _)

private theorem weights_volume (n : ℕ) :
    volume (weights n) = 1 / (n.factorial : ℝ≥0∞) := by
  have h := ordered_volume n
  rw [← sorted_weights, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin, det_B,
    abs_one, ENNReal.ofReal_one, one_mul] at h
  exact h

/-- The columns are the edge vectors from vertex zero. -/
def edges (v : Fin (n+1) → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v j.succ i - v 0 i

def hull (v : Fin (n+1) → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ t : Fin (n+1) → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧ ∑ i, t i • v i = x}

private theorem combo (v : Fin (n+1) → Fin n → ℝ) (t : Fin (n+1) → ℝ)
    (ht : ∑ i, t i = 1) :
    ∑ i, t i • v i = v 0 + (edges v).mulVecLin (fun j => t j.succ) := by
  rw [Fin.sum_univ_succ] at ht ⊢
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVecLin_apply,
    mulVec, dotProduct, edges, of_apply, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [show (∑ j : Fin n, t j.succ) = 1 - t 0 by linarith]
  simp_rw [mul_comm (v _ i)]
  ring

open scoped Pointwise in
private theorem hull_eq (v : Fin (n+1) → Fin n → ℝ) :
    hull v = v 0 +ᵥ ((edges v).mulVecLin '' weights n) := by
  ext x
  constructor
  · rintro ⟨t, ht, total, rfl⟩
    refine ⟨_, ⟨fun i => t i.succ, ⟨fun i => ht _, ?_⟩, rfl⟩, (combo v t total).symm⟩
    rw [Fin.sum_univ_succ] at total
    linarith [ht 0]
  · rintro ⟨_, ⟨u, ⟨hu, s⟩, rfl⟩, rfl⟩
    let t : Fin (n+1) → ℝ := Fin.cons (1 - ∑ j, u j) u
    have total : ∑ j, t j = 1 := by rw [Fin.sum_univ_succ]; simp [t]
    refine ⟨t, ?_, total, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [t] using sub_nonneg.mpr s
      | succ j => simpa [t] using hu j
    · rw [combo v t total]
      simp [t]

/-- Both volumes, including repeated or affinely dependent vertices. -/
theorem simplex (n : ℕ) (v : Fin (n+1) → Fin n → ℝ) :
    volume (D n) = 1 / (n.factorial : ℝ≥0∞) ∧
    volume (hull v) = ENNReal.ofReal |(edges v).det| / (n.factorial : ℝ≥0∞) := by
  refine ⟨ordered_volume n, ?_⟩
  rw [hull_eq, measure_vadd, Measure.addHaar_image_linearMap, Matrix.det_mulVecLin,
    weights_volume, ← mul_div_assoc, mul_one]

end Arche.Lessons.Astra.AnaLengthAnalysis3.Simplex
