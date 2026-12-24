import Arche.Lessons.Sparse.RangeFinderMeasurable
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! `ana.sparse.matrix-mean.proof`, Step 1 for one column, and Step 2: the rows of a
Gaussian matrix are independent. -/

namespace Arche.Lessons.Sparse.RangeFinderRows

open Matrix Module WithLp Filter Topology MeasureTheory ProbabilityTheory Set
open Arche.Lessons.Sparse.RangeFinder Arche.Lessons.Sparse.RangeFinderMeasurable
open scoped InnerProductSpace ENNReal

noncomputable section

/-- The law of `l` independent standard Gaussian variables. -/
abbrev gauss (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- Step 1 for one column: the coordinates in another orthonormal basis have the same law. -/
lemma coords_law {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    MeasurePreserving (fun x : ι → ℝ => fun i => ⟪b i, toLp 2 x⟫_ℝ) (gauss ι) (gauss ι) := by
  have h1 : MeasurePreserving (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) (gauss ι)
      (stdGaussian (EuclideanSpace ℝ ι)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have h2 : MeasurePreserving b.repr (stdGaussian (EuclideanSpace ℝ ι))
      (stdGaussian (EuclideanSpace ℝ ι)) := ⟨by fun_prop, stdGaussian_map b.repr⟩
  have h3 : MeasurePreserving (ofLp : EuclideanSpace ℝ ι → ι → ℝ)
      (stdGaussian (EuclideanSpace ℝ ι)) (gauss ι) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  convert h3.comp (h2.comp h1) using 1
  ext x i
  simp [b.repr_apply_apply]

/-- An orthonormal basis whose first vectors lie in `H` and whose last ones are perpendicular. -/
lemma adapted {l r : ℕ} (H : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (hr : finrank ℝ H = r) :
    ∃ b : OrthonormalBasis (Fin l) ℝ (EuclideanSpace ℝ (Fin l)),
      (∀ i, i.val < r → b i ∈ H) ∧ ∀ i, r ≤ i.val → b i ∈ Hᗮ := by
  have hrl : r ≤ l := by simpa [hr] using H.finrank_le
  let c := (stdOrthonormalBasis ℝ H).reindex (finCongr hr)
  let f : Fin l → EuclideanSpace ℝ (Fin l) := fun i => if h : i.val < r then c ⟨i, h⟩ else 0
  have hf (i : Fin l) (h : i.val < r) : f i = c ⟨i, h⟩ := by simp [f, h]
  have on : Orthonormal ℝ ({i : Fin l | i.val < r}.domRestrict f) := by
    have h1 : Orthonormal ℝ fun j : Fin r => (c j : EuclideanSpace ℝ (Fin l)) :=
      c.orthonormal.comp_linearIsometry H.subtypeₗᵢ
    have h2 := h1.comp (fun i : {i : Fin l | i.val < r} => (⟨i.1, i.2⟩ : Fin r)) (by
      intro a b e
      exact Subtype.ext (Fin.ext (Fin.mk.inj e)))
    convert h2 using 1
    ext1 i
    exact hf i.1 i.2
  obtain ⟨b, hb⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hb i hi, hf i hi]
    exact (c _).2
  · rw [Submodule.mem_orthogonal]
    intro u hu
    have hs := congrArg Subtype.val (c.sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
    rw [← hs, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ((⟨j.1, j.2.trans_le hrl⟩ : Fin l)).val < r := j.2
    have : (c j : EuclideanSpace ℝ (Fin l)) = b ⟨j.1, j.2.trans_le hrl⟩ := by
      rw [hb _ hj, hf _ hj]
    rw [inner_smul_left, this, b.inner_eq_zero (by
      intro e
      have := congrArg Fin.val e
      simp only at this
      omega), mul_zero]

/-- The row without the others, and the row itself. -/
lemma split_row {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] {k : ℕ}
    (i : Fin (k + 1)) :
    MeasurePreserving (fun g : Fin (k + 1) → β => (fun j => g (i.succAbove j), g i))
      (Measure.pi fun _ => μ) ((Measure.pi fun _ : Fin k => μ).prod μ) := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (k + 1) => β) (fun _ => μ) i
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := Measure.pi fun _ : Fin k => μ)).comp h
  exact h2

/-- A proper subspace has probability zero. -/
lemma proper_null {l : ℕ} (H : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (hH : finrank ℝ H < l) :
    ∀ᵐ x ∂gauss (Fin l), toLp 2 x ∉ H := by
  obtain ⟨b, -, hb⟩ := adapted H rfl
  let i : Fin l := ⟨finrank ℝ H, hH⟩
  have h1 : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact ae_iff.mpr (by simp)
  have h2 : ∀ᵐ x ∂gauss (Fin l), x i ≠ 0 :=
    (measurePreserving_eval (fun _ => gaussianReal 0 1) i).quasiMeasurePreserving.ae h1
  filter_upwards [(coords_law b).quasiMeasurePreserving.ae h2] with x hx hm
  exact hx (by rw [real_inner_comm]; exact Submodule.mem_orthogonal _ _ |>.mp (hb i le_rfl) _ hm)

lemma measurableSet_indep {k l : ℕ} :
    MeasurableSet {g : Fin k → Fin l → ℝ | LinearIndependent ℝ fun i => toLp 2 (g i)} := by
  have : Continuous fun (g : Fin k → Fin l → ℝ) (i : Fin k) =>
      (toLp 2 (g i) : EuclideanSpace ℝ (Fin l)) := by fun_prop
  exact (isOpen_setOfPred_linearIndependent.preimage this).measurableSet

/-- Step 2: with probability one the `k ≤ l` rows are independent. -/
theorem rows_independent {k l : ℕ} (hk : k ≤ l) :
    ∀ᵐ g ∂Measure.pi (fun _ : Fin k => gauss (Fin l)),
      LinearIndependent ℝ fun i => toLp 2 (g i) := by
  induction k with
  | zero => exact Eventually.of_forall fun g => linearIndependent_empty_type
  | succ k ih =>
    let T : Set ((Fin k → Fin l → ℝ) × (Fin l → ℝ)) :=
      {p | LinearIndependent ℝ fun i => toLp 2 ((Fin.snoc p.1 p.2 : Fin (k + 1) → Fin l → ℝ) i)}
    have hT : MeasurableSet T := by
      have c : Continuous fun p : (Fin k → Fin l → ℝ) × (Fin l → ℝ) =>
          (Fin.snoc p.1 p.2 : Fin (k + 1) → Fin l → ℝ) :=
        Continuous.finSnoc (A := fun _ => Fin l → ℝ) continuous_fst continuous_snd
      exact measurableSet_indep.preimage c.measurable
    have key : ∀ᵐ p ∂(Measure.pi fun _ : Fin k => gauss (Fin l)).prod (gauss (Fin l)), p ∈ T := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hT]
      filter_upwards [ih (by omega)] with h hh
      have dim : finrank ℝ (Submodule.span ℝ (Set.range fun j => toLp 2 (h j))) < l := by
        rw [finrank_span_eq_card hh, Fintype.card_fin]; omega
      filter_upwards [proper_null _ dim] with x hx
      change LinearIndependent ℝ _
      rw [linearIndependent_finSucc']
      refine ⟨?_, ?_⟩
      · convert hh using 1
        ext1 j
        simp [Fin.init]
      · have e1 : (Fin.init fun i => (toLp 2 ((Fin.snoc h x : Fin (k + 1) → Fin l → ℝ) i) :
            EuclideanSpace ℝ (Fin l))) = fun j => toLp 2 (h j) := by
          ext1 j
          simp [Fin.init]
        rw [e1]
        simpa using hx
    filter_upwards [(split_row (gauss (Fin l)) (Fin.last k)).quasiMeasurePreserving.ae key]
      with g hg
    have e : (Fin.snoc (fun j => g ((Fin.last k).succAbove j)) (g (Fin.last k)) :
        Fin (k + 1) → Fin l → ℝ) = g := by
      ext1 j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    simpa only [T, mem_ofPred_eq, e] using hg

end

end Arche.Lessons.Sparse.RangeFinderRows
