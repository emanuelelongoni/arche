import Arche.Lessons.Sparse.RangeFinderInverse
import Mathlib.Probability.ProductMeasure

/-! `ana.sparse.matrix-mean.proof`, Step 1 for the whole matrix, Step 6 and the main theorem. -/

namespace Arche.Lessons.Sparse.RangeFinderMean

open Matrix Module WithLp Filter Topology MeasureTheory ProbabilityTheory
open Arche.Lessons.Sparse.RangeFinder Arche.Lessons.Sparse.RangeFinderMeasurable
open Arche.Lessons.Sparse.RangeFinderRows Arche.Lessons.Sparse.RangeFinderInverse
open scoped InnerProductSpace ENNReal

noncomputable section

/-- The law of a matrix whose entries are independent standard Gaussian variables. -/
abbrev gaussMatrix (ι κ : Type*) [Fintype ι] [Fintype κ] : Measure (ι → κ → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-! ### Step 1 -/

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The entries, as one family. -/
lemma flat_law : MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) (gauss (ι × κ))
    (gaussMatrix ι κ) := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (fun (_ : ι) (_ : κ) => gaussianReal 0 1)
  simpa only [Measure.infinitePi_eq_pi] using h

/-- Rows and columns may be exchanged. -/
lemma swap_law : MeasurePreserving (fun (M : ι → κ → ℝ) b a => M a b) (gaussMatrix ι κ)
    (gaussMatrix κ ι) := by
  have h1 := (flat_law (ι := ι) (κ := κ)).symm
  have h2 := measurePreserving_piCongrLeft (α := fun _ : κ × ι => ℝ)
    (fun _ => gaussianReal 0 1) (Equiv.prodComm ι κ)
  have h3 := (flat_law (ι := κ) (κ := ι)).comp (h2.comp h1)
  convert h3 using 1
  ext M b a
  rfl

/-- The matrix of the coordinates of the columns in another orthonormal basis has the same law. -/
lemma rotation_law (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    MeasurePreserving (fun (M : ι → κ → ℝ) i j => ∑ a, b i a * M a j) (gaussMatrix ι κ)
      (gaussMatrix ι κ) := by
  have h := (swap_law (ι := κ) (κ := ι)).comp ((measurePreserving_pi (fun _ : κ => gauss ι)
    (fun _ : κ => gauss ι) fun _ => coords_law b).comp (swap_law (ι := ι) (κ := κ)))
  convert h using 1
  ext M i j
  simp [PiLp.inner_apply, mul_comm]

end

/-- The first `k` indices and the others. -/
def indexSplit {k n : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- The matrix with the columns `v_{k+1}, …, v_n`. -/
def lastCols {k n : ℕ} (hk : k ≤ n)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin (n - k)) ℝ :=
  Matrix.of fun a j => v (indexSplit hk (Sum.inr j)) a

/-- Step 1: the entries of `Ω₁ = Vᵀ Ω` and `Ω₂ = Wᵀ Ω` together are independent standard
Gaussian variables. -/
theorem blocks_law {k n l : ℕ} (hk : k ≤ n)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    MeasurePreserving (fun Ω : Fin n → Fin l → ℝ =>
      ((Matrix.of.symm ((firstCols hk v)ᵀ * Matrix.of Ω) : Fin k → Fin l → ℝ),
        (Matrix.of.symm ((lastCols hk v)ᵀ * Matrix.of Ω) : Fin (n - k) → Fin l → ℝ)))
      (gaussMatrix (Fin n) (Fin l))
      ((gaussMatrix (Fin k) (Fin l)).prod (gaussMatrix (Fin (n - k)) (Fin l))) := by
  have h1 := (measurePreserving_piCongrLeft (α := fun _ : Fin n => Fin l → ℝ)
    (fun _ => gauss (Fin l)) (indexSplit hk)).symm
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin (n - k) => Fin l → ℝ)
    (fun _ => gauss (Fin l))
  have h3 := h2.comp (h1.comp (rotation_law (κ := Fin l) v))
  convert h3 using 1
  ext Ω j b
  · rfl
  · rfl

/-! ### Step 6 -/

/-- The mean of the square of a sum of independent variables with mean `0`. -/
lemma linear_square {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Integrable (fun x => (∑ i, w i * x i) ^ 2) (gauss ι) ∧
      ∫ x, (∑ i, w i * x i) ^ 2 ∂gauss ι = ∑ i, w i ^ 2 := by
  have m1 (i : ι) : MemLp (fun t : ℝ => w i * t) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).const_mul _
  have m2 (i : ι) : MemLp (fun x : ι → ℝ => w i * x i) 2 (gauss ι) :=
    (m1 i).comp_measurePreserving (measurePreserving_eval (fun _ => gaussianReal 0 1) i)
  have m3 : MemLp (fun x : ι → ℝ => ∑ i, w i * x i) 2 (gauss ι) :=
    memLp_finsetSum _ fun i _ => m2 i
  refine ⟨m3.integrable_sq, ?_⟩
  have mean : ∫ x, (∑ i, w i * x i) ∂gauss ι = 0 := by
    rw [integral_finsetSum _ fun i _ => (m2 i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, integral_eval, integral_id_gaussianReal, mul_zero]
  rw [← variance_of_integral_eq_zero m3.aestronglyMeasurable.aemeasurable mean]
  have h := variance_sum_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun i t => w i * t) m1
  have e : (∑ i, fun x : ι → ℝ => w i * x i) = fun x => ∑ i, w i * x i := by
    ext x; simp
  rw [e] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal]
  simp

/-- The mean of `‖C Ω₂ R‖²` is `‖C‖² ‖R‖²`. -/
lemma mean_sandwich {m r l k : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) (R : Matrix (Fin l) (Fin k) ℝ) :
    ∫⁻ Ω, ENNReal.ofReal (frobSq (C * Matrix.of Ω * R)) ∂gaussMatrix (Fin r) (Fin l) =
      ENNReal.ofReal (frobSq C * frobSq R) := by
  have hm : Measurable fun Ω : Fin r → Fin l → ℝ =>
      ENNReal.ofReal (frobSq (C * Matrix.of Ω * R)) := by
    simp only [frobSq, Matrix.mul_apply, Matrix.of_apply]
    fun_prop
  rw [← (flat_law (ι := Fin r) (κ := Fin l)).lintegral_comp hm]
  have e (x : Fin r × Fin l → ℝ) : frobSq (C * Matrix.of (MeasurableEquiv.curry _ _ ℝ x) * R) =
      ∑ i, ∑ j, (∑ p : Fin r × Fin l, (C i p.1 * R p.2 j) * x p) ^ 2 := by
    simp only [frobSq, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change C i a * x (a, b) * R b j = _
    ring
  simp only [e]
  have int (i : Fin m) (j : Fin k) :=
    linear_square fun p : Fin r × Fin l => C i p.1 * R p.2 j
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (int i j).1)
    (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (int i j).1]
  congr 1
  simp only [integral_finsetSum _ fun j _ => (int _ j).1, (int _ _).2]
  simp only [mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, frobSq]
  rw [Finset.sum_comm (f := fun (j : Fin k) (b : Fin l) => R b j ^ 2)]

/-- The columns of `V` and `W` together are an orthonormal basis. -/
lemma blocks {k n : ℕ} (hk : k ≤ n)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (lastCols hk v)ᵀ * lastCols hk v = 1 ∧ (firstCols hk v)ᵀ * lastCols hk v = 0 ∧
      firstCols hk v * (firstCols hk v)ᵀ + lastCols hk v * (lastCols hk v)ᵀ = 1 := by
  have e1 (j : Fin k) : indexSplit hk (Sum.inl j) = j.castLE hk := by
    ext; simp [indexSplit]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [lastCols, Matrix.mul_apply, orthoSum, Matrix.one_apply]
  · ext i j
    simp only [firstCols, lastCols, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      orthoSum, ← e1, Matrix.zero_apply]
    simp
  · let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a j => v j a
    have h1 : Uᵀ * U = 1 := by
      ext i j
      simp [U, Matrix.mul_apply, orthoSum, Matrix.one_apply]
    have h2 : U * Uᵀ = 1 := mul_eq_one_comm.mp h1
    rw [← h2]
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← (indexSplit hk).sum_comp, Fintype.sum_sum_type]
    simp only [e1]
    rfl

/-- The error as a function of `Ω`. -/
def err {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Fin n → Fin l → ℝ) : ℝ :=
  frobSq (A - rangeProj (A * Matrix.of Ω) * A)

lemma measurable_err {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (err A : (Fin n → Fin l → ℝ) → ℝ) := by
  have h (i j : Fin m) : Measurable fun Ω : Fin n → Fin l → ℝ =>
      rangeProj (A * Matrix.of Ω) i j :=
    (measurable_rangeProj i j).comp
      (g := fun Y : Fin m → Fin l → ℝ => rangeProj (Matrix.of Y) i j)
      (f := fun Ω : Fin n → Fin l → ℝ => fun a b => ∑ c, A a c * Ω c b) (by fun_prop)
  unfold err frobSq
  simp only [Matrix.sub_apply, Matrix.mul_apply (N := A)]
  fun_prop

/-- The bound for the mean, as an integral of a nonnegative function. -/
theorem lintegral_bound {m n k q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (hq : 2 ≤ q) (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∫⁻ Ω, ENNReal.ofReal (err A Ω) ∂gaussMatrix (Fin n) (Fin (k + q)) ≤
      ENNReal.ofReal ((1 + k / ((q : ℝ) - 1)) *
        frobSq (A - A * firstCols hk v * (firstCols hk v)ᵀ)) := by
  set V := firstCols hk v with hV
  set W := lastCols hk v with hW
  set B := A - A * V * Vᵀ with hB
  obtain ⟨WW, VW, sum⟩ := blocks hk v
  rw [← hV, ← hW] at sum VW
  rw [← hW] at WW
  have VV : Vᵀ * V = 1 := firstCols_orthonormal hk v
  have BV : B * V = 0 := by
    rw [hB, Matrix.sub_mul, Matrix.mul_assoc (A * V), VV, Matrix.mul_one, sub_self]
  have BW : frobSq (B * W) = frobSq B := by
    rw [← frobSq_mul_transpose (B * W) W WW]
    congr 1
    calc B * W * Wᵀ = B * (V * Vᵀ + W * Wᵀ) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc, BV, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
      _ = B := by rw [sum, Matrix.mul_one]
  let f : (Fin k → Fin (k + q) → ℝ) × (Fin (n - k) → Fin (k + q) → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (err A (Matrix.of.symm (V * Matrix.of p.1 + W * Matrix.of p.2)))
  have mf : Measurable f := by
    refine ((measurable_err A).comp ?_).ennreal_ofReal
    have : (fun p : (Fin k → Fin (k + q) → ℝ) × (Fin (n - k) → Fin (k + q) → ℝ) =>
        Matrix.of.symm (V * Matrix.of p.1 + W * Matrix.of p.2)) =
        fun p a b => ∑ c, V a c * p.1 c b + ∑ c, W a c * p.2 c b := by
      ext p a b
      simp [Matrix.mul_apply]
    rw [this]
    fun_prop
  have back (Ω : Fin n → Fin (k + q) → ℝ) : ENNReal.ofReal (err A Ω) =
      f (Matrix.of.symm (Vᵀ * Matrix.of Ω), Matrix.of.symm (Wᵀ * Matrix.of Ω)) := by
    have : V * (Vᵀ * Matrix.of Ω) + W * (Wᵀ * Matrix.of Ω) = Matrix.of Ω := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, sum, Matrix.one_mul]
    simp only [f, Equiv.apply_symm_apply, this, Equiv.symm_apply_apply]
  simp only [back]
  rw [(blocks_law (l := k + q) hk v).lintegral_comp mf, lintegral_prod _ mf.aemeasurable]
  have inner : ∀ᵐ Ω₁ ∂gaussMatrix (Fin k) (Fin (k + q)),
      ∫⁻ Ω₂, f (Ω₁, Ω₂) ∂gaussMatrix (Fin (n - k)) (Fin (k + q)) ≤
        ENNReal.ofReal (frobSq B) + ENNReal.ofReal (frobSq B) *
          ENNReal.ofReal (frobSq (rightInv (Matrix.of Ω₁))) := by
    filter_upwards [rows_independent (k := k) (l := k + q) (by omega)] with Ω₁ h
    set R := rightInv (Matrix.of Ω₁) with hR
    have inv : Matrix.of Ω₁ * R = 1 := (right_inverse (Matrix.of Ω₁) h).1
    have pt (Ω₂ : Fin (n - k) → Fin (k + q) → ℝ) : f (Ω₁, Ω₂) ≤
        ENNReal.ofReal (frobSq B) + ENNReal.ofReal (frobSq (B * W * Matrix.of Ω₂ * R)) := by
      rw [← ENNReal.ofReal_add (frobSq_nonneg _) (frobSq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : Vᵀ * (V * Matrix.of Ω₁ + W * Matrix.of Ω₂) * R = 1 := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, VV, VW, Matrix.one_mul,
          Matrix.zero_mul, add_zero, inv]
      have h2 : B * (V * Matrix.of Ω₁ + W * Matrix.of Ω₂) = B * W * Matrix.of Ω₂ := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, BV, Matrix.zero_mul, zero_add]
      have h3 := partA A (V * Matrix.of Ω₁ + W * Matrix.of Ω₂) V R VV h1
      rw [← hB, h2] at h3
      exact h3
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left measurable_const, mean_sandwich, BW,
      ENNReal.ofReal_mul (frobSq_nonneg _)]
    simp
  refine (lintegral_mono_ae inner).trans ?_
  have hq' : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mean_size hk1 hq, ← ENNReal.ofReal_mul (frobSq_nonneg _), lintegral_const, measure_univ,
    mul_one, ← ENNReal.ofReal_add (frobSq_nonneg _)
      (mul_nonneg (frobSq_nonneg _) (by positivity))]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- `ana.sparse.matrix-mean.proof`. The error is integrable and its mean is bounded. -/
theorem mean_error {m n k q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (u : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (σ : Fin (min m n) → ℝ)
    (h : IsSVD A v u σ) (hk1 : 1 ≤ k) (hk : k ≤ min m n) (hq : 2 ≤ q) :
    let μ : Measure (Fin n → Fin (k + q) → ℝ) :=
      Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1
    Integrable (fun Ω => frobSq (A - rangeProj (A * Matrix.of Ω) * A)) μ ∧
      ∫ Ω, frobSq (A - rangeProj (A * Matrix.of Ω) * A) ∂μ ≤
        (1 + k / ((q : ℝ) - 1)) * ∑ i : Fin (min m n) with k ≤ i.val, σ i ^ 2 ∧
      (q = k + 1 → 1 + k / ((q : ℝ) - 1) = 2) := by
  intro μ
  have b := lintegral_bound A hk1 (hk.trans (min_le_right m n)) hq v
  rw [size_rest h hk] at b
  have nn (Ω : Fin n → Fin (k + q) → ℝ) : 0 ≤ err A Ω := frobSq_nonneg _
  have hq' : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have ms : AEStronglyMeasurable (err A) μ := (measurable_err A).aestronglyMeasurable
  have int : Integrable (err A) μ := by
    refine ⟨ms, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall nn)]
    exact b.trans_lt ENNReal.ofReal_lt_top
  refine ⟨int, ?_, fun e => by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [e, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, div_self this]; norm_num⟩
  change ∫ Ω, err A Ω ∂μ ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall nn) ms]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) b

end

end Arche.Lessons.Sparse.RangeFinderMean
