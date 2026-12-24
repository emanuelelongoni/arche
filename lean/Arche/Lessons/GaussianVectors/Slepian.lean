import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.SharedAnalysis

/-!
Slepian's and Fernique's comparison of Gaussian vectors: the derivative of a smooth mean along
the path `√s X + √(1-s) Y`, a product of decreasing cut-off functions, and the smooth maximum.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Topology Matrix
open scoped ENNReal NNReal

namespace Arche.Lessons.GaussianVectors.Slepian

open Shared SharedAnalysis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `F` has the first partial derivatives `G i` and the second ones `H i j`, and the second ones
are continuous and bounded. -/
structure C2 (F : (ι → ℝ) → ℝ) (G : ι → (ι → ℝ) → ℝ) (H : ι → ι → (ι → ℝ) → ℝ) (M : ℝ) :
    Prop where
  dF : ∀ x, HasFDerivAt F (∑ i, G i x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x
  dG : ∀ i x, HasFDerivAt (G i)
    (∑ j, H i j x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) x
  cH : ∀ i j, Continuous (H i j)
  bH : ∀ i j x, |H i j x| ≤ M

omit [DecidableEq ι] in
/-- The norm of a derivative given by partial derivatives. -/
lemma normPartial (c : ι → ℝ) :
    ‖∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i‖ ≤ ∑ i, |c i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using norm_le_pi_norm x i

section path
variable {k l : ℕ} (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ)

/-- The linear map of a matrix. -/
noncomputable def lin (A : Matrix ι (Fin k) ℝ) : (Fin k → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin

omit [Fintype ι] [DecidableEq ι] in
lemma lin_apply (z : Fin k → ℝ) : lin A z = A *ᵥ z := rfl

omit [DecidableEq ι] in
lemma int2 : Integrable (fun z : Fin k → ℝ => ‖z‖^2) (stdLaw (Fin k)) :=
  piSq.mono' (by fun_prop) (ae_of_all _ fun z => by
    rw [norm_pow, norm_norm]; gcongr; exact supLe z)

omit [DecidableEq ι] in
/-- Integration by parts for `X = A Z`: `E(X_i k(c X + y)) = c ∑_j (A Aᵀ)_ij E(∂_j k(c X + y))`. -/
lemma byParts {g : (ι → ℝ) → ℝ} {K : ι → (ι → ℝ) → ℝ} {M : ℝ}
    (dg : ∀ x, HasFDerivAt g
      (∑ j, K j x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) x)
    (cK : ∀ j, Continuous (K j)) (bK : ∀ j x, |K j x| ≤ M) (c : ℝ) (y : ι → ℝ) (i : ι) :
    ∫ z, (A *ᵥ z) i * g (c • (A *ᵥ z) + y) ∂stdLaw (Fin k)
      = c * ∑ j, (A * Aᵀ) i j * ∫ z, K j (c • (A *ᵥ z) + y) ∂stdLaw (Fin k) := by
  let q : (Fin k → ℝ) → ℝ := fun z => g (c • (A *ᵥ z) + y)
  have ac : Continuous fun z : Fin k → ℝ => c • (A *ᵥ z) + y :=
    ((lin A).continuous.const_smul c).add continuous_const
  let q' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ := fun z =>
    (∑ j, K j (c • (A *ᵥ z) + y) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
      (c • lin A)
  have dq (z) : HasFDerivAt q (q' z) z :=
    (dg _).comp z (((lin A).hasFDerivAt.const_smul c).add_const y)
  have q'c : Continuous q' := by
    refine Continuous.clm_comp ?_ continuous_const
    exact continuous_finsetSum _ fun j _ => ((cK j).comp ac).smul continuous_const
  have qC : ContDiff ℝ 1 q := contDiff_one_iff_hasFDerivAt.2 ⟨q', q'c, dq⟩
  have qb (z) : ‖fderiv ℝ q z‖ ≤ (∑ _j : ι, M) * ‖c • lin A‖ := by
    rw [(dq z).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    exact (normPartial _).trans (Finset.sum_le_sum fun j _ => bK j _)
  have gr := growth (qC.differentiable one_ne_zero) qb
  have i1 (m : Fin k) : Integrable (fun z : Fin k → ℝ => z m * q z) (stdLaw (Fin k)) := by
    refine ((piNorm.const_mul |q 0|).add (piSq.const_mul ((∑ _j : ι, M) * ‖c • lin A‖))).mono'
      ((continuous_apply m).mul qC.continuous).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    have C0 := (norm_nonneg _).trans (qb 0)
    have := supLe z
    calc ‖z m‖ * ‖q z‖ ≤ ‖WithLp.toLp 2 z‖ * (|q 0| +
          (∑ _j : ι, M) * ‖c • lin A‖ * ‖WithLp.toLp 2 z‖) := by
          gcongr
          · exact (norm_le_pi_norm z m).trans this
          · exact (gr z).trans (by gcongr)
      _ = _ := by simp only [Pi.add_apply]; ring
  have i2 (j : ι) : Integrable (fun z => K j (c • (A *ᵥ z) + y)) (stdLaw (Fin k)) :=
    (integrable_const M).mono' ((cK j).comp ac).aestronglyMeasurable (ae_of_all _ fun z => bK j _)
  have single (z) (m : Fin k) : fderiv ℝ q z (Pi.single m 1)
      = ∑ j, c * A j m * K j (c • (A *ᵥ z) + y) := by
    rw [(dq z).fderiv]
    simp only [q', ContinuousLinearMap.comp_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [lin_apply]; ring
  calc _ = ∫ z, ∑ m, A i m * (z m * q z) ∂stdLaw (Fin k) := by
        congr with z
        simp only [mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ m, A i m * ∫ z, fderiv ℝ q z (Pi.single m 1) ∂stdLaw (Fin k) := by
        rw [integral_finsetSum _ fun m _ => (i1 m).const_mul _]
        exact Finset.sum_congr rfl fun m _ => by rw [integral_const_mul, coord qC qb m]
    _ = ∑ m, A i m * ∑ j, c * A j m * ∫ z, K j (c • (A *ᵥ z) + y) ∂stdLaw (Fin k) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp_rw [single]
        rw [integral_finsetSum _ fun j _ => (i2 j).const_mul _]
        simp_rw [integral_const_mul]
    _ = _ := by
        simp only [Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring

/-- The path `W_s = √s X + √(1-s) Y` with `X = A Z` and `Y = B Z'`. -/
noncomputable def W (s : ℝ) (p : (Fin k → ℝ) × (Fin l → ℝ)) : ι → ℝ :=
  √s • (A *ᵥ p.1) + √(1-s) • (B *ᵥ p.2)

omit [DecidableEq ι] in
lemma Wc (s : ℝ) : Continuous (W A B s) := by
  change Continuous fun p : (Fin k → ℝ) × (Fin l → ℝ) => √s • lin A p.1 + √(1-s) • lin B p.2
  fun_prop

variable {F : (ι → ℝ) → ℝ} {G : ι → (ι → ℝ) → ℝ} {H : ι → ι → (ι → ℝ) → ℝ} {M : ℝ}

/-- The dominating function. -/
def Q (p : (Fin k → ℝ) × (Fin l → ℝ)) : ℝ := 1 + ‖p.1‖^2 + ‖p.2‖^2

lemma Qi : Integrable (Q (k := k) (l := l)) ((stdLaw (Fin k)).prod (stdLaw (Fin l))) :=
  ((integrable_const 1).add (int2.comp_fst _)).add (int2.comp_snd _)

lemma Q1 (p : (Fin k → ℝ) × (Fin l → ℝ)) : ‖p.1‖ + ‖p.2‖ ≤ Q p := by
  unfold Q; nlinarith [sq_nonneg (‖p.1‖ - 1), sq_nonneg (‖p.2‖ - 1)]

lemma Q2 (p : (Fin k → ℝ) × (Fin l → ℝ)) : (‖p.1‖ + ‖p.2‖)^2 ≤ 2 * Q p := by
  unfold Q; nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]

omit [DecidableEq ι] in
lemma Wb {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (p) :
    ‖W A B s p‖ ≤ (‖lin A‖ + ‖lin B‖) * (‖p.1‖ + ‖p.2‖) := by
  have h1 : √s ≤ 1 := Real.sqrt_le_one.2 hs.2
  have h2 : √(1-s) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hs.1])
  have a := (lin A).le_opNorm p.1
  have b := (lin B).le_opNorm p.2
  calc _ ≤ √s * ‖lin A p.1‖ + √(1-s) * ‖lin B p.2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _),
          Real.norm_of_nonneg (sqrt_nonneg _)]
        exact le_rfl
    _ ≤ 1 * (‖lin A‖ * ‖p.1‖) + 1 * (‖lin B‖ * ‖p.2‖) := by gcongr
    _ ≤ _ := by
        nlinarith [mul_nonneg (norm_nonneg (lin A)) (norm_nonneg p.2),
          mul_nonneg (norm_nonneg (lin B)) (norm_nonneg p.1)]

omit [DecidableEq ι] in
/-- The first derivatives grow at most linearly. -/
lemma C2.growG (h : C2 F G H M) (i : ι) (x : ι → ℝ) :
    |G i x| ≤ |G i 0| + (∑ _j : ι, M) * ‖x‖ :=
  growth (fun x => (h.dG i x).differentiableAt) (fun x => by
    rw [(h.dG i x).fderiv]
    exact (normPartial _).trans (Finset.sum_le_sum fun j _ => h.bH i j x)) x

omit [DecidableEq ι] in
/-- The function itself grows at most quadratically. -/
lemma C2.growF (h : C2 F G H M) (x : ι → ℝ) :
    |F x| ≤ |F 0| + (∑ i, (|G i 0| + (∑ _j : ι, M) * ‖x‖)) * ‖x‖ := by
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall 0 ‖x‖) (x := 0) (y := x)
    (C := ∑ i, (|G i 0| + (∑ _j : ι, M) * ‖x‖))
    (fun y _ => (h.dF y).hasFDerivWithinAt) (fun y hy => ?_) (convex_closedBall _ _)
    (by simp) (by simp)
  · rw [sub_zero, Real.norm_eq_abs] at this
    have h2 := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  · refine (normPartial _).trans (Finset.sum_le_sum fun i _ => (h.growG i y).trans ?_)
    have M0 : 0 ≤ ∑ _j : ι, M := Finset.sum_nonneg fun j _ => (abs_nonneg _).trans (h.bH i j 0)
    have : ‖y‖ ≤ ‖x‖ := by simpa using hy
    gcongr

omit [DecidableEq ι] in
lemma C2.dom (h : C2 F G H M) : ∃ c, ∀ s ∈ Icc (0:ℝ) 1, ∀ p, |F (W A B s p)| ≤ c * Q p := by
  set α := ‖lin A‖ + ‖lin B‖
  have α0 : 0 ≤ α := by positivity
  set g := ∑ i, |G i 0|
  have g0 : 0 ≤ g := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set m := ∑ _i : ι, ∑ _j : ι, M
  have m0 : 0 ≤ m := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (abs_nonneg _).trans (h.bH i j 0)
  refine ⟨|F 0| + g * α + 2 * m * α^2, fun s hs p => ?_⟩
  have b := Wb A B hs p
  have f := h.growF (W A B s p)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at f
  set r := ‖W A B s p‖
  have r0 : 0 ≤ r := norm_nonneg _
  set u := ‖p.1‖ + ‖p.2‖
  have u0 : 0 ≤ u := by positivity
  have q1 := Q1 p
  have q2 := Q2 p
  have q0 : 1 ≤ Q p := by unfold Q; nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
  calc _ ≤ |F 0| + (g + m * r) * r := f
    _ ≤ |F 0| + (g + m * (α * u)) * (α * u) := by gcongr
    _ = |F 0| * 1 + g * α * u + m * α^2 * u^2 := by ring
    _ ≤ |F 0| * Q p + g * α * Q p + m * α^2 * (2 * Q p) := by gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
/-- Step 1, continuity on `[0,1]`. -/
lemma C2.cont (h : C2 F G H M) : ContinuousOn
    (fun s => ∫ p, F (W A B s p) ∂((stdLaw (Fin k)).prod (stdLaw (Fin l)))) (Icc 0 1) := by
  obtain ⟨c, hc⟩ := h.dom A B
  have Fc : Continuous F := continuous_iff_continuousAt.2 fun x => (h.dF x).continuousAt
  refine continuousOn_of_dominated (bound := fun p => c * Q p)
    (fun s _ => (Fc.comp (Wc A B s)).aestronglyMeasurable)
    (fun s hs => ae_of_all _ fun p => hc s hs p) (Qi.const_mul c)
    (ae_of_all _ fun p => (Fc.comp ?_).continuousOn)
  unfold W; fun_prop

omit [DecidableEq ι] in
/-- Step 1: the derivative along the path. -/
lemma C2.deriv (h : C2 F G H M) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ p, F (W A B s p) ∂((stdLaw (Fin k)).prod (stdLaw (Fin l))))
      (1/2 * ∑ i, ∑ j, ((A * Aᵀ) i j - (B * Bᵀ) i j) *
        ∫ p, H i j (W A B s p) ∂((stdLaw (Fin k)).prod (stdLaw (Fin l)))) s := by
  obtain ⟨c, hc⟩ := h.dom A B
  have Fc : Continuous F := continuous_iff_continuousAt.2 fun x => (h.dF x).continuousAt
  have Gc (i) : Continuous (G i) := continuous_iff_continuousAt.2 fun x => (h.dG i x).continuousAt
  have Ac (i : ι) : Continuous fun p : (Fin k → ℝ) × (Fin l → ℝ) => (A *ᵥ p.1) i :=
    (continuous_apply i).comp ((lin A).continuous.comp continuous_fst)
  have Bc (i : ι) : Continuous fun p : (Fin k → ℝ) × (Fin l → ℝ) => (B *ᵥ p.2) i :=
    (continuous_apply i).comp ((lin B).continuous.comp continuous_snd)
  obtain ⟨a, ha0, has⟩ := exists_between hs.1
  obtain ⟨b, hsb, hb1⟩ := exists_between hs.2
  set α := ‖lin A‖ + ‖lin B‖ with hα
  have α0 : 0 ≤ α := by positivity
  have M0 (i : ι) : 0 ≤ ∑ _j : ι, M :=
    Finset.sum_nonneg fun j _ => (abs_nonneg _).trans (h.bH i j 0)
  -- products of a first derivative and a coordinate
  have gb (i : ι) {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) (p) {y : ℝ} {κ : ℝ} (κ0 : 0 ≤ κ)
      (hy : |y| ≤ κ * (‖p.1‖ + ‖p.2‖)) :
      |G i (W A B σ p) * y| ≤ (|G i 0| * κ + 2 * (∑ _j : ι, M) * α * κ) * Q p := by
    have b1 := Wb A B hσ p
    have m0 := M0 i
    rw [abs_mul]
    calc _ ≤ (|G i 0| + (∑ _j : ι, M) * (α * (‖p.1‖ + ‖p.2‖))) * (κ * (‖p.1‖ + ‖p.2‖)) := by
          gcongr
          exact (h.growG i _).trans (by gcongr)
      _ = |G i 0| * κ * (‖p.1‖ + ‖p.2‖) + (∑ _j : ι, M) * α * κ * (‖p.1‖ + ‖p.2‖)^2 := by ring
      _ ≤ |G i 0| * κ * Q p + (∑ _j : ι, M) * α * κ * (2 * Q p) := by
          gcongr
          · exact Q1 p
          · exact Q2 p
      _ = _ := by ring
  have Ab (i : ι) (p : (Fin k → ℝ) × (Fin l → ℝ)) :
      |(A *ᵥ p.1) i| ≤ α * (‖p.1‖ + ‖p.2‖) := by
    have a1 := (norm_le_pi_norm (lin A p.1) i).trans ((lin A).le_opNorm p.1)
    refine a1.trans (mul_le_mul ?_ ?_ (norm_nonneg _) α0)
    · rw [hα]; linarith [norm_nonneg (lin B)]
    · linarith [norm_nonneg p.2]
  have Bb (i : ι) (p : (Fin k → ℝ) × (Fin l → ℝ)) :
      |(B *ᵥ p.2) i| ≤ α * (‖p.1‖ + ‖p.2‖) := by
    have a1 := (norm_le_pi_norm (lin B p.2) i).trans ((lin B).le_opNorm p.2)
    refine a1.trans (mul_le_mul ?_ ?_ (norm_nonneg _) α0)
    · rw [hα]; linarith [norm_nonneg (lin A)]
    · linarith [norm_nonneg p.1]
  let V : ℝ → (Fin k → ℝ) × (Fin l → ℝ) → ι → ℝ := fun σ p i =>
    (A *ᵥ p.1) i / (2 * √σ) - (B *ᵥ p.2) i / (2 * √(1-σ))
  have Vc (σ i) : Continuous fun p => V σ p i := ((Ac i).div_const _).sub ((Bc i).div_const _)
  set κ := (1/(2*√a) + 1/(2*√(1-b))) * α with hκ
  have κ0 : 0 ≤ κ := by positivity
  have Vb {σ : ℝ} (hσ : σ ∈ Ioo a b) (p i) : |V σ p i| ≤ κ * (‖p.1‖ + ‖p.2‖) := by
    have sa : 0 < √a := Real.sqrt_pos.2 ha0
    have sb : 0 < √(1-b) := Real.sqrt_pos.2 (by linarith)
    have la : √a ≤ √σ := Real.sqrt_le_sqrt hσ.1.le
    have lb : √(1-b) ≤ √(1-σ) := Real.sqrt_le_sqrt (by linarith [hσ.2])
    have x1 := Ab i p
    have x2 := Bb i p
    calc _ ≤ |(A *ᵥ p.1) i| / (2 * √σ) + |(B *ᵥ p.2) i| / (2 * √(1-σ)) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * √σ),
            abs_of_nonneg (by positivity : 0 ≤ 2 * √(1-σ))]
      _ ≤ α * (‖p.1‖ + ‖p.2‖) / (2 * √a) + α * (‖p.1‖ + ‖p.2‖) / (2 * √(1-b)) := by gcongr
      _ = _ := by rw [hκ]; ring
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (stdLaw (Fin k)).prod (stdLaw (Fin l))) (Ioo_mem_nhds has hsb)
    (F := fun σ p => F (W A B σ p)) (F' := fun σ p => ∑ i, G i (W A B σ p) * V σ p i)
    (bound := fun p => ∑ i, (|G i 0| * κ + 2 * (∑ _j : ι, M) * α * κ) * Q p)
    (Eventually.of_forall fun σ => (Fc.comp (Wc A B σ)).aestronglyMeasurable)
    ((Qi.const_mul c).mono' (Fc.comp (Wc A B s)).aestronglyMeasurable
      (ae_of_all _ fun p => hc s ⟨hs.1.le, hs.2.le⟩ p))
    (continuous_finsetSum _ fun i _ =>
      ((Gc i).comp (Wc A B s)).mul (Vc s i)).aestronglyMeasurable
    (ae_of_all _ fun p σ hσ => ?_)
    (integrable_finsetSum _ fun i _ => Qi.const_mul _) (ae_of_all _ fun p σ hσ => ?_)).2
  · refine d.congr_deriv ?_
    have s0 := (Real.sqrt_pos.2 hs.1).ne'
    have s1 := (Real.sqrt_pos.2 (sub_pos.2 hs.2)).ne'
    have sI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have iA (i : ι) : Integrable (fun p => G i (W A B s p) * (A *ᵥ p.1) i)
        ((stdLaw (Fin k)).prod (stdLaw (Fin l))) :=
      (Qi.const_mul _).mono' (((Gc i).comp (Wc A B s)).mul (Ac i)).aestronglyMeasurable
        (ae_of_all _ fun p => gb i sI p α0 (Ab i p))
    have iB (i : ι) : Integrable (fun p => G i (W A B s p) * (B *ᵥ p.2) i)
        ((stdLaw (Fin k)).prod (stdLaw (Fin l))) :=
      (Qi.const_mul _).mono' (((Gc i).comp (Wc A B s)).mul (Bc i)).aestronglyMeasurable
        (ae_of_all _ fun p => gb i sI p α0 (Bb i p))
    have iH (i j : ι) : Integrable (fun p => H i j (W A B s p))
        ((stdLaw (Fin k)).prod (stdLaw (Fin l))) :=
      (integrable_const M).mono' ((h.cH i j).comp (Wc A B s)).aestronglyMeasurable
        (ae_of_all _ fun p => h.bH i j _)
    -- integration by parts for a fixed value of the other vector
    have eA (i : ι) : ∫ p, G i (W A B s p) * (A *ᵥ p.1) i ∂((stdLaw (Fin k)).prod (stdLaw (Fin l)))
        = √s * ∑ j, (A * Aᵀ) i j *
          ∫ p, H i j (W A B s p) ∂((stdLaw (Fin k)).prod (stdLaw (Fin l))) := by
      have e (y) : ∫ z, G i (W A B s (z, y)) * (A *ᵥ z) i ∂stdLaw (Fin k)
          = √s * ∑ j, (A * Aᵀ) i j * ∫ z, H i j (W A B s (z, y)) ∂stdLaw (Fin k) := by
        have := byParts A (h.dG i) (h.cH i) (h.bH i) (√s) (√(1-s) • (B *ᵥ y)) i
        convert this using 2
        · ext z; simp only [W]; ring
        · rfl
      rw [integral_prod_symm _ (iA i)]
      simp only [e]
      rw [integral_const_mul, integral_finsetSum _ fun j _ =>
        ((iH i j).integral_prod_right).const_mul _]
      simp_rw [integral_const_mul, integral_prod_symm _ (iH i _)]
    have eB (i : ι) : ∫ p, G i (W A B s p) * (B *ᵥ p.2) i ∂((stdLaw (Fin k)).prod (stdLaw (Fin l)))
        = √(1-s) * ∑ j, (B * Bᵀ) i j *
          ∫ p, H i j (W A B s p) ∂((stdLaw (Fin k)).prod (stdLaw (Fin l))) := by
      have e (y) : ∫ z, G i (W A B s (y, z)) * (B *ᵥ z) i ∂stdLaw (Fin l)
          = √(1-s) * ∑ j, (B * Bᵀ) i j * ∫ z, H i j (W A B s (y, z)) ∂stdLaw (Fin l) := by
        have := byParts B (h.dG i) (h.cH i) (h.bH i) (√(1-s)) (√s • (A *ᵥ y)) i
        convert this using 2
        · ext z; simp only [W]; rw [add_comm (√s • _)]; ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          congr 2; ext z; simp only [W]; rw [add_comm (√s • _)]
      rw [integral_prod _ (iB i)]
      simp only [e]
      rw [integral_const_mul, integral_finsetSum _ fun j _ =>
        ((iH i j).integral_prod_left).const_mul _]
      simp_rw [integral_const_mul, integral_prod _ (iH i _)]
    have split (p) (i : ι) : G i (W A B s p) * V s p i
        = 1/(2*√s) * (G i (W A B s p) * (A *ᵥ p.1) i)
          - 1/(2*√(1-s)) * (G i (W A B s p) * (B *ᵥ p.2) i) := by
      simp only [V]; ring
    have iS (i : ι) : Integrable (fun p => G i (W A B s p) * V s p i)
        ((stdLaw (Fin k)).prod (stdLaw (Fin l))) := by
      simp only [split]
      exact ((iA i).const_mul _).sub ((iB i).const_mul _)
    rw [integral_finsetSum _ fun i _ => iS i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [split]
    rw [integral_sub ((iA i).const_mul _) ((iB i).const_mul _), integral_const_mul,
      integral_const_mul, eA, eB]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    field_simp
  · have hσ1 : σ ∈ Icc (0:ℝ) 1 := ⟨(ha0.trans hσ.1).le, (hσ.2.trans hb1).le⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact gb i hσ1 p κ0 (Vb hσ p i)
  · have σ0 : 0 < σ := ha0.trans hσ.1
    have σ1 : 0 < 1 - σ := by linarith [hσ.2]
    have d1 := Real.hasDerivAt_sqrt σ0.ne'
    have d2 : HasDerivAt (fun σ => √(1-σ)) (-1 / (2 * √(1-σ))) σ :=
      ((hasDerivAt_id σ).const_sub 1).sqrt σ1.ne'
    have dW : HasDerivAt (fun σ => W A B σ p)
        ((1/(2*√σ)) • (A *ᵥ p.1) + (-1/(2*√(1-σ))) • (B *ᵥ p.2)) σ :=
      (d1.smul_const (A *ᵥ p.1)).add (d2.smul_const (B *ᵥ p.2))
    refine ((h.dF (W A B σ p)).comp_hasDerivAt σ dW).congr_deriv ?_
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, V]
    ring

omit [DecidableEq ι] in
/-- The comparison that both parts use: if the sum in the derivative is never negative, then
`E F(Y) ≤ E F(X)`. -/
lemma C2.compare (h : C2 F G H M)
    (pos : ∀ x, 0 ≤ ∑ i, ∑ j, ((A * Aᵀ) i j - (B * Bᵀ) i j) * H i j x) :
    Integrable (fun z => F (A *ᵥ z)) (stdLaw (Fin k)) ∧
    Integrable (fun z => F (B *ᵥ z)) (stdLaw (Fin l)) ∧
    ∫ z, F (B *ᵥ z) ∂stdLaw (Fin l) ≤ ∫ z, F (A *ᵥ z) ∂stdLaw (Fin k) := by
  have Fc : Continuous F := continuous_iff_continuousAt.2 fun x => (h.dF x).continuousAt
  have mono : MonotoneOn
      (fun s => ∫ p, F (W A B s p) ∂((stdLaw (Fin k)).prod (stdLaw (Fin l)))) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (h.cont A B) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (h.deriv A B hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(h.deriv A B hs).deriv]
      have iH (i j : ι) : Integrable (fun p => H i j (W A B s p))
          ((stdLaw (Fin k)).prod (stdLaw (Fin l))) :=
        (integrable_const M).mono' ((h.cH i j).comp (Wc A B s)).aestronglyMeasurable
          (ae_of_all _ fun p => h.bH i j _)
      simp_rw [← integral_const_mul]
      simp_rw [← integral_finsetSum _ fun j _ => (iH _ j).const_mul _]
      rw [← integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (iH i j).const_mul _]
      exact mul_nonneg (by norm_num) (integral_nonneg fun p => pos _)
  obtain ⟨c, hc⟩ := h.dom A B
  have I (s) (hs : s ∈ Icc (0:ℝ) 1) : Integrable (fun p => F (W A B s p))
      ((stdLaw (Fin k)).prod (stdLaw (Fin l))) :=
    (Qi.const_mul c).mono' (Fc.comp (Wc A B s)).aestronglyMeasurable (ae_of_all _ (hc s hs))
  have i1 := (I 1 (by simp)).integral_prod_left
  have i0 := (I 0 (by simp)).integral_prod_right
  have e := mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have w1 (p) : W A B 1 p = A *ᵥ p.1 := by simp [W]
  have w0 (p) : W A B 0 p = B *ᵥ p.2 := by simp [W]
  simp only [w1] at i1
  simp only [w0] at i0
  simp only [w1, w0] at e
  rw [integral_fun_fst (μ := stdLaw (Fin k)) (ν := stdLaw (Fin l)) (fun z => F (A *ᵥ z)),
    integral_fun_snd (μ := stdLaw (Fin k)) (ν := stdLaw (Fin l)) (fun z => F (B *ᵥ z))] at e
  simp only [integral_const, probReal_univ, one_smul] at i1 i0 e
  exact ⟨i1, i0, e⟩

end path

/-! ### Step 2: a product of decreasing cut-off functions -/

/-- A decreasing function that is `1` on `(-∞,0]` and `0` on `[δ,∞)`, with two bounded
continuous derivatives. -/
lemma step {δ : ℝ} (hδ : 0 < δ) : ∃ (f f' f'' : ℝ → ℝ) (K : ℝ),
    (∀ t, HasDerivAt f (f' t) t) ∧ (∀ t, HasDerivAt f' (f'' t) t) ∧ Continuous f'' ∧
    (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧ (∀ t ≤ 0, f t = 1) ∧ (∀ t, δ ≤ t → f t = 0) ∧
    (∀ t, f' t ≤ 0) ∧ (∀ t, |f' t| ≤ K) ∧ ∀ t, |f'' t| ≤ K := by
  let f : ℝ → ℝ := fun t => smoothTransition ((δ - t)/δ)
  have fC : ContDiff ℝ 2 f := smoothTransition.contDiff.comp (by fun_prop)
  have f1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1).1 fC).2.2
  have one (t) (ht : t ≤ 0) : f t = 1 := smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ hδ]; linarith)
  have zero (t) (ht : δ ≤ t) : f t = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have anti : Antitone f := fun a b h => smoothTransition.monotone (by gcongr)
  have cs : HasCompactSupport (deriv f) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := δ))
      fun t ht => ?_
    by_contra hn
    apply ht
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn | hn
    · have : f =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds hn] with y hy using one y (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have : f =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hn] with y hy using zero y (le_of_lt hy)
      rw [this.deriv_eq]; simp
  obtain ⟨K1, h1⟩ := f1.continuous.bounded_above_of_compact_support cs
  have c2 : Continuous (deriv (deriv f)) := f1.continuous_deriv le_rfl
  obtain ⟨K2, h2⟩ := c2.bounded_above_of_compact_support cs.deriv
  exact ⟨f, deriv f, deriv (deriv f), max K1 K2,
    fun t => (fC.differentiable two_ne_zero t).hasDerivAt,
    fun t => (f1.differentiable one_ne_zero t).hasDerivAt, c2,
    fun t => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, one, zero,
    fun t => anti.deriv_nonpos, fun t => (h1 t).trans (le_max_left _ _),
    fun t => (h2 t).trans (le_max_right _ _)⟩

section product
variable {f f' f'' : ℝ → ℝ} {K : ℝ}

/-- The second derivatives of `∏ φ(x_i - u_i)`. -/
def prodH (f f' f'' : ℝ → ℝ) (u : ι → ℝ) (i j : ι) (x : ι → ℝ) : ℝ :=
  if j = i then f'' (x i - u i) * ∏ m ∈ Finset.univ.erase i, f (x m - u m)
  else f' (x i - u i) * (f' (x j - u j) * ∏ m ∈ (Finset.univ.erase i).erase j, f (x m - u m))

lemma prodC2 (d1 : ∀ t, HasDerivAt f (f' t) t) (d2 : ∀ t, HasDerivAt f' (f'' t) t)
    (c2 : Continuous f'') (b : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (b1 : ∀ t, |f' t| ≤ K)
    (b2 : ∀ t, |f'' t| ≤ K) (u : ι → ℝ) :
    C2 (fun x => ∏ i, f (x i - u i))
      (fun i x => f' (x i - u i) * ∏ m ∈ Finset.univ.erase i, f (x m - u m))
      (prodH f f' f'' u) (K + K * K) := by
  have K0 := (abs_nonneg _).trans (b1 0)
  have fc : Continuous f := continuous_iff_continuousAt.2 fun t => (d1 t).continuousAt
  have fc' : Continuous f' := continuous_iff_continuousAt.2 fun t => (d2 t).continuousAt
  have P (s : Finset ι) (x : ι → ℝ) : |∏ m ∈ s, f (x m - u m)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun m _ => (b _).1)]
    exact Finset.prod_le_one₀ (fun m _ => (b _).1) fun m _ => (b _).2
  let pr (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have sh {g g' : ℝ → ℝ} (h : ∀ t, HasDerivAt g (g' t) t) (i : ι) (x : ι → ℝ) :
      HasFDerivAt (fun x : ι → ℝ => g (x i - u i)) (g' (x i - u i) • pr i) x :=
    (h (x i - u i)).comp_hasFDerivAt x ((pr i).hasFDerivAt.sub_const (u i))
  have pd (s : Finset ι) (x : ι → ℝ) : HasFDerivAt (fun x : ι → ℝ => ∏ m ∈ s, f (x m - u m))
      (∑ j ∈ s, (∏ m ∈ s.erase j, f (x m - u m)) • f' (x j - u j) • pr j) x :=
    HasFDerivAt.finsetProd (g := fun m (x : ι → ℝ) => f (x m - u m)) fun m _ => sh d1 m x
  refine ⟨fun x => ?_, fun i x => ?_, fun i j => ?_, fun i j x => ?_⟩
  · refine (pd Finset.univ x).congr_fderiv (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_smul, mul_comm]
  · refine ((sh d2 i x).mul (pd (Finset.univ.erase i) x)).congr_fderiv ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm, Finset.smul_sum]
    congr 1
    · simp only [prodH, ite_true, smul_smul]
      congr 1; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [prodH, ite_eq_right (Finset.ne_of_mem_erase hj), smul_smul]
      congr 1; ring
  · unfold prodH
    split_ifs
    · exact (by fun_prop : Continuous fun x : ι → ℝ => f'' (x i - u i)).mul
        (continuous_finsetProd _ fun m _ => by fun_prop)
    · exact (by fun_prop : Continuous fun x : ι → ℝ => f' (x i - u i)).mul
        ((by fun_prop : Continuous fun x : ι → ℝ => f' (x j - u j)).mul
        (continuous_finsetProd _ fun m _ => by fun_prop))
  · unfold prodH
    split_ifs
    · rw [abs_mul]
      calc _ ≤ K * 1 := by gcongr; exacts [b2 _, P _ x]
        _ ≤ _ := by nlinarith
    · rw [abs_mul, abs_mul]
      calc _ ≤ K * (K * 1) := by gcongr; exacts [b1 _, b1 _, P _ x]
        _ ≤ _ := by nlinarith

end product

omit [DecidableEq ι] in
lemma image {k : ℕ} (A : Matrix ι (Fin k) ℝ) {q : (ι → ℝ) → ℝ} (hq : Continuous q) :
    ∫ x, q x ∂((stdLaw (Fin k)).map fun z => 0 + A *ᵥ z) = ∫ z, q (A *ᵥ z) ∂stdLaw (Fin k) := by
  rw [integral_map (measurable_affine 0 A).aemeasurable hq.aestronglyMeasurable]
  simp

/-- Part (a) for laws, with the thresholds of the second vector moved by `δ`. -/
lemma slepianStep {C D : Matrix ι ι ℝ} {ν ρ : Measure (ι → ℝ)} (hν : IsGauss 0 C ν)
    (hρ : IsGauss 0 D ρ) (diag : ∀ i, C i i = D i i) (off : ∀ i j, C i j ≤ D i j) (u : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ν.real {x | ∀ i, x i ≤ u i} ≤ ρ.real {x | ∀ i, x i ≤ u i + δ} := by
  have := hν.prob
  have := hρ.prob
  obtain ⟨f, f', f'', K, d1, d2, c2, b, one, zero, neg, b1, b2⟩ := step hδ
  obtain ⟨k, -, A, hA, rfl⟩ := hν
  obtain ⟨l, -, B, hB, rfl⟩ := hρ
  have c := prodC2 d1 d2 c2 b b1 b2 u
  set F : (ι → ℝ) → ℝ := fun x => ∏ i, f (x i - u i) with hF
  have Fc : Continuous F := continuous_iff_continuousAt.2 fun x => (c.dF x).continuousAt
  have F0 (x) : 0 ≤ F x := Finset.prod_nonneg fun i _ => (b _).1
  have F1 (x) : F x ≤ 1 := Finset.prod_le_one₀ (fun i _ => (b _).1) fun i _ => (b _).2
  have key := (c.compare B A fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    rw [hA, hB]
    by_cases e : j = i
    · subst e; rw [diag, sub_self, zero_mul]
    · refine mul_nonneg (sub_nonneg.2 (off i j)) ?_
      simp only [prodH, ite_eq_right e]
      rw [← mul_assoc]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg _) (neg _))
        (Finset.prod_nonneg fun m _ => (b _).1)).2.2
  rw [← image A Fc, ← image B Fc] at key
  have m1 (v : ι → ℝ) : MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ v i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  have Fi (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] : Integrable F μ :=
    (integrable_const 1).mono' Fc.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (F0 x)]; exact F1 x)
  refine (?_ : _ ≤ _).trans (key.trans ?_)
  · rw [← integral_indicator_one (m1 u)]
    refine integral_mono ((integrable_const 1).indicator (m1 u)) (Fi _) fun x => ?_
    by_cases hx : x ∈ {x : ι → ℝ | ∀ i, x i ≤ u i}
    · rw [indicator_of_mem hx]
      have : F x = 1 := Finset.prod_eq_one fun i _ => one _ (sub_nonpos.2 (hx i))
      rw [this]; rfl
    · rw [indicator_of_notMem hx]; exact F0 x
  · rw [← integral_indicator_one (m1 fun i => u i + δ)]
    refine integral_mono (Fi _) ((integrable_const 1).indicator (m1 _)) fun x => ?_
    by_cases hx : x ∈ {x : ι → ℝ | ∀ i, x i ≤ u i + δ}
    · rw [indicator_of_mem hx]; exact F1 x
    · rw [indicator_of_notMem hx]
      have hx' : ∃ i, u i + δ < x i := by simpa using hx
      obtain ⟨i, hi⟩ := hx'
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (zero _ (by linarith))).le

/-- Part (a) for laws: `δ → 0`. -/
lemma slepianLaw {C D : Matrix ι ι ℝ} {ν ρ : Measure (ι → ℝ)} (hν : IsGauss 0 C ν)
    (hρ : IsGauss 0 D ρ) (diag : ∀ i, C i i = D i i) (off : ∀ i j, C i j ≤ D i j) (u : ι → ℝ) :
    ν.real {x | ∀ i, x i ≤ u i} ≤ ρ.real {x | ∀ i, x i ≤ u i} := by
  have := hρ.prob
  let δ : ℕ → ℝ := fun m => 1/((m:ℝ)+1)
  let S : ℕ → Set (ι → ℝ) := fun m => {x | ∀ i, x i ≤ u i + δ m}
  have δ0 (m) : 0 < δ m := by simp only [δ]; positivity
  have δa : Antitone δ := fun a b h => one_div_le_one_div_of_le (by positivity)
    (by have : (a:ℝ) ≤ b := by exact_mod_cast h
        linarith)
  have δt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have Sm (m) : MeasurableSet (S m) := by
    simp only [S]
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  have cap : ⋂ m, S m = {x | ∀ i, x i ≤ u i} := by
    ext x
    simp only [mem_iInter, S, mem_ofPred_eq]
    refine ⟨fun h i => ?_, fun h m i => (h i).trans (by linarith [δ0 m])⟩
    refine ge_of_tendsto' (by simpa using δt.const_add (u i)) fun m => h m i
  have t := tendsto_measure_iInter_atTop (μ := ρ) (s := S) (fun m => (Sm m).nullMeasurableSet)
    (fun a b h x hx i => (hx i).trans (by linarith [δa h])) ⟨0, measure_ne_top _ _⟩
  rw [cap] at t
  have t' := (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp t
  exact ge_of_tendsto' t' fun m => slepianStep hν hρ diag off u (δ0 m)

/-! ### Step 3: the smooth maximum -/

section smoothMax
variable [Nonempty ι]

omit [DecidableEq ι] in
/-- `S(x) = ∑ exp(β x_i)`. -/
lemma Spos (β : ℝ) (x : ι → ℝ) : 0 < ∑ i, rexp (β * x i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- The weights `p_i`. -/
noncomputable def pw (β : ℝ) (i : ι) (x : ι → ℝ) : ℝ := rexp (β * x i) / ∑ l, rexp (β * x l)

omit [DecidableEq ι] in
lemma pw_sum (β : ℝ) (x : ι → ℝ) : ∑ i, pw β i x = 1 := by
  simp only [pw]
  rw [← Finset.sum_div, div_self (Spos β x).ne']

omit [DecidableEq ι] in
lemma pw_nonneg (β : ℝ) (i : ι) (x : ι → ℝ) : 0 ≤ pw β i x :=
  div_nonneg (exp_nonneg _) (Spos β x).le

omit [DecidableEq ι] in
lemma pw_le (β : ℝ) (i) (x : ι → ℝ) : pw β i x ≤ 1 := by
  rw [← pw_sum β x]
  exact Finset.single_le_sum (f := fun i => pw β i x) (fun i _ => pw_nonneg β i x)
    (Finset.mem_univ i)

lemma maxC2 {β : ℝ} (hβ : 0 < β) : C2 (ι := ι) (fun x => 1/β * Real.log (∑ i, rexp (β * x i)))
    (pw β) (fun i j x => β * ((if j = i then pw β i x else 0) - pw β i x * pw β j x)) (β * 2) := by
  let pr (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  have ed (i : ι) (x : ι → ℝ) : HasFDerivAt (fun x : ι → ℝ => rexp (β * x i))
      ((β * rexp (β * x i)) • pr i) x :=
    (((pr i).hasFDerivAt (x := x)).const_mul β).exp.congr_fderiv (by
      rw [smul_smul, mul_comm]; rfl)
  have sd (x : ι → ℝ) : HasFDerivAt (fun x : ι → ℝ => ∑ i, rexp (β * x i))
      (∑ i, (β * rexp (β * x i)) • pr i) x := HasFDerivAt.fun_sum fun i _ => ed i x
  have pc (i : ι) : Continuous (pw β i) := by
    exact Continuous.div (by fun_prop) (continuous_finsetSum _ fun l _ => by fun_prop)
      fun x => (Spos β x).ne'
  refine ⟨fun x => ?_, fun i x => ?_, fun i j => ?_, fun i j x => ?_⟩
  · refine (((sd x).log (Spos β x).ne').const_mul (1/β)).congr_fderiv ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    have := (Spos β x).ne'
    simp only [pw]; field_simp
  · have S0 := (Spos β x).ne'
    have h := (ed i x).mul ((hasDerivAt_inv S0).comp_hasFDerivAt x (sd x))
    refine HasFDerivAt.congr_fderiv (f := pw β i) h ?_
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    have e1 : ∑ j, β * (if j = i then pw β i x else 0) *
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) v = β * pw β i x * v i := by
      simp
    rw [e1, Function.comp_apply]
    have e2 : ∑ j, β * (pw β i x * pw β j x) *
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) v
        = pw β i x * (∑ l, rexp (β * x l))⁻¹ * ∑ j, β * rexp (β * x j) * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pw, ContinuousLinearMap.proj_apply]; ring
    rw [e2]
    simp only [pr, ContinuousLinearMap.proj_apply, pw]
    generalize ∑ j, β * rexp (β * x j) * v j = T
    generalize (∑ l, rexp (β * x l)) = S at *
    field_simp
    ring
  · have := pc i
    have := pc j
    split_ifs <;> fun_prop
  · have a1 := pw_nonneg β i x
    have a2 := pw_le β i x
    have a3 := pw_nonneg β j x
    have a4 := pw_le β j x
    have a5 : pw β i x * pw β j x ≤ 1 := (mul_le_mul a2 a4 a3 zero_le_one).trans_eq (one_mul 1)
    have a6 := mul_nonneg a1 a3
    rw [abs_mul, abs_of_pos hβ]
    gcongr
    rw [abs_le]
    split_ifs <;> constructor <;> linarith

omit [DecidableEq ι] in
lemma maxBounds {β : ℝ} (hβ : 0 < β) (x : ι → ℝ) :
    (⨆ i, x i) ≤ 1/β * Real.log (∑ i, rexp (β * x i)) ∧
    1/β * Real.log (∑ i, rexp (β * x i)) ≤ (⨆ i, x i) + 1/β * Real.log (Fintype.card ι) := by
  have bd : BddAbove (range x) := (finite_range x).bddAbove
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← hi, one_div, le_inv_mul_iff₀ hβ, Real.le_log_iff_exp_le (Spos β x)]
    exact Finset.single_le_sum (f := fun i => rexp (β * x i)) (fun i _ => exp_nonneg _)
      (Finset.mem_univ i)
  · have c0 : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have : ∑ i, rexp (β * x i) ≤ Fintype.card ι * rexp (β * ⨆ i, x i) := by
      refine (Finset.sum_le_card_nsmul _ _ (rexp (β * ⨆ i, x i)) fun i _ => ?_).trans_eq (by simp)
      apply Real.exp_le_exp.2
      gcongr
      exact le_ciSup bd i
    have l := Real.log_le_log (Spos β x) this
    rw [Real.log_mul c0.ne' (exp_pos _).ne', Real.log_exp] at l
    calc _ ≤ 1/β * (Real.log (Fintype.card ι) + β * ⨆ i, x i) := by gcongr
      _ = _ := by field_simp; ring

omit [DecidableEq ι] in
lemma supCont : Continuous fun x : ι → ℝ => ⨆ i, x i := by
  have : (fun x : ι → ℝ => ⨆ i, x i)
      = fun x : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty fun i => x i := by
    ext x; exact (Finset.sup'_univ_eq_ciSup _).symm
  rw [this]
  exact Continuous.finset_sup'_apply _ fun i _ => continuous_apply i

omit [DecidableEq ι] in
lemma supAbs (x : ι → ℝ) : |⨆ i, x i| ≤ ‖x‖ := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := x)
  rw [← hi]; exact norm_le_pi_norm x i

omit [DecidableEq ι] in
/-- The maximum of the coordinates of a Gaussian vector is integrable. -/
lemma supInt {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (hν : IsGauss 0 C ν) :
    Integrable (fun x : ι → ℝ => ⨆ i, x i) ν := by
  obtain ⟨k, -, A, -, rfl⟩ := hν
  rw [integrable_map_measure supCont.aestronglyMeasurable (by fun_prop)]
  refine (piNorm.const_mul ‖lin A‖).mono' (supCont.comp
    (continuous_const.add (lin A).continuous)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have := (lin A).le_opNorm z
  have h2 := supLe z
  refine (supAbs _).trans ?_
  change ‖0 + lin A z‖ ≤ _
  rw [zero_add]
  exact this.trans (by gcongr)

/-- Part (b) for laws. -/
lemma ferniqueLaw {C D : Matrix ι ι ℝ} {ν ρ : Measure (ι → ℝ)} (hν : IsGauss 0 C ν)
    (hρ : IsGauss 0 D ρ)
    (h : ∀ i j, D i i + D j j - 2 * D i j ≤ C i i + C j j - 2 * C i j) :
    ∫ x, (⨆ i, x i) ∂ρ ≤ ∫ x, (⨆ i, x i) ∂ν := by
  have iν := supInt hν
  have iρ := supInt hρ
  have := hν.prob
  have := hρ.prob
  obtain ⟨k, -, A, hA, rfl⟩ := hν
  obtain ⟨l, -, B, hB, rfl⟩ := hρ
  have each {β : ℝ} (hβ : 0 < β) : ∫ x, (⨆ i, x i) ∂((stdLaw (Fin l)).map fun z => 0 + B *ᵥ z)
      ≤ ∫ x, (⨆ i, x i) ∂((stdLaw (Fin k)).map fun z => 0 + A *ᵥ z)
        + 1/β * Real.log (Fintype.card ι) := by
    have c := maxC2 (ι := ι) hβ
    set F : (ι → ℝ) → ℝ := fun x => 1/β * Real.log (∑ i, rexp (β * x i)) with hF
    have Fc : Continuous F := continuous_iff_continuousAt.2 fun x => (c.dF x).continuousAt
    obtain ⟨i1, i0, key⟩ := c.compare A B fun x => by
      rw [hA, hB]
      set p := fun i => pw β i x
      have p1 : ∑ i, p i = 1 := pw_sum β x
      set M := fun i j => C i j - D i j
      have e : ∑ i, ∑ j, (C i j - D i j) * (β * ((if j = i then p i else 0) - p i * p j))
          = β/2 * ∑ i, ∑ j, p i * p j * (M i i + M j j - 2 * M i j) := by
        have a1 : ∑ i, ∑ j, p i * p j * M i i = ∑ i, M i i * p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc _ = p i * M i i * ∑ j, p j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = _ := by rw [p1]; ring
        have a2 : ∑ i, ∑ j, p i * p j * M j j = ∑ i, M i i * p i := by
          rw [Finset.sum_comm, ← a1]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have a3 : ∑ i, ∑ j, M i j * (β * ((if j = i then p i else 0) - p i * p j))
            = β * ∑ i, M i i * p i - β * ∑ i, ∑ j, p i * p j * M i j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · simp; ring
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        change ∑ i, ∑ j, M i j * _ = _
        rw [a3]
        have a4 : ∑ i, ∑ j, p i * p j * (M i i + M j j - 2 * M i j)
            = ∑ i, ∑ j, p i * p j * M i i + ∑ i, ∑ j, p i * p j * M j j
              - 2 * ∑ i, ∑ j, p i * p j * M i j := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [a4, a1, a2]; ring
      change 0 ≤ ∑ i, ∑ j, (C i j - D i j) * (β * ((if j = i then p i else 0) - p i * p j))
      rw [e]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (pw_nonneg β i x) (pw_nonneg β j x)) ?_)
      have := h i j
      simp only [M]; linarith
    rw [← image A Fc, ← image B Fc] at key
    have I {m : ℕ} (T : Matrix ι (Fin m) ℝ) (i : Integrable (fun z => F (T *ᵥ z)) (stdLaw (Fin m))) :
        Integrable F ((stdLaw (Fin m)).map fun z => 0 + T *ᵥ z) := by
      rw [integrable_map_measure Fc.aestronglyMeasurable (by fun_prop)]
      simpa [Function.comp_def] using i
    calc _ ≤ ∫ x, F x ∂((stdLaw (Fin l)).map fun z => 0 + B *ᵥ z) :=
          integral_mono iρ (I B i0) fun x => (maxBounds hβ x).1
      _ ≤ ∫ x, F x ∂((stdLaw (Fin k)).map fun z => 0 + A *ᵥ z) := key
      _ ≤ ∫ x, ((⨆ i, x i) + 1/β * Real.log (Fintype.card ι))
            ∂((stdLaw (Fin k)).map fun z => 0 + A *ᵥ z) :=
          integral_mono (I A i1) (iν.add (integrable_const _)) fun x => (maxBounds hβ x).2
      _ = _ := by rw [integral_add iν (integrable_const _)]; simp
  have t : Tendsto (fun m : ℕ => ∫ x, (⨆ i, x i) ∂((stdLaw (Fin k)).map fun z => 0 + A *ᵥ z)
      + 1/((m:ℝ)+1) * Real.log (Fintype.card ι)) atTop
      (𝓝 (∫ x, (⨆ i, x i) ∂((stdLaw (Fin k)).map fun z => 0 + A *ᵥ z))) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (Real.log (Fintype.card ι))).const_add
      (∫ x, (⨆ i, x i) ∂((stdLaw (Fin k)).map fun z => 0 + A *ᵥ z))
  exact ge_of_tendsto' t fun m => each (by positivity)

end smoothMax

omit [DecidableEq ι] in
/-- The covariances of a Gaussian vector with mean `0`. -/
lemma moments {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (hν : IsGauss 0 C ν) (i j : ι) :
    Integrable (fun x : ι → ℝ => x i * x j) ν ∧ ∫ x, x i * x j ∂ν = C i j := by
  obtain ⟨k, -, A, rfl, rfl⟩ := hν
  have c : Continuous fun x : ι → ℝ => x i * x j := by fun_prop
  have e (z : Fin k → ℝ) : (A *ᵥ z) i * (A *ᵥ z) j
      = ∑ a, ∑ b, A i a * A j b * (z a * z b) := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have ii (a b : Fin k) : Integrable (fun z : Fin k → ℝ => z a * z b) (stdLaw (Fin k)) :=
    MemLp.integrable_mul (p := 2) (q := 2) (by simpa using std_memLp a 2)
      (by simpa using std_memLp b 2)
  constructor
  · rw [integrable_map_measure c.aestronglyMeasurable (by fun_prop)]
    simp only [Function.comp_def, zero_add, e]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (ii a b).const_mul _
  · rw [image A c]
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (ii a b).const_mul _]
    simp_rw [integral_finsetSum _ fun b _ => (ii _ b).const_mul _, integral_const_mul, std_cov]
    simp [Matrix.mul_apply]

omit [DecidableEq ι] in
/-- `E (X_i - X_j)²` from the covariances. -/
lemma difference {C : Matrix ι ι ℝ} {ν : Measure (ι → ℝ)} (hν : IsGauss 0 C ν) (i j : ι) :
    ∫ x, (x i - x j)^2 ∂ν = C i i + C j j - 2 * C i j := by
  have e (x : ι → ℝ) : (x i - x j)^2 = x i * x i + x j * x j - 2 * (x i * x j) := by ring
  simp_rw [e]
  have i1 : Integrable (fun x : ι → ℝ => x i * x i + x j * x j) ν :=
    (moments hν i i).1.add (moments hν j j).1
  rw [integral_sub i1 ((moments hν i j).1.const_mul 2),
    integral_add (moments hν i i).1 (moments hν j j).1, integral_const_mul, (moments hν i i).2,
    (moments hν j j).2, (moments hν i j).2]

/-- `prob.gaussian.slepian.proof`. Let `X` and `Y` be Gaussian vectors with mean `0`, each on
its own probability space, with coordinates numbered by a finite nonempty set (for example
`Fin n` with `n ≥ 1`); the covariance matrices may be singular.
(a) If the variances agree and `E X_i X_j ≤ E Y_i Y_j`, then
`P(X_i ≤ u_i for all i) ≤ P(Y_i ≤ u_i for all i)` for all thresholds, and
`P(max X_i > u) ≥ P(max Y_i > u)` for all `u`.
(b) If `E (X_i - X_j)² ≥ E (Y_i - Y_j)²` for all `i, j`, then `E max X_i ≥ E max Y_i`; both
maxima are integrable. -/
theorem slepian [Nonempty ι] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}
    (mX : AEMeasurable X P) (mY : AEMeasurable Y P') {C D : Matrix ι ι ℝ}
    (hX : IsGauss 0 C (P.map X)) (hY : IsGauss 0 D (P'.map Y)) :
    ((∀ i, ∫ ω, X ω i^2 ∂P = ∫ ω, Y ω i^2 ∂P') →
      (∀ i j, ∫ ω, X ω i * X ω j ∂P ≤ ∫ ω, Y ω i * Y ω j ∂P') →
      (∀ u : ι → ℝ, P.real {ω | ∀ i, X ω i ≤ u i} ≤ P'.real {ω | ∀ i, Y ω i ≤ u i}) ∧
      ∀ u : ℝ, P'.real {ω | u < ⨆ i, Y ω i} ≤ P.real {ω | u < ⨆ i, X ω i}) ∧
    ((∀ i j, ∫ ω, (Y ω i - Y ω j)^2 ∂P' ≤ ∫ ω, (X ω i - X ω j)^2 ∂P) →
      Integrable (fun ω => ⨆ i, X ω i) P ∧ Integrable (fun ω => ⨆ i, Y ω i) P' ∧
      ∫ ω, (⨆ i, Y ω i) ∂P' ≤ ∫ ω, (⨆ i, X ω i) ∂P) := by
  have tX {q : (ι → ℝ) → ℝ} (hq : Continuous q) : ∫ ω, q (X ω) ∂P = ∫ x, q x ∂(P.map X) :=
    (integral_map mX hq.aestronglyMeasurable).symm
  have tY {q : (ι → ℝ) → ℝ} (hq : Continuous q) : ∫ ω, q (Y ω) ∂P' = ∫ x, q x ∂(P'.map Y) :=
    (integral_map mY hq.aestronglyMeasurable).symm
  have pX (i j) : ∫ ω, X ω i * X ω j ∂P = C i j := by
    rw [tX (q := fun x => x i * x j) (by fun_prop), (moments hX i j).2]
  have pY (i j) : ∫ ω, Y ω i * Y ω j ∂P' = D i j := by
    rw [tY (q := fun x => x i * x j) (by fun_prop), (moments hY i j).2]
  constructor
  · intro var cov
    have diag (i) : C i i = D i i := by
      rw [← pX, ← pY]; simpa [sq] using var i
    have off (i j) : C i j ≤ D i j := by rw [← pX, ← pY]; exact cov i j
    have ms (u : ι → ℝ) : MeasurableSet {x : ι → ℝ | ∀ i, x i ≤ u i} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
    have a (u : ι → ℝ) :
        P.real {ω | ∀ i, X ω i ≤ u i} ≤ P'.real {ω | ∀ i, Y ω i ≤ u i} := by
      have := slepianLaw hX hY diag off u
      rwa [map_measureReal_apply_of_aemeasurable mX (ms u),
        map_measureReal_apply_of_aemeasurable mY (ms u)] at this
    refine ⟨a, fun u => ?_⟩
    have PX : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff mX).1 hX.prob
    have PY : IsProbabilityMeasure P' :=
      (Measure.isProbabilityMeasure_map_iff mY).1 hY.prob
    have co {x : ι → ℝ} : u < ⨆ i, x i ↔ ¬ ∀ i, x i ≤ u := by
      rw [← not_le, ciSup_le_iff (finite_range x).bddAbove]
    have nX : NullMeasurableSet {ω | ∀ i, X ω i ≤ u} P := mX.nullMeasurable (ms fun _ => u)
    have nY : NullMeasurableSet {ω | ∀ i, Y ω i ≤ u} P' := mY.nullMeasurable (ms fun _ => u)
    have eX : {ω | u < ⨆ i, X ω i} = {ω | ∀ i, X ω i ≤ u}ᶜ := by ext ω; exact co
    have eY : {ω | u < ⨆ i, Y ω i} = {ω | ∀ i, Y ω i ≤ u}ᶜ := by ext ω; exact co
    rw [eX, eY, probReal_compl_eq_one_sub₀ nX, probReal_compl_eq_one_sub₀ nY]
    linarith [a fun _ => u]
  · intro h
    refine ⟨(integrable_map_measure supCont.aestronglyMeasurable mX).1 (supInt hX),
      (integrable_map_measure supCont.aestronglyMeasurable mY).1 (supInt hY), ?_⟩
    rw [tX (q := fun x => ⨆ i, x i) supCont, tY (q := fun x => ⨆ i, x i) supCont]
    refine ferniqueLaw hX hY fun i j => ?_
    have := h i j
    rwa [tX (q := fun x => (x i - x j)^2) (by fun_prop),
      tY (q := fun x => (x i - x j)^2) (by fun_prop), difference hX, difference hY] at this

end Arche.Lessons.GaussianVectors.Slepian
