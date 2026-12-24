import Arche.Lessons.Brownian.UnitInterval
import Arche.Lessons.Brownian.Shared
import Mathlib.Probability.Independence.InfinitePi

/-! Existence of Brownian motion: step 4 and the statement of `prob.brownian.construction`. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Construction
open GaussianVectors Gaussian Midpoints Interpolation UnitInterval Shared

/-! ### The probability space -/

/-- The infinite product of copies of `ℝ` with the standard normal distribution. -/
noncomputable def base : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure base := by unfold base; infer_instance

/-- The coordinates are independent standard normal variables. -/
theorem normals : Normals (fun d (ω : ℕ × ℕ → ℝ) => ω d) base where
  measurable d := measurable_pi_apply d
  independent := iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => gaussianReal 0 1)
    (X := fun _ x => x) fun _ => measurable_id
  law d := (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1) d).map_eq

/-! ### Step 4: independent copies -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The sum of two independent Gaussian vectors is Gaussian. -/
theorem add_of_indepFun {ι : Type*} [Fintype ι] {X Y : Ω → ι → ℝ} (hX : IsGaussianVector X P)
    (hY : IsGaussianVector Y P) (h : IndepFun X Y P) :
    IsGaussianVector (fun ω i => X ω i + Y ω i) P := by
  classical
  have := hX.isProbabilityMeasure
  have mX := hX.aemeasurable
  have mY := hY.aemeasurable
  have mE : Measurable fun p : (ι → ℝ) × (ι → ℝ) => Sum.elim p.1 p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have pair : IsGaussianVector (fun ω => Sum.elim (X ω) (Y ω)) P := by
    obtain ⟨_, k, A, hA⟩ := isGaussianVector_prod hX hY
    refine ⟨mE.comp_aemeasurable (mX.prodMk mY), k, A, ?_⟩
    rw [← hA]
    have e1 : P.map (fun ω => Sum.elim (X ω) (Y ω)) =
        (P.map fun ω => (X ω, Y ω)).map fun p => Sum.elim p.1 p.2 :=
      (AEMeasurable.map_map_of_aemeasurable mE.aemeasurable (mX.prodMk mY)).symm
    have e2 : (P.prod P).map (fun p => Sum.elim (X p.1) (Y p.2)) =
        ((P.prod P).map fun p => (X p.1, Y p.2)).map fun p => Sum.elim p.1 p.2 :=
      (AEMeasurable.map_map_of_aemeasurable mE.aemeasurable
        (mX.comp_fst.prodMk mY.comp_snd)).symm
    rw [e1, e2, (indepFun_iff_map_prod_eq_prod_map_map mX mY).1 h]
    congr 1
    exact Measure.map_prod_map_of_aemeasurable _ _ mX mY
  refine (pair.mulVec (fromCols 1 1)).congr (ae_of_all _ fun ω => ?_)
  ext i
  simp [fromCols_mulVec]

/-- `B_t = B_1⁽⁰⁾ + ⋯ + B_1⁽ᵏ⁻¹⁾ + B⁽ᵏ⁾_{t-k}` for `k ≤ t ≤ k+1`, written with the parts
`cut t i` of `[0, t]` in the intervals `[i, i+1]`; see `glue_eq`. -/
noncomputable def glue (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : ℕ → Ω) : ℝ :=
  ∑ i ∈ Finset.range (⌊t⌋₊ + 1), B (cut t i) (ω i)

section Glue
variable {B : ℝ≥0 → Ω → ℝ}

theorem glue_sum (h : IsBrownianOnUnit B P) {t : ℝ≥0} {N : ℕ} (ht : t ≤ N) (ω : ℕ → Ω) :
    glue B t ω = ∑ i ∈ Finset.range N, B (cut t i) (ω i) := by
  have ext {M K : ℕ} (hM : t ≤ M) (hK : M ≤ K) : ∑ i ∈ Finset.range M, B (cut t i) (ω i) =
      ∑ i ∈ Finset.range K, B (cut t i) (ω i) := by
    refine Finset.sum_subset (Finset.range_mono hK) fun i _ hi => ?_
    have : (M : ℝ≥0) ≤ i := by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hi)
    rw [cut_zero (hM.trans this), h.zero]
  have h1 : t ≤ (⌊t⌋₊ + 1 : ℕ) := by push_cast; exact (Nat.lt_floor_add_one t).le
  rw [glue, ext h1 (le_max_left _ N), ext ht (le_max_right (⌊t⌋₊ + 1) N)]

/-- The formula of the prose. -/
theorem glue_eq (h : IsBrownianOnUnit B P) {t : ℝ≥0} {k : ℕ} (h1 : (k : ℝ≥0) ≤ t)
    (h2 : t ≤ (k + 1 : ℕ)) (ω : ℕ → Ω) :
    glue B t ω = ∑ i ∈ Finset.range k, B 1 (ω i) + B (t - k) (ω k) := by
  rw [glue_sum h h2, Finset.sum_range_succ, cut_mid h2]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cut_one (le_trans (by exact_mod_cast Finset.mem_range.1 hi) h1)]

variable [IsProbabilityMeasure P]

/-- The measure on the infinite product, whose coordinates carry the independent copies. -/
noncomputable abbrev copies (P : Measure Ω) [IsProbabilityMeasure P] : Measure (ℕ → Ω) :=
  Measure.infinitePi fun _ => P

theorem eval_copy (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) :
    MeasurePreserving (fun ω : ℕ → Ω => ω k) (copies P) P :=
  measurePreserving_eval_infinitePi (fun _ => P) k

theorem gaussian_copy {ι : Type*} [Finite ι] {X : Ω → ι → ℝ} (hX : IsGaussianVector X P) (k : ℕ) :
    IsGaussianVector (fun ω : ℕ → Ω => X (ω k)) (copies P) := by
  have e := eval_copy P k
  have m : AEMeasurable X ((copies P).map fun ω => ω k) := by rw [e.map_eq]; exact hX.aemeasurable
  obtain ⟨mX, n, A, hA⟩ := hX
  refine ⟨m.comp_measurable e.measurable, n, A, ?_⟩
  rw [← hA]
  conv_rhs => rw [← e.map_eq]
  exact (AEMeasurable.map_map_of_aemeasurable m e.aemeasurable).symm

/-- The path is continuous: this is the prose's "This is continuous". -/
theorem glue_continuous (h : IsBrownianOnUnit B P) :
    ∀ᵐ ω ∂copies P, Continuous fun t => glue B t ω := by
  have all : ∀ᵐ ω ∂copies P, ∀ k, ContinuousOn (fun t => B t (ω k)) (Set.Iic 1) :=
    ae_all_iff.2 fun k => (eval_copy P k).quasiMeasurePreserving.ae h.continuous
  filter_upwards [all] with ω hω
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have c : Continuous fun t => ∑ i ∈ Finset.range N, B (cut t i) (ω i) :=
    continuous_finsetSum _ fun i _ =>
      (hω i).comp_continuous (continuous_cut i) fun x => cut_le x i
  refine c.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds hN] with s hs using (glue_sum h hs.le ω).symm

theorem glue_gaussian (h : IsBrownianOnUnit B P) {m : ℕ} (t : Fin m → ℝ≥0) :
    IsGaussianVector (fun ω i => glue B (t i) ω) (copies P) := by
  -- the block of the `k`-th copy
  let X (k : ℕ) (ω : ℕ → Ω) (i : Fin m) : ℝ := B (cut (t i) k) (ω k)
  have mX0 (k : ℕ) : Measurable fun (ω : Ω) (i : Fin m) => B (cut (t i) k) ω :=
    measurable_pi_iff.2 fun i => h.measurable _
  have mX (k : ℕ) : Measurable (X k) := (mX0 k).comp (measurable_pi_apply k)
  have ind : iIndepFun X (copies P) := iIndepFun_infinitePi (P := fun _ : ℕ => P)
    (X := fun k ω i => B (cut (t i) k) ω) mX0
  have gX (k : ℕ) : IsGaussianVector (X k) (copies P) :=
    gaussian_copy (h.gaussian m (fun i => cut (t i) k) fun i => cut_le _ _) k
  have sum (N : ℕ) : IsGaussianVector (∑ k ∈ Finset.range N, X k) (copies P) := by
    induction N with
    | zero =>
      refine ((gX 0).mulVec (0 : Matrix (Fin m) (Fin m) ℝ)).congr (ae_of_all _ fun ω => ?_)
      simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact add_of_indepFun ih (gX N)
        (ind.indepFun_finsetSum_of_notMem mX (by simp))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, t i ≤ N := by
    obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, t i)
    exact ⟨N, fun i => (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans hN⟩
  refine (sum N).congr (ae_of_all _ fun ω => ?_)
  ext i
  refine Eq.trans ?_ (glue_sum h (hN i) ω).symm
  simp [X, Finset.sum_apply]

/-- The covariances: different copies contribute `0`, and the `i`-th copy contributes the length of
the part of `[0, min(s,t)]` in `[i, i+1]`. -/
theorem glue_covariance (h : IsBrownianOnUnit B P) (s t : ℝ≥0) :
    ∫ ω, glue B s ω * glue B t ω ∂copies P = min s t := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max s t)
  have hs := (le_max_left s t).trans hN
  have ht := (le_max_right s t).trans hN
  have g1 (u : ℝ≥0) (hu : u ≤ 1) : IsGaussianVector (fun ω (_ : Fin 1) => B u ω) P :=
    h.gaussian 1 (fun _ => u) fun _ => hu
  have l (u : ℝ≥0) (k : ℕ) : MemLp (fun ω : ℕ → Ω => B (cut u k) (ω k)) 2 (copies P) :=
    (gaussian_copy (g1 _ (cut_le u k)) k).memLp 0
  have hint (i j : ℕ) : Integrable (fun ω : ℕ → Ω => B (cut s i) (ω i) * B (cut t j) (ω j))
      (copies P) := (l s i).integrable_mul (l t j)
  have term (i j : ℕ) : ∫ ω, B (cut s i) (ω i) * B (cut t j) (ω j) ∂copies P =
      if i = j then ((cut (min s t) i : ℝ≥0) : ℝ) else 0 := by
    split_ifs with hij
    · subst hij
      rw [← cut_min, ← h.covariance _ _ (cut_le s i) (cut_le t i)]
      have m : AEStronglyMeasurable (fun ω => B (cut s i) ω * B (cut t i) ω) P :=
        ((h.measurable _).mul (h.measurable _)).aestronglyMeasurable
      have e := eval_copy P i
      conv_rhs => rw [← e.map_eq]
      exact (integral_map e.aemeasurable (by rwa [e.map_eq])).symm
    · have ind : iIndepFun (fun (k : ℕ) (ω : ℕ → Ω) => ω k) (copies P) :=
        iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ x => x) fun _ => measurable_id
      have i1 := (ind.indepFun hij).comp (h.measurable (cut s i)) (h.measurable (cut t j))
      have i2 := i1.integral_fun_mul_eq_mul_integral (l s i).aestronglyMeasurable
        (l t j).aestronglyMeasurable
      have i3 := mean_zero (gaussian_copy (g1 _ (cut_le s i)) i) 0
      simp only [Function.comp] at i2
      rw [i2, i3, zero_mul]
  simp_rw [glue_sum h hs, glue_sum h ht, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have inner (i : ℕ) (hi : i ∈ Finset.range N) :
      ∫ ω, ∑ j ∈ Finset.range N, B (cut s i) (ω i) * B (cut t j) (ω j) ∂copies P =
        ((cut (min s t) i : ℝ≥0) : ℝ) := by
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.sum_congr rfl fun j _ => term i j,
      Finset.sum_ite_eq, ite_eq_left hi]
  rw [Finset.sum_congr rfl inner, ← NNReal.coe_sum, sum_cut ((min_le_left s t).trans hs),
    NNReal.coe_min]

/-- Step 4: independent copies of a Brownian motion on `[0,1]` give one on `[0,∞)`. -/
theorem isBrownian_glue (h : IsBrownianOnUnit B P) : IsBrownian (glue B) (copies P) := by
  refine isBrownian_iff.2 ⟨fun t => ?_, fun ω => ?_, glue_continuous h,
    fun m t => glue_gaussian h t, glue_covariance h⟩
  · exact Finset.measurable_fun_sum _ fun i _ => (h.measurable _).comp (measurable_pi_apply i)
  · rw [glue_sum h (N := 0) (by simp)]; simp

end Glue

/-- `prob.brownian.construction.proof`: a Brownian motion exists. -/
theorem construction : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsBrownian B P :=
  ⟨_, _, copies base, _, inferInstance, isBrownian_glue (isBrownianOnUnit normals)⟩

end Arche.Lessons.Brownian.Construction
