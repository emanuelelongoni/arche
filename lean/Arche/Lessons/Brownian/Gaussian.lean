import Arche.Lessons.Brownian.GaussianVectors

/-! Uncorrelated parts of a Gaussian vector are independent, and limits in mean square of Gaussian
vectors are Gaussian: `prob.brownian.gaussian.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal BoundedContinuousFunction MatrixOrder

namespace Arche.Lessons.Brownian.Gaussian
open GaussianVectors

variable {Ω Ω' ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-! ### Part (b) -/

theorem measurable_elim : Measurable fun p : (ι → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2 :=
  measurable_pi_iff.2 fun i => by
    cases i
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

/-- Independent Gaussian vectors form a Gaussian vector, with a block matrix. -/
theorem isGaussianVector_prod {X : Ω → ι → ℝ} {Y : Ω' → κ → ℝ} (hX : IsGaussianVector X P)
    (hY : IsGaussianVector Y P') :
    IsGaussianVector (fun p : Ω × Ω' => Sum.elim (X p.1) (Y p.2)) (P.prod P') := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  obtain ⟨mX, k, A, eA⟩ := hX
  obtain ⟨mY, m, B, eB⟩ := hY
  refine isGaussianVector_of_map (measurable_elim.comp_aemeasurable
    (mX.comp_fst.prodMk mY.comp_snd)) (fromBlocks A 0 0 B) ?_
  have e1 : (P.prod P').map (fun p => Sum.elim (X p.1) (Y p.2)) =
      ((P.map X).prod (P'.map Y)).map fun p => Sum.elim p.1 p.2 := by
    rw [Measure.map_prod_map_of_aemeasurable _ _ mX mY, AEMeasurable.map_map_of_aemeasurable
      measurable_elim.aemeasurable (f := Prod.map X Y) (mX.comp_fst.prodMk mY.comp_snd)]
    rfl
  have h := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin m => ℝ)
    (fun _ => gaussianReal 0 1)).map_eq
  rw [e1, eA, eB, Measure.map_prod_map _ _ (measurable_mulVec A) (measurable_mulVec B),
    Measure.map_map measurable_elim ((measurable_mulVec A).prodMap (measurable_mulVec B))]
  refine (congrArg (Measure.map _) h.symm).trans ?_
  rw [Measure.map_map (measurable_elim.comp ((measurable_mulVec A).prodMap (measurable_mulVec B)))
    (MeasurableEquiv.measurable _)]
  congr 1
  ext z i
  cases i <;> simp [Matrix.mulVec, dotProduct, MeasurableEquiv.sumPiEquivProdPi]

theorem mean_zero {X : Ω → ι → ℝ} (hX : IsGaussianVector X P) (i : ι) : ∫ ω, X ω i ∂P = 0 := by
  obtain ⟨mX, k, A, e⟩ := hX
  have h1 : ∫ ω, X ω i ∂P = ∫ x, x i ∂P.map X :=
    (integral_map (f := fun x : ι → ℝ => x i) mX (coord_aesm _ i)).symm
  rw [h1, e, integral_map (f := fun x : ι → ℝ => x i) (measurable_mulVec A).aemeasurable
    (coord_aesm _ i)]
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum _ fun j _ => ((std_memLp j).integrable (by simp)).const_mul _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul]
  have := integral_comp_eval (μ := fun _ : Fin k => gaussianReal 0 1) (i := j)
    (f := fun x : ℝ => x) (by fun_prop)
  rw [this]
  simp

/-- `prob.brownian.gaussian` (b): the parts `X` and `Y` of a Gaussian vector are independent when all
covariances `E(X_i Y_j)` are zero. -/
theorem independent [Fintype ι] [Fintype κ] {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (h : IsGaussianVector (fun ω => Sum.elim (X ω) (Y ω)) P)
    (h0 : ∀ i j, ∫ ω, X ω i * Y ω j ∂P = 0) : IndepFun X Y P := by
  have := h.isProbabilityMeasure
  have hX : IsGaussianVector X P := h.comp Sum.inl
  have hY : IsGaussianVector Y P := h.comp Sum.inr
  -- `X'` and `Y'` are the two projections on `Ω × Ω`.
  have h' := isGaussianVector_prod hX hY
  have iX (f : Ω → ℝ) : ∫ p, f p.1 ∂P.prod P = ∫ ω, f ω ∂P := by simp [integral_fun_fst]
  have iY (f : Ω → ℝ) : ∫ p, f p.2 ∂P.prod P = ∫ ω, f ω ∂P := by simp [integral_fun_snd]
  have cross (i : ι) (j : κ) : ∫ p : Ω × Ω, X p.1 i * Y p.2 j ∂P.prod P = 0 := by
    rw [integral_prod_mul (fun ω => X ω i) (fun ω => Y ω j), mean_zero hX, zero_mul]
  have e : P.map (fun ω => Sum.elim (X ω) (Y ω)) =
      (P.prod P).map fun p => Sum.elim (X p.1) (Y p.2) := by
    refine same_distribution h h' fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    · exact (iX fun ω => X ω i * X ω j).symm
    · exact (h0 i j).trans (cross i j).symm
    · simp only [Sum.elim_inl, Sum.elim_inr, mul_comm (Y _ _)]
      exact (h0 j i).trans (cross j i).symm
    · exact (iY fun ω => Y ω i * Y ω j).symm
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.map_prod_map_of_aemeasurable _ _ hX.aemeasurable hY.aemeasurable]
  have split : Measurable fun z : ι ⊕ κ → ℝ => ((fun i => z (.inl i)), fun j => z (.inr j)) :=
    (measurable_coords Sum.inl).prodMk (measurable_coords Sum.inr)
  have := congrArg (Measure.map fun z : ι ⊕ κ → ℝ =>
    ((fun i => z (.inl i)), fun j => z (.inr j))) e
  rwa [AEMeasurable.map_map_of_aemeasurable split.aemeasurable h.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable split.aemeasurable h'.aemeasurable] at this

/-! ### Several blocks of size one -/

theorem map_diagonal [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) :
    (std ι).map (fun z => diagonal (fun i => √(v i)) *ᵥ z) =
      Measure.pi fun i => gaussianReal 0 (v i) := by
  have : (fun z : ι → ℝ => diagonal (fun i => √(v i)) *ᵥ z) = fun z i => √(v i) * z i := by
    ext z i; simp [mulVec_diagonal]
  rw [this, Measure.pi_map_pi (f := fun i x => √(v i) * x) fun i => by fun_prop]
  congr 1
  ext1 i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp

/-- A Gaussian vector with uncorrelated coordinates has independent normal coordinates. -/
theorem law_of_uncorrelated [Fintype ι] {X : Ω → ι → ℝ} (h : IsGaussianVector X P) (v : ι → ℝ≥0)
    (hd : ∀ i, ∫ ω, X ω i * X ω i ∂P = v i) (h0 : ∀ i j, i ≠ j → ∫ ω, X ω i * X ω j ∂P = 0) :
    iIndepFun (fun i ω => X ω i) P ∧ ∀ i, P.map (fun ω => X ω i) = gaussianReal 0 (v i) := by
  classical
  have := h.isProbabilityMeasure
  have g : IsGaussianVector (fun z : ι → ℝ => diagonal (fun i => √(v i)) *ᵥ z) (std ι) :=
    isGaussianVector_of_map (measurable_mulVec _).aemeasurable _ rfl
  have e := same_distribution h g fun i j => by
    rw [covariance (measurable_mulVec _).aemeasurable (diagonal fun i => √(v i)) rfl,
      diagonal_transpose, diagonal_mul_diagonal, diagonal_apply]
    split_ifs with hij
    · subst hij; simp [hd]
    · exact h0 i j hij
  rw [map_diagonal] at e
  have m (i : ι) : AEMeasurable (fun ω => X ω i) P := (h.memLp i).aestronglyMeasurable.aemeasurable
  have law (i : ι) : P.map (fun ω => X ω i) = gaussianReal 0 (v i) := by
    have := congrArg (Measure.map fun x : ι → ℝ => x i) e
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable h.aemeasurable,
      (measurePreserving_eval (fun i => gaussianReal 0 (v i)) i).map_eq] at this
    exact this
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map m).2 ?_, law⟩
  simp_rw [law]
  exact e

/-- One coordinate of a Gaussian vector is normally distributed. -/
theorem law_coord {X : Ω → ι → ℝ} (h : IsGaussianVector X P) (i : ι) (v : ℝ≥0)
    (hv : ∫ ω, X ω i * X ω i ∂P = v) : P.map (fun ω => X ω i) = gaussianReal 0 v :=
  (law_of_uncorrelated (ι := Unit) (h.comp fun _ => i) (fun _ => v) (fun _ => hv)
    fun _ _ hij => (hij rfl).elim).2 ()

/-- Independent normal variables form a Gaussian vector. -/
theorem isGaussianVector_of_iIndepFun [Fintype ι] [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (m : ∀ i, AEMeasurable (X i) P) (hi : iIndepFun X P) (v : ι → ℝ≥0)
    (law : ∀ i, P.map (X i) = gaussianReal 0 (v i)) :
    IsGaussianVector (fun ω i => X i ω) P := by
  classical
  refine isGaussianVector_of_map (aemeasurable_pi_iff.2 m) (diagonal fun i => √(v i)) ?_
  rw [map_diagonal, (iIndepFun_iff_map_fun_eq_pi_map m).1 hi]
  simp_rw [law]

/-! ### Part (c) -/

/-- Mean values of products pass to the limit in mean square. -/
theorem tendsto_covariance {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P)
    (hg : ∀ n, MemLp (g n) 2 P) (hF : MemLp F 2 P) (hG : MemLp G 2 P)
    (h1 : Tendsto (fun n => eLpNorm (f n - F) 2 P) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (g n - G) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, f n ω * g n ω ∂P) atTop (𝓝 (∫ ω, F ω * G ω ∂P)) := by
  have key {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) :
      ∫ ω, a ω * b ω ∂P = inner ℝ (hb.toLp b) (ha.toLp a) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with ω h1 h2
    simp [h1, h2]
  simp_rw [key (hf _) (hg _), key hF hG]
  exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg G hG).2 h2).inner
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf F hF).2 h1)

theorem memLp_of_limit {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P)
    (h : Tendsto (fun n => eLpNorm (f n - F) 2 P) atTop (𝓝 0)) :
    MemLp F 2 P := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have : MemLp (f n - F) 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn
  simpa using (hf n).sub this

/-- The positive square root of a matrix depends continuously on the matrix. -/
theorem tendsto_sqrt [Fintype ι] [DecidableEq ι] {S : ℕ → Matrix ι ι ℝ} {T : Matrix ι ι ℝ}
    (hS : ∀ n, 0 ≤ S n) (hT : 0 ≤ T) (h : Tendsto S atTop (𝓝 T)) :
    Tendsto (fun n => CFC.sqrt (S n)) atTop (𝓝 (CFC.sqrt T)) := by
  open scoped Matrix.Norms.L2Operator in
  exact ((CFC.continuousOn_sqrt (A := Matrix ι ι ℝ)) T hT).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h, .of_forall hS⟩)

/-- `prob.brownian.gaussian` (c), with convergence in mean square of each coordinate. -/
theorem limit_coords [Fintype ι] {X : ℕ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (hX : ∀ n, IsGaussianVector (X n) P) (mY : AEMeasurable Y P)
    (h : ∀ i, Tendsto (fun n => eLpNorm ((fun ω => X n ω i) - fun ω => Y ω i) 2 P) atTop (𝓝 0)) :
    IsGaussianVector Y P := by
  classical
  have := (hX 0).isProbabilityMeasure
  have lY (i : ι) : MemLp (fun ω => Y ω i) 2 P :=
    memLp_of_limit (fun n => (hX n).memLp i) (h i)
  -- The covariance matrices converge, and so do their positive square roots.
  let S : ℕ → Matrix ι ι ℝ := fun n => of fun i j => ∫ ω, X n ω i * X n ω j ∂P
  let T : Matrix ι ι ℝ := of fun i j => ∫ ω, Y ω i * Y ω j ∂P
  have hST : Tendsto S atTop (𝓝 T) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      tendsto_covariance (fun n => (hX n).memLp i) (fun n => (hX n).memLp j) (lY i) (lY j)
        (h i) (h j)
  have pS (n : ℕ) : 0 ≤ S n := by
    obtain ⟨mX, k, A, e⟩ := hX n
    have : S n = A * Aᵀ := by ext i j; exact covariance mX A e i j
    rw [this, nonneg_iff_posSemidef]
    simpa using posSemidef_self_mul_conjTranspose A
  have pT : 0 ≤ T := ge_of_tendsto' hST pS
  have hroot := tendsto_sqrt pS pT hST
  have root (R : Matrix ι ι ℝ) (hR : 0 ≤ R) : CFC.sqrt R * (CFC.sqrt R)ᵀ = R := by
    have hs : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
      simpa using (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)).isHermitian.eq
    rw [hs, CFC.sqrt_mul_sqrt_self R hR]
  -- `X n` has the distribution of `√(S n) Z`.
  have law (n : ℕ) : P.map (X n) = (std ι).map fun z => CFC.sqrt (S n) *ᵥ z := by
    refine same_distribution (hX n) (isGaussianVector_of_map
      (measurable_mulVec _).aemeasurable _ rfl) fun i j => ?_
    rw [covariance (measurable_mulVec _).aemeasurable (CFC.sqrt (S n)) rfl, root _ (pS n)]
    rfl
  refine isGaussianVector_of_map mY (CFC.sqrt T) (ext_of_forall_integral_eq_of_IsFiniteMeasure
    fun g => ?_)
  rw [integral_map mY g.continuous.aestronglyMeasurable,
    integral_map (measurable_mulVec _).aemeasurable g.continuous.aestronglyMeasurable]
  -- The mean value of `g (X n)` converges in two ways.
  have lim1 : Tendsto (fun n => ∫ ω, g (X n ω) ∂P) atTop (𝓝 (∫ ω, g (Y ω) ∂P)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    have sub (s : Finset ι) : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ,
        Tendsto ms atTop atTop ∧
        ∀ᵐ ω ∂P, ∀ i ∈ s, Tendsto (fun n => X (ns (ms n)) ω i) atTop (𝓝 (Y ω i)) := by
      induction s using Finset.induction_on with
      | empty => exact fun ns _ => ⟨id, tendsto_id, by simp⟩
      | insert a s _ ih =>
        intro ns hns
        obtain ⟨ms, h1, h2⟩ := ih ns hns
        have := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (h a)).comp (hns.comp h1)
        obtain ⟨ks, h3, h4⟩ := this.exists_seq_tendsto_ae
        refine ⟨ms ∘ ks, h1.comp h3.tendsto_atTop, ?_⟩
        filter_upwards [h2, h4] with ω h5 h6 i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact h6
        · exact (h5 i hi).comp h3.tendsto_atTop
    obtain ⟨ms, -, hms⟩ := sub Finset.univ ns hns
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => g.continuous.comp_aestronglyMeasurable (hX _).aemeasurable.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _) ?_⟩
    filter_upwards [hms] with ω hω
    exact (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => hω i (Finset.mem_univ i))
  have lim2 : Tendsto (fun n => ∫ ω, g (X n ω) ∂P) atTop
      (𝓝 (∫ z, g (CFC.sqrt T *ᵥ z) ∂std ι)) := by
    have e (n : ℕ) : ∫ ω, g (X n ω) ∂P = ∫ z, g (CFC.sqrt (S n) *ᵥ z) ∂std ι := by
      rw [← integral_map (hX n).aemeasurable g.continuous.aestronglyMeasurable, law,
        integral_map (measurable_mulVec _).aemeasurable g.continuous.aestronglyMeasurable]
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => g.continuous.comp_aestronglyMeasurable
        (measurable_mulVec _).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _)
      (ae_of_all _ fun z => (g.continuous.tendsto _).comp ?_)
    exact ((continuous_id.matrix_mulVec continuous_const).tendsto (CFC.sqrt T)).comp hroot
  exact tendsto_nhds_unique lim1 lim2

theorem eLpNorm_eq {f : Ω → ℝ} (m : AEMeasurable f P) :
    eLpNorm f 2 P = (∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    m.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  simp

/-- Convergence in mean square, expressed with integrals. -/
theorem tendsto_eLpNorm {f : ℕ → Ω → ℝ} (m : ∀ n, AEMeasurable (f n) P)
    (h : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 P) atTop (𝓝 0) := by
  simp_rw [eLpNorm_eq (m _)]
  have := h.ennrpow_const (1 / 2)
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-- `prob.brownian.gaussian` (c). -/
theorem limit [Fintype ι] {X : ℕ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (hX : ∀ n, IsGaussianVector (X n) P) (mY : AEMeasurable Y P)
    (h : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (∑ i, (X n ω i - Y ω i) ^ 2) ∂P) atTop (𝓝 0)) :
    IsGaussianVector Y P := by
  refine limit_coords hX mY fun i => tendsto_eLpNorm (fun n =>
    ((hX n).memLp i).aestronglyMeasurable.aemeasurable.sub
      ((measurable_pi_apply i).comp_aemeasurable mY)) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  exact Finset.single_le_sum (f := fun i => (X n ω i - Y ω i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `prob.brownian.gaussian.proof`: the covariances of a Gaussian vector, and the parts (a), (b) and
(c) of the statement. -/
theorem gaussian [Fintype ι] [Fintype κ] (P : Measure Ω) (P' : Measure Ω') :
    (∀ (X : Ω → ι → ℝ) (k : ℕ) (A : Matrix ι (Fin k) ℝ), AEMeasurable X P →
      P.map X = (std (Fin k)).map (fun z => A *ᵥ z) → ∀ i j,
        Integrable (fun ω => X ω i * X ω j) P ∧ ∫ ω, X ω i * X ω j ∂P = (A * Aᵀ) i j) ∧
    (∀ (X : Ω → ι → ℝ) (Y : Ω' → ι → ℝ), IsGaussianVector X P → IsGaussianVector Y P' →
      (∀ i j, ∫ ω, X ω i * X ω j ∂P = ∫ ω, Y ω i * Y ω j ∂P') → P.map X = P'.map Y) ∧
    (∀ (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ),
      IsGaussianVector (fun ω => Sum.elim (X ω) (Y ω)) P →
      (∀ i j, ∫ ω, X ω i * Y ω j ∂P = 0) → IndepFun X Y P) ∧
    (∀ (X : ℕ → Ω → ι → ℝ) (Y : Ω → ι → ℝ), (∀ n, IsGaussianVector (X n) P) → AEMeasurable Y P →
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (∑ i, (X n ω i - Y ω i) ^ 2) ∂P) atTop (𝓝 0) →
      IsGaussianVector Y P) :=
  ⟨fun X k A mX e i j => ⟨have h : IsGaussianVector X P := ⟨mX, k, A, e⟩
      (h.memLp i).integrable_mul (h.memLp j), covariance mX A e i j⟩,
    fun _ _ => same_distribution, fun _ _ => independent, fun _ _ => limit⟩

end Arche.Lessons.Brownian.Gaussian
