import Mathlib
import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.Vector

open MeasureTheory ProbabilityTheory Matrix Filter
namespace Arche.Lessons.GaussianVectors.Conditioning
open Shared
noncomputable section

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
  {μX : ι → ℝ} {μY : κ → ℝ} {CXX : Matrix ι ι ℝ} {CXY : Matrix ι κ ℝ} {CYY : Matrix κ κ ℝ}

/-- `(X,Y)` is a Gaussian vector with the means `μX`, `μY` and the covariance blocks
`CXX`, `CXY`, `CYX = CXYᵀ`, `CYY`. -/
def Joint (P : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) (μX : ι → ℝ) (μY : κ → ℝ)
    (CXX : Matrix ι ι ℝ) (CXY : Matrix ι κ ℝ) (CYY : Matrix κ κ ℝ) : Prop :=
  IsGauss (Sum.elim μX μY) (fromBlocks CXX CXY CXYᵀ CYY) (P.map fun ω => Sum.elim (X ω) (Y ω))

omit [Fintype ι] [Fintype κ] in
lemma measurable_pair (mx : Measurable X) (my : Measurable Y) :
    Measurable fun ω => (Sum.elim (X ω) (Y ω) : ι ⊕ κ → ℝ) := by
  refine measurable_pi_iff.mpr ?_
  rintro (i|j) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

/-- The covariance of two combinations of the coordinates of the pair. -/
lemma pairing (mx : Measurable X) (my : Measurable Y) (h : Joint P X Y μX μY CXX CXY CYY)
    (s t : ι ⊕ κ → ℝ) :
    ∫ ω, (s ⬝ᵥ (Sum.elim (X ω) (Y ω)-Sum.elim μX μY)) *
      (t ⬝ᵥ (Sum.elim (X ω) (Y ω)-Sum.elim μX μY)) ∂P =
      s ⬝ᵥ fromBlocks CXX CXY CXYᵀ CYY *ᵥ t := by
  classical
  obtain ⟨_,_,L,_,c⟩ := Vector.vector.1.2 _ _ _ h
  have := h.prob
  rw [← Vector.covariance L c s t,integral_map (measurable_pair mx my).aemeasurable]
  apply Continuous.aestronglyMeasurable
  unfold dotProduct; fun_prop

/-- Step 1: a combination of `Y` without variance is almost surely constant, so it has the
covariance 0 with every coordinate of `X`. -/
lemma kernel (mx : Measurable X) (my : Measurable Y) (h : Joint P X Y μX μY CXX CXY CYY)
    {v : κ → ℝ} (hv : CYY *ᵥ v = 0) : CXY *ᵥ v = 0 := by
  classical
  obtain ⟨_,_,L,_,_⟩ := Vector.vector.1.2 _ _ _ h
  have co (i : ι ⊕ κ) : MemLp (fun ω => (Sum.elim (X ω) (Y ω) : ι ⊕ κ → ℝ) i) 2 P :=
    (memLp_map_measure_iff (g := fun x : ι ⊕ κ → ℝ => x i)
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pair mx my).aemeasurable).mp (L i)
  let t : ι ⊕ κ → ℝ := Sum.elim 0 v
  have m : MemLp (fun ω => t ⬝ᵥ (Sum.elim (X ω) (Y ω)-Sum.elim μX μY)) 2 P := by
    unfold dotProduct
    exact memLp_finsetSum _ fun i _ => ((co i).sub (memLp_const _)).const_mul _
  have variance : ∫ ω, (t ⬝ᵥ (Sum.elim (X ω) (Y ω)-Sum.elim μX μY))^2 ∂P = 0 := by
    simp_rw [pow_two]
    rw [pairing mx my h]
    simp [t,fromBlocks_mulVec,hv]
  have const : ∀ᵐ ω ∂P, t ⬝ᵥ (Sum.elim (X ω) (Y ω)-Sum.elim μX μY) = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) m.integrable_sq).mp variance
    filter_upwards [this] with ω h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h
  funext i
  have zero := pairing mx my h (Sum.elim (Pi.single i 1) 0) t
  rw [integral_eq_zero_of_ae (by filter_upwards [const] with ω h; simp [h])] at zero
  simpa [t,fromBlocks_mulVec] using zero.symm

omit [Fintype ι] in
/-- Step 1: the rows of `CXY` vanish on the kernel of `CYY`, so they are combinations of its rows. -/
lemma predictor (hk : ∀ v, CYY *ᵥ v = 0 → CXY *ᵥ v = 0) : ∃ B : Matrix ι κ ℝ, B * CYY = CXY := by
  classical
  have row (i : ι) : ∃ b : κ → ℝ, b ᵥ* CYY = CXY i := by
    let φ : Module.Dual ℝ (κ → ℝ) := dotProductBilin ℝ ℝ (CXY i)
    have mem : φ ∈ (LinearMap.ker CYY.mulVecLin).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      exact congrFun (hk v hv) i
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at mem
    obtain ⟨ψ,hψ⟩ := mem
    refine ⟨fun j => ψ (Pi.single j 1),funext fun j => ?_⟩
    have := LinearMap.congr_fun hψ (Pi.single j 1)
    have e (w : κ → ℝ) : ψ w = (fun j => ψ (Pi.single j 1)) ⬝ᵥ w := by
      conv_lhs => rw [pi_eq_sum_univ' w,map_sum]
      simp [dotProduct,mul_comm]
    change ψ (CYY *ᵥ Pi.single j 1) = CXY i ⬝ᵥ Pi.single j 1 at this
    rw [e] at this
    simp only [dotProduct_single,mulVec_single,mul_one,MulOpposite.op_one,one_smul] at this
    exact this
  choose b hb using row
  exact ⟨.of b,by ext i j; rw [← hb]; rfl⟩

/-- Part (a). -/
lemma partA (mx : Measurable X) (my : Measurable Y) (h : Joint P X Y μX μY CXX CXY CYY) :
    ∃ B : Matrix ι κ ℝ, B * CYY = CXY := predictor fun _ => kernel mx my h

/-- The error of the linear prediction. -/
def error (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) (μX : ι → ℝ) (μY : κ → ℝ) (B : Matrix ι κ ℝ)
    (ω : Ω) : ι → ℝ := X ω - μX - B *ᵥ (Y ω - μY)

omit [Fintype ι] in
lemma measurable_error (mx : Measurable X) (my : Measurable Y) (B : Matrix ι κ ℝ) :
    Measurable (error X Y μX μY B) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [error,Pi.sub_apply,mulVec,dotProduct]
  fun_prop

omit [IsProbabilityMeasure P] in
/-- Step 2: `(R,Y-μY)` is a linear image of the Gaussian vector, without covariances between
its two parts. -/
lemma errorPair (mx : Measurable X) (my : Measurable Y) (h : Joint P X Y μX μY CXX CXY CYY)
    {B : Matrix ι κ ℝ} (hB : B * CYY = CXY) :
    IsGauss (Sum.elim 0 0) (fromBlocks (CXX - B * CXYᵀ) 0 0 CYY)
      (P.map fun ω => Sum.elim (error X Y μX μY B ω) (Y ω - μY)) := by
  classical
  have sym : CYYᵀ = CYY := by
    have := h.psd.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial,fromBlocks_transpose,fromBlocks_inj] at this
    exact this.2.2.2
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 (-B) 0 1
  have g := Vector.linear h (-(T *ᵥ Sum.elim μX μY)) T
  have cov : T * fromBlocks CXX CXY CXYᵀ CYY * Tᵀ = fromBlocks (CXX - B * CXYᵀ) 0 0 CYY := by
    have adj : CXYᵀ = CYY * Bᵀ := by rw [← hB,transpose_mul,sym]
    simp only [T,fromBlocks_transpose,fromBlocks_multiply]
    simp [hB,← adj,sub_eq_add_neg]
  rw [cov,Measure.map_map (by fun_prop) (measurable_pair mx my)] at g
  convert g using 2
  · simp
  · funext ω
    simp only [Function.comp_apply,neg_add_eq_sub,← mulVec_sub]
    ext (i|j) <;> simp [T,fromBlocks_mulVec,error,mulVec_sub,neg_mulVec,Function.comp_def]
    ring

/-- Step 2, part (b). -/
lemma partB (mx : Measurable X) (my : Measurable Y) (h : Joint P X Y μX μY CXX CXY CYY)
    {B : Matrix ι κ ℝ} (hB : B * CYY = CXY) :
    IndepFun (error X Y μX μY B) Y P ∧
      IsGauss 0 (CXX - B * CXYᵀ) (P.map (error X Y μX μY B)) := by
  classical
  have mR := measurable_error (μX := μX) (μY := μY) mx my B
  have mS : Measurable fun ω => Y ω - μY := my.sub_const μY
  have g := errorPair mx my h hB
  constructor
  · have := (Vector.indep mR mS g).comp (φ := id) (ψ := fun y => y+μY) measurable_id (by fun_prop)
    simpa [Function.comp_def] using this
  · have := Vector.linear g 0 (fromCols (1 : Matrix ι ι ℝ) (0 : Matrix ι κ ℝ))
    rw [Measure.map_map (by fun_prop) (measurable_pair mR mS)] at this
    convert this using 1
    · ext i; simp
    · simp [transpose_fromCols,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
    · congr 1; funext ω
      simp [fromCols_mulVec,Function.comp_def]

/-- Step 3, part (c): take the mean over the error first. -/
lemma partC (mx : Measurable X) (my : Measurable Y) (h : Joint P X Y μX μY CXX CXY CYY)
    {B : Matrix ι κ ℝ} (hB : B * CYY = CXY) {ν : (κ → ℝ) → Measure (ι → ℝ)}
    (hν : ∀ y, IsGauss (μX + B *ᵥ (y - μY)) (CXX - B * CXYᵀ) (ν y))
    {g : (ι → ℝ) → ℝ} (mg : Measurable g) {c : ℝ} (hc : ∀ x, |g x| ≤ c)
    {D : Set (κ → ℝ)} (hD : MeasurableSet D) :
    ∫ ω, g (X ω) * D.indicator 1 (Y ω) ∂P =
      ∫ ω, D.indicator 1 (Y ω) * ∫ x, g x ∂ν (Y ω) ∂P := by
  classical
  obtain ⟨ind,law⟩ := partB mx my h hB
  set R := error X Y μX μY B
  have mR : Measurable R := measurable_error mx my B
  have pR := law.prob
  have pY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff my.aemeasurable).mpr inferInstance
  -- the vector `μX + B(y-μY) + R` has the law `ν y`
  have fixed (y : κ → ℝ) : ν y = (P.map R).map fun r => μX + B *ᵥ (y - μY) + r := by
    have := Vector.linear law (μX + B *ᵥ (y - μY)) (1 : Matrix ι ι ℝ)
    simp only [mulVec_zero,add_zero,Matrix.one_mul,transpose_one,Matrix.mul_one,one_mulVec] at this
    exact Vector.unique (hν y) this
  have ma : Measurable fun p : (ι → ℝ) × (κ → ℝ) => μX + B *ᵥ (p.2 - μY) + p.1 := by
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Pi.add_apply,mulVec,dotProduct,Pi.sub_apply]
    fun_prop
  have mI : Measurable (D.indicator (1 : (κ → ℝ) → ℝ)) := measurable_one.indicator hD
  let G (p : (ι → ℝ) × (κ → ℝ)) : ℝ := g (μX + B *ᵥ (p.2 - μY) + p.1) * D.indicator 1 p.2
  have mG : Measurable G := (mg.comp ma).mul (mI.comp measurable_snd)
  have iG : Integrable G ((P.map R).prod (P.map Y)) := by
    apply Integrable.of_bound (C := c) mG.aestronglyMeasurable
    refine Eventually.of_forall fun p => ?_
    have := (abs_nonneg _).trans (hc 0)
    by_cases hp : p.2 ∈ D <;> simp [G,hp,hc,this]
  have mean (y : κ → ℝ) : ∫ r, G (r,y) ∂P.map R = D.indicator 1 y * ∫ x, g x ∂ν y := by
    rw [fixed,integral_map (by fun_prop) mg.aestronglyMeasurable]
    simp only [G]
    rw [integral_mul_const,mul_comm]
  calc _ = ∫ ω, G (R ω,Y ω) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        have : μX + B *ᵥ (Y ω - μY) + R ω = X ω := by simp only [R,error]; abel
        simp [G,this]
    _ = ∫ p, G p ∂(P.map R).prod (P.map Y) := by
        rw [← (indepFun_iff_map_prod_eq_prod_map_map mR.aemeasurable my.aemeasurable).mp ind,
          integral_map (mR.prodMk my).aemeasurable mG.aestronglyMeasurable]
    _ = ∫ y, ∫ r, G (r,y) ∂P.map R ∂P.map Y := integral_prod_symm _ iG
    _ = _ := by
        rw [integral_map my.aemeasurable iG.integral_prod_right.aestronglyMeasurable]
        simp_rw [mean]

/-- prob.gaussian.conditioning.proof, remark: two choices of `B` give the same prediction. -/
lemma samePrediction (mx : Measurable X) (my : Measurable Y)
    (h : Joint P X Y μX μY CXX CXY CYY) {B B' : Matrix ι κ ℝ} (hB : B * CYY = CXY)
    (hB' : B' * CYY = CXY) : ∀ᵐ ω ∂P, B *ᵥ (Y ω - μY) = B' *ᵥ (Y ω - μY) := by
  classical
  have mR := measurable_error (μX := μX) (μY := μY) mx my B
  have mS : Measurable fun ω => Y ω - μY := my.sub_const μY
  obtain ⟨_,_,L,_,c⟩ := Vector.vector.1.2 _ _ _ (errorPair mx my h hB)
  have pr := (errorPair mx my h hB).prob
  have each (i : ι) : ∀ᵐ ω ∂P, ((B-B') i) ⬝ᵥ (Y ω - μY) = 0 := by
    let t : ι ⊕ κ → ℝ := Sum.elim 0 ((B-B') i)
    have v := Vector.covariance L c t t
    have z : t ⬝ᵥ fromBlocks (CXX - B * CXYᵀ) 0 0 CYY *ᵥ t = 0 := by
      have : (B-B') i ᵥ* CYY = 0 := by
        change ((B-B') * CYY) i = 0
        rw [Matrix.sub_mul,hB,hB',sub_self]; rfl
      simp only [t,fromBlocks_mulVec,sumElim_dotProduct_sumElim,Sum.elim_comp_inl,
        Sum.elim_comp_inr,zero_dotProduct,zero_mulVec,zero_add,dotProduct_mulVec,this]
    have cont : Continuous fun x : ι ⊕ κ → ℝ => (t ⬝ᵥ (x-Sum.elim (0 : ι → ℝ) (0 : κ → ℝ)))*(t ⬝ᵥ (x-Sum.elim (0 : ι → ℝ) (0 : κ → ℝ))) := by
      unfold dotProduct; fun_prop
    have int : Integrable (fun x : ι ⊕ κ → ℝ => (t ⬝ᵥ (x-Sum.elim (0 : ι → ℝ) (0 : κ → ℝ)))*(t ⬝ᵥ (x-Sum.elim (0 : ι → ℝ) (0 : κ → ℝ))))
        (P.map fun ω => Sum.elim (error X Y μX μY B ω) (Y ω - μY)) := by
      have m : MemLp (fun x : ι ⊕ κ → ℝ => t ⬝ᵥ (x-Sum.elim (0 : ι → ℝ) (0 : κ → ℝ))) 2
          (P.map fun ω => Sum.elim (error X Y μX μY B ω) (Y ω - μY)) := by
        unfold dotProduct
        exact memLp_finsetSum _ fun i _ => ((L i).sub (memLp_const _)).const_mul _
      exact m.integrable_mul m
    rw [z,integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) int] at v
    filter_upwards [ae_of_ae_map (measurable_pair mR mS).aemeasurable v] with ω h
    simpa [t] using h
  filter_upwards [ae_all_iff.mpr each] with ω h
  funext i
  have := h i
  rw [show (B-B') i = B i - B' i from rfl,sub_dotProduct,sub_eq_zero] at this
  exact this

/-- prob.gaussian.conditioning.proof: the three parts. -/
theorem conditioning [DecidableEq κ] (mx : Measurable X) (my : Measurable Y)
    (h : Joint P X Y μX μY CXX CXY CYY) :
    -- (a)
    ((∃ B : Matrix ι κ ℝ, B * CYY = CXY) ∧
      (IsUnit CYY → ∀ B : Matrix ι κ ℝ, B * CYY = CXY → B = CXY * CYY⁻¹)) ∧
    ∀ B : Matrix ι κ ℝ, B * CYY = CXY →
      -- (b)
      (IndepFun (fun ω => X ω - μX - B *ᵥ (Y ω - μY)) Y P ∧
        IsGauss 0 (CXX - B * CXYᵀ) (P.map fun ω => X ω - μX - B *ᵥ (Y ω - μY))) ∧
      -- (c)
      (∃! ν : (κ → ℝ) → Measure (ι → ℝ),
        ∀ y, IsGauss (μX + B *ᵥ (y - μY)) (CXX - B * CXYᵀ) (ν y)) ∧
      ∀ ν : (κ → ℝ) → Measure (ι → ℝ),
        (∀ y, IsGauss (μX + B *ᵥ (y - μY)) (CXX - B * CXYᵀ) (ν y)) →
        ∀ g : (ι → ℝ) → ℝ, Measurable g → (∃ c, ∀ x, |g x| ≤ c) →
        ∀ D : Set (κ → ℝ), MeasurableSet D →
          ∫ ω, g (X ω) * D.indicator 1 (Y ω) ∂P =
            ∫ ω, D.indicator 1 (Y ω) * ∫ x, g x ∂ν (Y ω) ∂P := by
  refine ⟨⟨partA mx my h,fun hu B hB => ?_⟩,fun B hB => ⟨partB mx my h hB,?_,?_⟩⟩
  · rw [← hB,Matrix.mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one]
  · have psd := (partB mx my h hB).2.psd
    choose ν hν using fun y => Vector.exist (μX + B *ᵥ (y - μY)) psd
    exact ⟨ν,hν,fun ν' h' => funext fun y => Vector.unique (h' y) (hν y)⟩
  · rintro ν hν g mg ⟨c,hc⟩ D hD
    exact partC mx my h hB hν mg hc hD

end
end Arche.Lessons.GaussianVectors.Conditioning
