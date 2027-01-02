import Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisParseval
open Filter Shared MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section

abbrev H (P : Coeff) := Lp ℂ 2 (volume.restrict P.I)
def coeff (P : Coeff) (w : ℝ → ℝ) (U : ℕ → ℝ → ℝ) (f : F) (n : ℕ) :=
  ∫ x in P.a..P.b, (w x : ℂ)*f x*U n x
def wt (w : ℝ → ℝ) (f : F) (x : ℝ) := (Real.sqrt (w x):ℂ)*f x
variable {P : Coeff} {w : ℝ → ℝ} {U : ℕ → ℝ → ℝ} {f g : F}

lemma lift (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (mf : AEStronglyMeasurable f (volume.restrict P.I))
    (hf : IntegrableOn (fun x => w x * ‖f x‖^2) P.I) :
    ∃ u : H P, u =ᵐ[volume.restrict P.I] wt w f := by
  have m : AEStronglyMeasurable (wt w f) (volume.restrict P.I) :=
    ((Complex.continuous_ofReal.comp_continuousOn cw.sqrt).aestronglyMeasurable
      measurableSet_Icc).mul mf
  have h : MemLp (wt w f) 2 (volume.restrict P.I) := by
    apply (memLp_two_iff_integrable_sq_norm m).mpr
    apply hf.congr_fun _ measurableSet_Icc
    intro x hx
    simp [wt,mul_pow,Real.sq_sqrt (pw x hx).le]
  exact ⟨h.toLp _,h.coeFn_toLp⟩

variable {u v : H P}

lemma inner (pw : ∀ x ∈ P.I, 0 < w x)
    (hu : u =ᵐ[volume.restrict P.I] wt w f) (hv : v =ᵐ[volume.restrict P.I] wt w g) :
    ⟪u,v⟫_ℂ = ∫ x in P.a..P.b, (w x:ℂ) * g x * conj (f x) := by
  rw [L2.inner_def,intervalIntegral.integral_of_le P.lt.le,←integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [hu,hv,ae_restrict_mem (μ := volume) measurableSet_Icc] with x a b hx
  rw [a,b,RCLike.inner_apply,wt,wt,map_mul,Complex.conj_ofReal]
  have hs := congrArg Complex.ofReal (Real.sq_sqrt (pw x hx).le)
  rw [Complex.ofReal_pow] at hs
  linear_combination g x * conj (f x) * hs

lemma normSq (pw : ∀ x ∈ P.I, 0 < w x)
    (hu : u =ᵐ[volume.restrict P.I] wt w f) :
    ‖u‖^2 = ∫ x in P.a..P.b, w x * ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← intervalIntegral.integral_ofReal]
  have h := inner pw hu hu
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa only [mul_assoc,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow] using! h

variable (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (_cu : ∀ n, ContinuousOn (U n) P.I) (B : HilbertBasis ℕ ℂ (H P))
    (hb : ∀ n, B n =ᵐ[volume.restrict P.I] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ))

include pw hb in
lemma fourier (hu : u =ᵐ[volume.restrict P.I] wt w f) (n : ℕ) :
    ⟪B n,u⟫_ℂ = coeff P w U f n := by
  have h : B n =ᵐ[volume.restrict P.I] wt w (fun x => (U n x:ℂ)) := by
    simpa using! hb n
  simpa [coeff] using inner pw h hu

include pw hb in
lemma normSum (hu : u =ᵐ[volume.restrict P.I] wt w f) :
    HasSum (fun n => ‖coeff P w U f n‖ ^ 2) (∫ x in P.a..P.b, w x * ‖f x‖^2) := by
  apply Complex.hasSum_ofReal.mp
  rw [← normSq pw hu]
  have s := B.hasSum_inner_mul_inner u u
  have e (n) : ⟪u,B n⟫_ℂ = conj (coeff P w U f n) := by
    rw [← fourier pw B hb hu,inner_conj_symm]
  simp_rw [e,fourier pw B hb hu,inner_self_eq_norm_sq_to_K] at s
  convert s using 1
  · funext n; rw [Complex.ofReal_pow,←Complex.mul_conj',mul_comm]
  · rw [Complex.ofReal_pow]; rfl

def partialSum (P : Coeff) (w : ℝ → ℝ) (U : ℕ → ℝ → ℝ) (f : F) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Finset.range N, coeff P w U f n * U n x
def series (B : HilbertBasis ℕ ℂ (H P)) (u : H P) (N : ℕ) :=
  ∑ n ∈ Finset.range N, B.repr u n • B n

include pw hb in
lemma rep (hu : u =ᵐ[volume.restrict P.I] wt w f) (N : ℕ) :
    series B u N =ᵐ[volume.restrict P.I] wt w (partialSum P w U f N) := by
  have e (n : ℕ) : ((B.repr u n • B n : H P) : F) =ᵐ[volume.restrict P.I]
      fun x => (Real.sqrt (w x):ℂ) * (coeff P w U f n * U n x) := by
    filter_upwards [Lp.coeFn_smul (B.repr u n) (B n),hb n] with x hx he
    rw [hx,Pi.smul_apply,smul_eq_mul,he,Complex.ofReal_mul,B.repr_apply_apply,fourier pw B hb hu]
    ring
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun n => B.repr u n • B n),
    ae_all_iff.mpr e] with x hx he
  rw [series,hx,Finset.sum_apply,wt,partialSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => he n

lemma expansion (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (_cu : ∀ n, ContinuousOn (U n) P.I) (B : HilbertBasis ℕ ℂ (H P))
    (hb : ∀ n, B n =ᵐ[volume.restrict P.I] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ))
    (mf : AEStronglyMeasurable f (volume.restrict P.I))
    (hf : IntegrableOn (fun x => w x * ‖f x‖^2) P.I) :
    Tendsto (fun N => ∫ x in P.a..P.b, w x * ‖f x -
      ∑ n ∈ Finset.range N, coeff P w U f n * U n x‖^2) atTop (𝓝 0) ∧
    HasSum (fun n => ‖coeff P w U f n‖ ^ 2) (∫ x in P.a..P.b, w x * ‖f x‖^2) := by
  obtain ⟨u,hu⟩ := lift cw pw mf hf
  refine ⟨?_,normSum pw B hb hu⟩
  have lim : Tendsto (series B u) atTop (𝓝 u) := (B.hasSum_repr u).tendsto_sum_nat
  have z : Tendsto (fun N => ‖u - series B u N‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := u)).sub lim).norm.pow 2
  refine z.congr' (.of_forall fun N => normSq (f := f - partialSum P w U f N) pw ?_)
  filter_upwards [Lp.coeFn_sub u (series B u N),hu,rep pw B hb hu N] with x hx hu' he
  rw [hx,Pi.sub_apply,hu',he,wt,wt,wt,Pi.sub_apply,mul_sub]

lemma identify (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (_cu : ∀ n, ContinuousOn (U n) P.I) (B : HilbertBasis ℕ ℂ (H P))
    (hb : ∀ n, B n =ᵐ[volume.restrict P.I] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ))
    (cf : ContinuousOn f P.I) (cg : ContinuousOn g P.I)
    (tu : TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, coeff P w U f n * U n x)
      g atTop P.I) : EqOn f g P.I := by
  obtain ⟨u,hu⟩ := lift cw pw (cf.aestronglyMeasurable measurableSet_Icc)
    (cw.mul (cf.norm.pow 2)).integrableOn_Icc
  have lim : Tendsto (series B u) atTop (𝓝 u) := (B.hasSum_repr u).tendsto_sum_nat
  obtain ⟨ns,mono,ae⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  apply Measure.eqOn_Icc_of_ae_eq volume P.lt.ne _ cf cg
  filter_upwards [hu,ae,ae_all_iff.mpr (rep pw B hb hu),ae_restrict_mem
    (μ := volume) (show MeasurableSet P.I from measurableSet_Icc)] with x e hx hr h
  rw [e] at hx
  have px : (Real.sqrt (w x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pw x h)).ne'
  apply mul_left_cancel₀ px
  apply tendsto_nhds_unique hx
  exact (((tu.tendsto_at h).comp mono.tendsto_atTop).const_mul (Real.sqrt (w x):ℂ)).congr'
    (.of_forall fun i => (hr (ns i)).symm)

lemma parseval (cw : ContinuousOn w P.I) (pw : ∀ x ∈ P.I, 0 < w x)
    (_cu : ∀ n, ContinuousOn (U n) P.I) (B : HilbertBasis ℕ ℂ (H P))
    (hb : ∀ n, B n =ᵐ[volume.restrict P.I] fun x => ((Real.sqrt (w x) * U n x : ℝ) : ℂ))
    (f g : ℝ → ℝ) (cf : ContinuousOn f P.I) (cg : ContinuousOn g P.I) :
    HasSum (fun i => (∫ s in P.a..P.b, f s * w s * U i s) *
      (∫ s in P.a..P.b, g s * w s * U i s)) (∫ s in P.a..P.b, f s * w s * g s) := by
  have rf := Complex.continuous_ofReal.comp_continuousOn cf
  have rg := Complex.continuous_ofReal.comp_continuousOn cg
  obtain ⟨u,hu⟩ := lift cw pw (rf.aestronglyMeasurable measurableSet_Icc)
    (cw.mul (rf.norm.pow 2)).integrableOn_Icc
  obtain ⟨v,hv⟩ := lift cw pw (rg.aestronglyMeasurable measurableSet_Icc)
    (cw.mul (rg.norm.pow 2)).integrableOn_Icc
  have first (n) : ⟪u,B n⟫_ℂ = Complex.ofReal (∫ s in P.a..P.b, f s * w s * U n s) := by
    rw [← inner_conj_symm, fourier pw B hb hu,coeff,←intervalIntegral.integral_ofReal]
    simp only [Function.comp_apply,←Complex.ofReal_mul,intervalIntegral.integral_ofReal,Complex.conj_ofReal,mul_comm (f _) (w _)]
  have second (n) : ⟪B n,v⟫_ℂ = Complex.ofReal (∫ s in P.a..P.b, g s * w s * U n s) := by
    rw [fourier pw B hb hv,coeff,←intervalIntegral.integral_ofReal]
    simp only [Function.comp_apply,Complex.ofReal_mul,mul_comm ((g _:ℝ):ℂ) ((w _:ℝ):ℂ)]
  have h := B.hasSum_inner_mul_inner u v
  simp_rw [first,second,inner pw hu hv] at h
  apply Complex.hasSum_ofReal.mp
  convert h using 1
  · simp
  · rw [←intervalIntegral.integral_ofReal]
    congr 1
    funext x
    simp
    ring

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisParseval
