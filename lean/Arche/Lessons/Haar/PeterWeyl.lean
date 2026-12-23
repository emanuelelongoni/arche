import Mathlib
import Arche.Lessons.Haar.Unitary
import Arche.Lessons.Haar.Orthogonality

noncomputable section
namespace Arche.Lessons.Haar.PeterWeyl
open Set MeasureTheory Measure Module
open scoped ComplexConjugate InnerProductSpace
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

abbrev H {X : Type} [MeasurableSpace X] (ν : Measure X) := Lp ℂ 2 ν
abbrev J : C(G, ℂ) →L[ℂ] H μ := ContinuousMap.toLp 2 μ ℂ

variable (p : C(G, ℝ))
def kernel (x : G) : C(G, ℂ) := ⟨fun y => p (y⁻¹*x), by fun_prop⟩

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma kernelCont : Continuous (kernel p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : G × G => (p (z.2⁻¹*z.1) : ℂ)
  fun_prop

def T : H μ →L[ℂ] C(G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => inner ℂ (J μ (kernel p x)) f,
        ((J μ).continuous.comp (kernelCont p)).inner continuous_const⟩
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [inner_smul_right] }
    ‖p‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      apply (norm_inner_le_norm (J μ (kernel p x)) f).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have normJ : ‖J μ‖ ≤ 1 := by
        simpa [J,measureUnivNNReal] using
          (ContinuousMap.toLp_norm_le (p := 2) (E := ℂ) (𝕜 := ℂ) μ)
      refine ((J μ).le_of_opNorm_le normJ (kernel p x)).trans ?_
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro y
      change ‖(p (y⁻¹*x) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact p.norm_coe_le_norm _)

abbrev S := (J μ).comp (T μ p)
def A := (T μ p).comp (J μ)

omit [μ.IsHaarMeasure] in
lemma formula (f : C(G, ℂ)) (x : G) :
    A μ p f x = ∫ y, f y * (p (y⁻¹*x) : ℂ) ∂μ := by
  change inner ℂ (J μ (kernel p x)) (J μ f) = _
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp [kernel]

omit [μ.IsHaarMeasure] in
/-- top.haar.peter-weyl.proof step 1. Cauchy–Schwarz bounds the oscillation
on the unit ball, so Arzelà–Ascoli gives compactness into continuous functions. -/
theorem compact : IsCompactOperator (T μ p) := by
  let e := (ContinuousMap.isometryEquivBoundedOfCompact G ℂ).toHomeomorph
  change IsCompactOperator (T μ p).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T μ p).toLinearMap
    (by norm_num : (0:ℝ) < 1),← e.isCompact_image,e.image_closure]
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖T μ p‖)
    (isCompact_closedBall _ _)
  · rintro _ x ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [Metric.mem_closedBall,dist_zero_right] at hf
    exact ((T μ p f).norm_coe_le_norm x).trans (((T μ p).le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf))
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hp
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ((J μ).continuous.comp (kernelCont p))) ε hp
  refine ⟨δ,hd,?_⟩
  rintro x y hxy ⟨_,⟨_,⟨f,hf,rfl⟩,rfl⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hf
  change dist (inner ℂ (J μ (kernel p x)) f) (inner ℂ (J μ (kernel p y)) f) < ε
  rw [dist_eq_norm,← inner_sub_left]
  exact ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf)).trans_lt
    (by rw [← dist_eq_norm]; exact hδ hxy)

/-- top.haar.peter-weyl.proof step 1. Exchange the means on continuous functions
and pass to the Hilbert space by density. -/
theorem symmetric (sym : ∀ x, p x⁻¹ = p x) : (S μ p).toLinearMap.IsSymmetric := by
  have dense : DenseRange (J μ) := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  intro x y
  refine dense.induction_on₂ (p := fun u v => inner ℂ (S μ p u) v = inner ℂ u (S μ p v))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
  intro f h
  change inner ℂ (J μ (A μ p f)) (J μ h) = inner ℂ (J μ f) (J μ (A μ p h))
  rw [MeasureTheory.ContinuousMap.inner_toLp,MeasureTheory.ContinuousMap.inner_toLp]
  simp_rw [formula,← integral_conj,← integral_const_mul,← integral_mul_const]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards with a
    apply integral_congr_ae
    filter_upwards with b
    rw [show p (a⁻¹*b) = p (b⁻¹*a) by simpa using sym (b⁻¹*a)]
    simp
    ring
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold Function.uncurry
    fun_prop

def L (g : G) : C(G, ℂ) →L[ℂ] C(G, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun x => g*x,by fun_prop⟩

lemma commutes (f : C(G, ℂ)) (g : G) : L g (A μ p f) = A μ p (L g f) := by
  apply ContinuousMap.ext
  intro x
  change A μ p f (g*x) = _
  rw [formula,formula,← integral_mul_left_eq_self (fun y => f y * (p (y⁻¹*(g*x)) : ℂ)) g]
  simp [L,mul_assoc]

def translate (g : G) : H μ →ₗᵢ[ℂ] H μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g)

/-- top.haar.peter-weyl.proof step 1. Commutation extends from the dense
subspace of continuous functions to the Hilbert space. -/
theorem commutesL2 (g : G) (v : H μ) :
    translate μ g (S μ p v) = S μ p (translate μ g v) := by
  have dense : DenseRange (J μ) := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  refine dense.induction_on (p := fun u => translate μ g (S μ p u) =
    S μ p (translate μ g u)) v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  have eq (h : C(G, ℂ)) : translate μ g (J μ h) = J μ (L g h) := rfl
  change translate μ g (J μ (A μ p f)) = _
  rw [eq,eq,commutes]
  rfl

abbrev E (z : ℂ) := Module.End.eigenspace (A μ p).toLinearMap z

omit [μ.IsHaarMeasure] in
/-- top.haar.peter-weyl.proof step 2. A nonzero eigenvalue gives a
continuous representative by dividing the smoothed vector by the eigenvalue. -/
theorem representative {z : ℂ} (hz : z ≠ 0) {u : H μ} (hu : S μ p u = z • u) :
    ∃ f ∈ E μ p z, J μ f = u := by
  let f := z⁻¹ • T μ p u
  have e : J μ f = u := by
    unfold f
    rw [map_smul]
    change z⁻¹ • S μ p u = _
    rw [hu,inv_smul_smul₀ hz]
  refine ⟨f,Module.End.mem_eigenspace_iff.mpr ?_,e⟩
  change T μ p (J μ f) = _
  rw [e]
  exact (smul_inv_smul₀ hz _).symm

lemma est (z : ℂ) (g : G) (f : C(G, ℂ)) (hf : f ∈ E μ p z) : L g f ∈ E μ p z := by
  rw [Module.End.mem_eigenspace_iff] at hf ⊢
  change A μ p f = z • f at hf
  change A μ p (L g f) = _
  rw [← commutes, hf,map_smul]

lemma fin (z : ℂ) (hz : z ≠ 0) : FiniteDimensional ℂ (E μ p z) := by
  have cs : IsCompactOperator (S μ p) := (compact μ p).clm_comp (J μ)
  have := ContinuousLinearMap.finite_dimensional_eigenspace cs z hz
  let W := Module.End.eigenspace (S μ p).toLinearMap z
  have incl (f) (hf : f ∈ E μ p z) : J μ f ∈ W := by
    rw [Module.End.mem_eigenspace_iff] at hf ⊢
    change J μ (A μ p f) = _
    change A μ p f = _ at hf
    rw [hf,map_smul]
  exact FiniteDimensional.of_injective ((J μ).toLinearMap.restrict incl)
    (fun _ _ h => Subtype.ext (ContinuousMap.toLp_injective μ (𝕜 := ℂ) (p := 2)
      (congrArg Subtype.val h)))

def orbitRep (z : ℂ) : G →* (E μ p z →L[ℂ] E μ p z) where
  toFun g := (L g⁻¹).restrict (est μ p z g⁻¹)
  map_one' := by
    ext f x
    change f.val ((1 : G)⁻¹*x) = f.val x
    simp
  map_mul' g h := by
    ext f x
    change f.val ((g*h)⁻¹*x) = f.val (h⁻¹*(g⁻¹*x))
    simp [mul_assoc]

/-- top.haar.peter-weyl.proof step 2. The inverse translates act continuously
on the finite-dimensional eigenspace. Evaluation at one recovers the inverted coefficient. -/
theorem evaluation (z : ℂ) (hz : z ≠ 0) : Continuous (orbitRep μ p z) ∧
    ∀ f : E μ p z, ∀ x : G, (orbitRep μ p z x f).val 1 = f.val x⁻¹ := by
  have := fin μ p z hz
  constructor
  · apply continuous_clm_apply.mpr
    intro f
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun a : G × G => f.val (a.1⁻¹*a.2)
    fun_prop
  · intro f x
    change f.val (x⁻¹*1) = _
    rw [mul_one]

def modes (G : Type) [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsHaarMeasure ν] [IsProbabilityMeasure ν] :=
  ⨆ (q : C(G, ℝ)) (z : ℂ) (_ : z ≠ 0), E ν q z

/-- top.haar.peter-weyl.proof step 3. Apply the smoothing operator again
to turn spectral approximation in Hilbert norm into uniform approximation. -/
theorem twice (sym : ∀ x, p x⁻¹ = p x) (f : C(G, ℂ)) :
    A μ p (A μ p f) ∈ (modes G μ).topologicalClosure := by
  let W := ⨆ z, Module.End.eigenspace (S μ p).toLinearMap z
  have cs : IsCompactOperator (S μ p) := (compact μ p).clm_comp (J μ)
  have ort : Wᗮ = ⊥ := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    cs (symmetric μ p sym)
  have dense : W.topologicalClosure = ⊤ := by
    rw [← W.orthogonal_orthogonal_eq_closure,ort]; simp
  let B := (T μ p).comp (S μ p)
  have sub : W ≤ (modes G μ).comap B.toLinearMap := by
    apply iSup_le
    intro z u hu
    rw [Module.End.mem_eigenspace_iff] at hu
    change S μ p u = z • u at hu
    change T μ p (S μ p u) ∈ modes G μ
    rw [hu,map_smul]
    by_cases hz : z = 0
    · simp [hz]
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem p
    apply Submodule.mem_iSup_of_mem z
    apply Submodule.mem_iSup_of_mem hz
    rw [Module.End.mem_eigenspace_iff]
    change T μ p (S μ p u) = _
    rw [hu,map_smul]
  have h : J μ f ∈ closure (W : Set (H μ)) := by
    rw [← W.topologicalClosure_coe,dense]; trivial
  exact closure_minimal (t := B ⁻¹' ↑(modes G μ).topologicalClosure)
    (fun _ hu => (modes G μ).le_topologicalClosure (sub hu))
    ((modes G μ).isClosed_topologicalClosure.preimage B.continuous) h
omit [IsProbabilityMeasure μ] in
lemma normalized {δ : ℝ} (hd : 0 < δ) :
    ∃ q : C(G, ℝ), (∀ y, 0 ≤ q y) ∧ (∀ y, q y⁻¹ = q y) ∧
      (∫ y, q y ∂μ) = 1 ∧ ∀ y, δ ≤ dist y 1 → q y = 0 := by
  let k : C(G, ℝ) := ⟨fun y => max 0 (δ - max (dist y 1) (dist y⁻¹ 1)),by fun_prop⟩
  have pos (y) : 0 ≤ k y := le_max_left _ _
  let m := ∫ y, k y ∂μ
  have hm : 0 < m := integral_pos_of_integrable_nonneg_ne_zero k.continuous
    (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    pos (x := 1) (by simp [k,hd.ne',max_eq_right hd.le])
  refine ⟨⟨fun y => k y / m,k.continuous.div_const m⟩,fun y => div_nonneg (pos y) hm.le,
    fun y => ?_,?_,fun y hy => ?_⟩
  · simp [k,max_comm]
  · change (∫ y, k y / m ∂μ) = 1
    rw [integral_div]; exact div_self hm.ne'
  · have h : δ - max (dist y 1) (dist y⁻¹ 1) ≤ 0 := sub_nonpos.mpr (hy.trans (le_max_left _ _))
    simp [k,max_eq_left h]

lemma shiftFormula (sym : ∀ x, p x⁻¹ = p x) (h : C(G, ℂ)) (x : G) :
    A μ p h x = ∫ y, h (x*y) * (p y : ℂ) ∂μ := by
  rw [formula,← integral_mul_left_eq_self (fun y => h y * (p (y⁻¹*x) : ℂ)) x]
  simp [mul_assoc,sym]

omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
lemma estimate (pos : ∀ x, 0 ≤ p x) (mass : (∫ x, p x ∂μ) = 1)
    (u : C(G, ℂ)) (r : ℝ) (bd : ∀ y, p y ≠ 0 → ‖u y‖ ≤ r) :
    ‖∫ y, u y * (p y : ℂ) ∂μ‖ ≤ r := by
  have hint := p.continuous.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have h : (∫ y, r * p y ∂μ) = r := by rw [integral_const_mul,mass,mul_one]
  refine le_trans (norm_integral_le_of_norm_le (hint.const_mul r) ?_) h.le
  filter_upwards with y
  by_cases z : p y = 0
  · simp [z]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pos _)]
  exact mul_le_mul_of_nonneg_right (bd y z) (pos y)

/-- top.haar.peter-weyl.proof step 3. Symmetric bumps near one make the
square of convolution uniformly close to the identity. -/
theorem denseModes (f : C(G, ℂ)) : f ∈ (modes G μ).topologicalClosure := by
  apply (modes G μ).isClosed_topologicalClosure.closure_eq ▸
    (show f ∈ closure (↑(modes G μ).topologicalClosure : Set C(G, ℂ)) from ?_)
  rw [Metric.mem_closure_iff]
  intro ε hp
  have hc : Continuous fun a : G × G => f (a.1*a.2) := by fun_prop
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (ε/3) (by positivity)
  obtain ⟨q,pos,sym,mass,supp⟩ := normalized μ hd
  have contr (h : C(G, ℂ)) : ‖A μ q h‖ ≤ ‖h‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    rw [shiftFormula μ q sym]
    exact estimate μ q pos mass (L x h) _ (fun y _ => h.norm_coe_le_norm (x*y))
  have small : ‖A μ q f - f‖ ≤ ε/3 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [ContinuousMap.sub_apply,shiftFormula μ q sym]
    let u : C(G, ℂ) := ⟨fun y => f (x*y) - f x,by fun_prop⟩
    have e : (∫ y, u y * (q y : ℂ) ∂μ) = (∫ y, f (x*y) * (q y : ℂ) ∂μ) - f x := by
      have int (v : C(G, ℂ)) : Integrable (fun y => v y * (q y : ℂ)) μ :=
        (v.continuous.mul q.continuous.ofReal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp only [u,ContinuousMap.coe_mk,sub_mul]
      have i₁ : Integrable (fun y => f (x*y) * (q y : ℂ)) μ := int (L x f)
      have i₂ : Integrable (fun y => f x * (q y : ℂ)) μ := int (ContinuousMap.const G (f x))
      rw [integral_sub i₁ i₂,
        integral_const_mul,integral_complex_ofReal,mass]
      simp
    rw [← e]
    apply estimate μ q pos mass
    intro y hy
    have dy := lt_of_not_ge (mt (supp y) hy)
    have h := hδ (a := (x,y)) (b := (x,1)) (by simp [Prod.dist_eq,dy])
    simpa [u,dist_eq_norm] using h.le
  refine ⟨_,twice μ q sym f,?_⟩
  rw [dist_comm,dist_eq_norm]
  have h := contr (A μ q f - f)
  rw [map_sub] at h
  linarith [norm_sub_le_norm_sub_add_norm_sub (A μ q (A μ q f)) (A μ q f) f]

open Arche.Lessons.Haar.Unitary

/-- The irreducible representation is the restriction to W. -/
def Coefficient (f : C(G, ℂ)) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (r : G →* (V →L[ℂ] V)), Continuous r ∧
    ∃ W : Submodule ℂ V, Stable (alg r) W ∧ W ≠ ⊥ ∧
    (∀ U < W, Stable (alg r) U → U = ⊥) ∧
    ∃ v ∈ W, ∃ l : V →L[ℂ] ℂ, ∀ x, f x = l (r x v)

abbrev coeffSpan (G : Type) [Group G] [MetricSpace G] :=
  Submodule.span ℂ {f : C(G, ℂ) | Coefficient f}

include μ in
lemma decompose {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (r : G →* (V →L[ℂ] V)) (hc : Continuous r) (l : V →L[ℂ] ℂ) (v : V) :
    (⟨fun x => l (r x v),l.continuous.comp (hc.clm_apply continuous_const)⟩ : C(G, ℂ)) ∈
      coeffSpan G := by
  let c : V →ₗ[ℂ] C(G, ℂ) :=
    { toFun := fun u => ⟨fun x => l (r x u),l.continuous.comp (hc.clm_apply continuous_const)⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  change c v ∈ coeffSpan G
  by_cases hv : v = 0
  · simp [hv]
  have : Nontrivial V := ⟨v,0,hv⟩
  have split := (unitary r μ hc).2.1
  suffices ∀ W, Split (alg r) W → ∀ u ∈ W, c u ∈ coeffSpan G from this _ split v Submodule.mem_top
  intro W h
  induction h with
  | leaf U st nz simple =>
    intro u hu
    exact Submodule.subset_span
      (show Coefficient (c u) from ⟨V,inferInstance,inferInstance,inferInstance,r,hc,U,st,nz,simple,u,hu,l,fun _ => rfl⟩)
  | join U W _ _ _ a b =>
    intro u hu
    obtain ⟨i,hi,j,hj,rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.add_mem _ (a _ hi) (b _ hj)

-- The contragredient has matrix (ρ(x⁻¹))ᵗ, hence the conjugate matrix
-- in unitary coordinates. This construction needs no choice of basis.
def contra {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : G →* (V →L[ℂ] V)) : G →* ((V →L[ℂ] ℂ) →L[ℂ] (V →L[ℂ] ℂ)) where
  toFun x := (ContinuousLinearMap.compL ℂ V V ℂ).flip (r x⁻¹)
  map_one' := by
    ext l v
    change l (r (1 : G)⁻¹ v) = l v
    rw [inv_one,map_one]; rfl
  map_mul' x y := by
    ext l v
    change l (r (x*y)⁻¹ v) = l (r y⁻¹ (r x⁻¹ v))
    rw [mul_inv_rev,map_mul]; rfl

include μ in
lemma inverseCoeff {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (r : G →* (V →L[ℂ] V)) (hc : Continuous r) (l : V →L[ℂ] ℂ) (v : V)
    (f : C(G, ℂ)) (he : ∀ x, f x = l (r x⁻¹ v)) : f ∈ coeffSpan G := by
  have dc : Continuous (contra r) :=
    (ContinuousLinearMap.compL ℂ V V ℂ).flip.continuous.comp (hc.comp continuous_inv)
  have h := decompose μ (contra r) dc (ContinuousLinearMap.apply ℂ ℂ v) l
  exact (ContinuousMap.ext (g := ⟨fun x => l (r x⁻¹ v),by fun_prop⟩) he).symm ▸ h

/-- top.haar.peter-weyl.proof step 2. Invert the evaluation coefficient
using the contragredient, then split it into irreducible coefficients. -/
theorem modeCoeff (z : ℂ) (hz : z ≠ 0) : E μ p z ≤ coeffSpan G := by
  have := fin μ p z hz
  let r := orbitRep μ p z
  have hc : Continuous r := (evaluation μ p z hz).1
  intro f hf
  let u : E μ p z := ⟨f,hf⟩
  let l := (ContinuousMap.evalCLM ℂ (M := ℂ) (1 : G)).comp (E μ p z).subtypeL
  apply inverseCoeff μ r hc l u f
  intro x
  change f x = (orbitRep μ p z x⁻¹ u).val 1
  rw [(evaluation μ p z hz).2,inv_inv]

include μ in
/-- top.haar.peter-weyl.proof (a), uniform density. -/
theorem uniform : Dense (coeffSpan G : Set C(G, ℂ)) := by
  have sub : modes G μ ≤ coeffSpan G := iSup_le fun q => iSup_le fun z =>
    iSup_le fun hz => modeCoeff μ q z hz
  exact fun f => closure_mono (show (modes G μ : Set C(G, ℂ)) ⊆ coeffSpan G from sub)
    (denseModes μ f)

/-- top.haar.peter-weyl.proof (a), density for the Hilbert norm. -/
theorem hilbert : Dense (J μ '' (coeffSpan G : Set C(G, ℂ))) := by
  have dense : DenseRange (J μ) := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  exact dense.dense_image (J μ).continuous (uniform μ)

include μ in
/-- top.haar.peter-weyl.proof step 4. A coefficient separating x from
one gives a nonidentity action on its irreducible subspace. -/
theorem separates (x : G) (hx : x ≠ 1) : ∃ f : C(G, ℂ), Coefficient f ∧ f x ≠ f 1 := by
  by_contra! h
  let D := (ContinuousMap.evalCLM ℂ (M := ℂ) x) - ContinuousMap.evalCLM ℂ 1
  have sub : coeffSpan G ≤ LinearMap.ker D.toLinearMap := by
    apply Submodule.span_le.mpr
    intro f hf
    exact sub_eq_zero.mpr (h f hf)
  let f : C(G, ℂ) := ⟨fun t => (dist t 1 : ℂ),by fun_prop⟩
  have he : f x = f 1 := closure_minimal (t := {a : C(G, ℂ) | a x = a 1})
    (fun a ha => sub_eq_zero.mp (sub ha))
    (isClosed_eq (continuous_eval_const _) (continuous_eval_const _)) (uniform μ f)
  simp [f,hx] at he

open Arche.Lessons.Haar.Orthogonality Matrix

variable {ι : Type} {d : ι → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  [∀ i, Nonempty (d i)] (r : ∀ i, MatRep G (d i)) (hc : ∀ i, Continuous (r i))

abbrev Index (d : ι → Type) := Σ i, d i × d i

def cell (a : Index d) : C(G, ℂ) :=
  ⟨fun x => r a.1 x a.2.1 a.2.2,(hc a.1).matrix_elem _ _⟩

def scaled (a : Index d) : H μ :=
  (Real.sqrt (Fintype.card (d a.1)) : ℂ) • J μ (cell r hc a)

/-- Every irreducible restriction is equivalent to one of the chosen matrices. -/
def Exhausts : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (a : G →* (V →L[ℂ] V)), Continuous a →
    ∀ (W : Submodule ℂ V) (st : Stable (alg a) W), W ≠ ⊥ →
      (∀ U < W, Stable (alg a) U → U = ⊥) →
    ∃ (i : ι) (e : W ≃ₗ[ℂ] (d i → ℂ)), ∀ (x : G) (v : W),
      e ⟨a x v,st x v v.property⟩ = (r i x).mulVec (e v)

lemma total (ex : Exhausts r) :
    ⊤ ≤ (Submodule.span ℂ (range (scaled μ r hc))).topologicalClosure := by
  let P := Submodule.span ℂ (range (scaled μ r hc))
  have sub : coeffSpan G ≤ P.comap (J μ).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro f ⟨V,add,space,dim,a,ha,W,st,nz,simple,v,hv,l,eq⟩
    obtain ⟨i,e,he⟩ := ex V a ha W st nz simple
    let u : W := ⟨v,hv⟩
    let b := e u
    let t := (l.toLinearMap.comp W.subtype).comp e.symm.toLinearMap
    have expand (w : d i → ℂ) : t w = ∑ j, w j * t (Pi.single j 1) := by
      conv_lhs => rw [← Finset.univ_sum_single w, _root_.map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← smul_eq_mul,← map_smul,← Pi.single_smul,smul_eq_mul,mul_one]
    have repr : f = ∑ j, ∑ k, (b k * t (Pi.single j 1)) • cell r hc ⟨i,j,k⟩ := by
      apply ContinuousMap.ext
      intro x
      have ev : f x = t ((r i x).mulVec b) := by
        unfold b
        rw [← he x u]
        simp [t,u,eq]
      rw [ev, expand]
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,cell,ContinuousMap.coe_mk,
        Matrix.mulVec,dotProduct,Finset.sum_mul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    change J μ f ∈ P
    rw [repr,_root_.map_sum]
    apply P.sum_mem
    intro j _
    rw [_root_.map_sum]
    apply P.sum_mem
    intro k _
    rw [map_smul]
    apply P.smul_mem
    exact (P.smul_mem_iff (show (Real.sqrt (Fintype.card (d i)) : ℂ) ≠ 0 by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)).ne')).mp
      (Submodule.subset_span (mem_range_self (f := scaled μ r hc) ⟨i,j,k⟩))
  intro y _
  exact closure_mono (show J μ '' (coeffSpan G : Set C(G, ℂ)) ⊆ P from
    by rintro _ ⟨f,hf,rfl⟩; exact sub hf) (hilbert μ y)

/-- top.haar.peter-weyl.proof (b). Rescale the orthogonal entries and use
the equivalences to pass from all irreducible coefficients to this family. -/
theorem basis (ex : Exhausts r) (hu : ∀ i x, r i x⁻¹ = (r i x)ᴴ)
    [∀ i, (rep (r i)).IsIrreducible]
    (distinct : ∀ i j, i ≠ j → IsEmpty (Representation.Equiv (rep (r j)) (rep (r i)))) :
    ∃ B : HilbertBasis (Index d) ℂ (H μ), ⇑B = scaled μ r hc := by
  classical
  have ort : Orthonormal ℂ (scaled μ r hc) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,j,k⟩ ⟨l,m,n⟩
    unfold scaled
    rw [inner_smul_left,inner_smul_right,MeasureTheory.ContinuousMap.inner_toLp]
    simp only [cell,ContinuousMap.coe_mk,Complex.conj_ofReal]
    by_cases h : i = l
    · subst l
      rw [same μ _ (hc i) (hu i)]
      have sq : (Real.sqrt (Fintype.card (d i)) : ℂ) *
          (Real.sqrt (Fintype.card (d i)) : ℂ) = Fintype.card (d i) := by
        rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
      rw [← mul_assoc,sq]
      by_cases hj : j = m <;> by_cases hk : k = n <;>
        simp [hj,hk,Ne.symm,Fintype.card_ne_zero]
    · have := distinct l i (Ne.symm h)
      rw [different μ _ _ (hc l) (hc i) (hu i)]
      simp [h]
  exact ⟨HilbertBasis.mk ort (total μ r hc ex),HilbertBasis.coe_mk _ _⟩
/-- top.haar.peter-weyl.proof (a)–(c). The separating representation is
the irreducible restriction to W, where x moves v. -/
theorem peterWeyl :
    Dense (coeffSpan G : Set C(G, ℂ)) ∧ Dense (J μ '' (coeffSpan G : Set C(G, ℂ))) ∧
    (∀ (κ : Type) (n : κ → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
      [∀ i, Nonempty (n i)] (a : ∀ i, MatRep G (n i)) (ca : ∀ i, Continuous (a i)),
      Exhausts a → (∀ i x, a i x⁻¹ = (a i x)ᴴ) → (∀ i, (rep (a i)).IsIrreducible) →
      (∀ i j, i ≠ j → IsEmpty (Representation.Equiv (rep (a j)) (rep (a i)))) →
      ∃ B : HilbertBasis (Index n) ℂ (H μ), ⇑B = scaled μ a ca) ∧
    (∀ x : G, x ≠ 1 →
      ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
        (_ : FiniteDimensional ℂ V) (a : G →* (V →L[ℂ] V)), Continuous a ∧
        ∃ W : Submodule ℂ V, Stable (alg a) W ∧ W ≠ ⊥ ∧
        (∀ U < W, Stable (alg a) U → U = ⊥) ∧ ∃ v ∈ W, a x v ≠ v) := by
  refine ⟨uniform μ,hilbert μ,?_,?_⟩
  · intro κ n ft de ne a ca ex hu ir hd
    exact basis μ a ca ex hu hd
  · intro x hx
    obtain ⟨f,⟨V,add,space,dim,a,ha,W,st,nz,simple,v,hv,l,eq⟩,hne⟩ := separates μ x hx
    exact ⟨V,add,space,dim,a,ha,W,st,nz,simple,v,hv,fun h => hne (by rw [eq,eq,h,map_one]; rfl)⟩
end Arche.Lessons.Haar.PeterWeyl
