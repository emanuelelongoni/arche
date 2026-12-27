import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Basis
open Set MeasureTheory Measure Module
open scoped ComplexConjugate InnerProductSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] (G : C(X × X, ℝ))

abbrev H := Lp ℂ 2 μ
abbrev J : C(X, ℂ) →L[ℂ] H μ := ContinuousMap.toLp 2 μ ℂ

def row (x : X) : C(X, ℂ) := ⟨fun y => G (x,y), by fun_prop⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma rows : Continuous (row G) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : X × X => (G z : ℂ)
  fun_prop

def T : H μ →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => inner ℂ (J μ (row G x)) u,
        ((J μ).continuous.comp (rows G)).inner continuous_const⟩
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [inner_smul_right] }
    (‖J μ‖ * ‖G‖) (by
      intro u
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      apply (norm_inner_le_norm (J μ (row G x)) u).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply ((J μ).le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro y
      change ‖(G (x,y) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact G.norm_coe_le_norm _)

abbrev S := (J μ).comp (T μ G)
def A := (T μ G).comp (J μ)

lemma formula (u : C(X, ℂ)) (x : X) :
    A μ G u x = ∫ y, u y * (G (x,y) : ℂ) ∂μ := by
  change inner ℂ (J μ (row G x)) (J μ u) = _
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp [row]

-- The Arzelà–Ascoli argument for a continuous kernel, following Haar.PeterWeyl.
theorem compact : IsCompactOperator (T μ G) := by
  let e := (ContinuousMap.isometryEquivBoundedOfCompact X ℂ).toHomeomorph
  change IsCompactOperator (T μ G).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (T μ G).toLinearMap
    (by norm_num : (0:ℝ) < 1),← e.isCompact_image,e.image_closure]
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖T μ G‖)
    (isCompact_closedBall _ _)
  · rintro _ x ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    exact ((T μ G u).norm_coe_le_norm x).trans (((T μ G).le_opNorm u).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu))
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hp
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ((J μ).continuous.comp (rows G))) ε hp
  refine ⟨δ,hd,?_⟩
  rintro x y hxy ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  change dist (inner ℂ (J μ (row G x)) u) (inner ℂ (J μ (row G y)) u) < ε
  rw [dist_eq_norm,← inner_sub_left]
  exact ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)).trans_lt
    (by rw [← dist_eq_norm]; exact hδ hxy)

theorem symmetric (sym : ∀ x y, G (x,y) = G (y,x)) : (S μ G).toLinearMap.IsSymmetric := by
  have dense : DenseRange (J μ) := ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  intro x y
  refine dense.induction_on₂ (p := fun u v => inner ℂ (S μ G u) v = inner ℂ u (S μ G v))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
  intro u v
  change inner ℂ (J μ (A μ G u)) (J μ v) = inner ℂ (J μ u) (J μ (A μ G v))
  rw [MeasureTheory.ContinuousMap.inner_toLp,MeasureTheory.ContinuousMap.inner_toLp]
  simp_rw [formula,← integral_conj,← integral_const_mul,← integral_mul_const]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards with a
    apply integral_congr_ae
    filter_upwards with b
    rw [sym a b]
    simp
    ring
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold Function.uncurry
    fun_prop

/-- Green's property means that each continuous load has a solution given by
the kernel. L need only agree with the differential operator on admissible
functions. The equation is used just there and at zero. -/
theorem completeness [μ.IsOpenPosMeasure] (sym : ∀ x y, G (x,y) = G (y,x))
    (L : C(X, ℂ) → X → ℂ) (adm : C(X, ℂ) → Prop) (h0 : L 0 = 0)
    (green : ∀ f : C(X, ℂ), adm (A μ G f) ∧ L (A μ G f) = ⇑f)
    (g : C(X, ℂ)) (perp : ∀ (z : ℂ) (v : C(X, ℂ)), adm v → v ≠ 0 → L v = z • ⇑v →
      (∫ x, g x * conj (v x) ∂μ) = 0) : g = 0 := by
  have cs : IsCompactOperator (S μ G) := (compact μ G).clm_comp (J μ)
  have hs := symmetric μ G sym
  let W := ⨆ z, Module.End.eigenspace (S μ G).toLinearMap z
  have bot : Wᗮ = ⊥ := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot cs hs
  have test : S μ G (J μ g) ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.iSup_induction _ (motive := fun u => inner ℂ u (S μ G (J μ g)) = 0)
      hu ?_ (by simp) (fun x y hx hy => by rw [inner_add_left,hx,hy,add_zero])
    intro z u he
    rw [Module.End.mem_eigenspace_iff] at he
    change S μ G u = z • u at he
    refine (hs u (J μ g)).symm.trans ?_
    change inner ℂ (S μ G u) (J μ g) = 0
    by_cases hz : z = 0
    · simp [he,hz]
    let v := T μ G u
    change inner ℂ (J μ v) (J μ g) = 0
    by_cases hv : v = 0
    · simp [hv]
    have rep : J μ (z⁻¹ • v) = u := by
      rw [map_smul]
      change z⁻¹ • S μ G u = u
      rw [he, inv_smul_smul₀ hz]
    have eq : A μ G (z⁻¹ • v) = v := by
      change T μ G (J μ (z⁻¹ • v)) = v
      rw [rep]
    have sol := green (z⁻¹ • v)
    rw [eq] at sol
    rw [MeasureTheory.ContinuousMap.inner_toLp]
    exact perp _ _ sol.1 hv sol.2
  rw [bot, Submodule.mem_bot] at test
  have e : A μ G g = 0 := by
    apply (show Function.Injective (J μ) from ContinuousMap.toLp_injective μ)
    rw [map_zero]
    exact test
  apply ContinuousMap.coe_injective
  exact (green g).2.symm.trans (by rw [e,h0]; rfl)

lemma positive {a b : ℝ} (hab : a < b) : (volume.comap (Subtype.val : Icc a b → ℝ)).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨D, hD, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x,hx⟩ := hne
  have hc : x.val ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact x.prop
  have ne := mem_closure_iff.mp hc D hD hx
  change (volume.comap (Subtype.val : Icc a b → ℝ)) _ ≠ 0
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply]
  refine ne_of_gt (((hD.inter isOpen_Ioo).measure_pos volume ne).trans_le (measure_mono ?_))
  intro y hy
  exact ⟨⟨y,Ioo_subset_Icc_self hy.2⟩, hy.1, rfl⟩


abbrev length (a b : ℝ) := volume.comap (Subtype.val : Icc a b → ℝ)

instance finite (a b : ℝ) : IsFiniteMeasure (length a b) := by
  constructor
  rw [length, (MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply,
    image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

variable {a b : ℝ}

def extend (u : C(Icc a b, ℂ)) (x : ℝ) : ℂ :=
  if h : x ∈ Icc a b then u ⟨x,h⟩ else 0

def admissible (α β γ δ : ℝ) (u : C(Icc a b, ℂ)) : Prop :=
  ContDiffOn ℝ 2 (extend u) (Icc a b) ∧
    α • extend u a + β • derivWithin (extend u) (Icc a b) a = 0 ∧
    γ • extend u b + δ • derivWithin (extend u) (Icc a b) b = 0

def L (p q : ℝ → ℝ) (u : C(Icc a b, ℂ)) (x : Icc a b) :=
  -derivWithin (fun t => p t • derivWithin (extend u) (Icc a b) t) (Icc a b) x + q x • u x

lemma L_zero (p q : ℝ → ℝ) : L (a := a) (b := b) p q 0 = 0 := by
  have e : extend (0 : C(Icc a b, ℂ)) = Function.const ℝ (0 : ℂ) := by
    ext x; simp [extend]
  funext x
  simp [L, e]

theorem certificate (hab : a < b) (p q : ℝ → ℝ) (α β γ δ : ℝ)
    (K : C(Icc a b × Icc a b, ℝ)) (sym : ∀ x y, K (x,y) = K (y,x))
    (green : ∀ f u : C(Icc a b, ℂ),
      (∀ x, u x = ∫ y, (K (x,y) : ℂ) * f y ∂length a b) →
      admissible α β γ δ u ∧ L p q u = ⇑f)
    (g : C(Icc a b, ℂ))
    (perp : ∀ (z : ℂ) (v : C(Icc a b, ℂ)), admissible α β γ δ v → v ≠ 0 →
      L p q v = z • ⇑v → (∫ x, g x * conj (v x) ∂length a b) = 0) :
    g = 0 := by
  let _ : (length a b).IsOpenPosMeasure := positive hab
  apply completeness (length a b) K sym (L p q) (admissible α β γ δ) (L_zero p q) _ g perp
  intro f
  apply green
  intro x
  rw [formula]
  simp_rw [mul_comm]

end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Basis
