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
    (L : C(X, ℂ) → C(X, ℂ)) (adm : C(X, ℂ) → Prop) (h0 : L 0 = 0)
    (green : ∀ f : C(X, ℂ), adm (A μ G f) ∧ L (A μ G f) = f)
    (g : C(X, ℂ)) (perp : ∀ (z : ℂ) (v : C(X, ℂ)), adm v → v ≠ 0 → L v = z • v →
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
    rw [← hs u (J μ g)]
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
  exact (green g).2.symm.trans (by rw [e,h0])

#check volume_comap
#check MeasurableEmbedding.comap_apply
#check IsOpen.isOpen_inter_preimage
#check isOpen_induced_iff
#check MeasureSpace.volume
#check Icc_subset_closure_interior
#check closure_Ioo
