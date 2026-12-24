import Arche.Lessons.Convex.Separation
import Arche.Lessons.Manifolds.DegreeTwo
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Brouwer's fixed point theorem from the degree modulo two of one map in one more dimension. -/

open Set Filter Topology TauCeti Metric MeasureTheory Arche.Lessons.Convex.Separation
open scoped Manifold ContDiff RealInnerProductSpace Convolution

namespace Arche.Lessons.Manifolds.BrouwerModTwo
open DegreeTwo

variable {E : Type*} [NormedAddCommGroup E]

section smooth
variable [NormedSpace ℝ E]

/-- The map `G (t, x) = (t, x - t g x)`. -/
def joined (g : E → E) (z : ℝ × E) : ℝ × E := (z.1, z.2 - z.1 • g z.2)

variable {g : E → E}

theorem joined_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (joined g) :=
  contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul (hg.comp contDiff_snd)))

/-- If `G (t, x) = (t, y)`, then `|x| ≤ |y| + |t| b`. So `G` is proper. -/
theorem joined_proper [FiniteDimensional ℝ E] (hg : Continuous g) {b : ℝ} (hb : ∀ x, ‖g x‖ ≤ b) :
    Proper (joined g) := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have cont : Continuous (joined g) :=
    continuous_fst.prodMk (continuous_snd.sub (continuous_fst.smul (hg.comp continuous_snd)))
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  refine (isCompact_closedBall (0 : ℝ × E) (max R (R + R * b))).of_isClosed_subset
    (hK.isClosed.preimage cont) ?_
  rintro ⟨t, x⟩ hz
  have n1 : ‖t‖ ≤ R := (norm_fst_le (joined g (t, x))).trans (hR _ hz)
  have n2 : ‖x - t • g x‖ ≤ R := (norm_snd_le (joined g (t, x))).trans (hR _ hz)
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le_max n1 ?_
  calc ‖x‖ = ‖(x - t • g x) + t • g x‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - t • g x‖ + ‖t • g x‖ := norm_add_le _ _
    _ ≤ R + R * b := by
      rw [norm_smul]
      gcongr
      · exact (norm_nonneg t).trans n1
      · exact hb x

/-- The only preimage of `(0, 0)` is `(0, 0)`. -/
theorem joined_fibre : joined g ⁻¹' {(0, 0)} = {(0, 0)} := by
  ext ⟨t, x⟩
  simp only [joined, mem_preimage, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by simpa using h⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The derivative at `(0, 0)` is `(τ, ξ) ↦ (τ, ξ - τ g 0)`, so `(0, 0)` is a regular value. -/
theorem joined_regular (hg : ContDiff ℝ ∞ g) :
    IsRegularValue 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (joined g) (0, 0) := by
  intro z hz
  have hz' : z = (0, 0) := by
    have : z ∈ joined g ⁻¹' {(0, 0)} := hz
    rwa [joined_fibre] at this
  subst hz'
  rw [isRegularPoint_iff_surjective_fderiv]
  have f1 : HasFDerivAt (Prod.fst : ℝ × E → ℝ) (.fst ℝ ℝ E) ((0, 0) : ℝ × E) := hasFDerivAt_fst
  have f2 : HasFDerivAt (Prod.snd : ℝ × E → E) (.snd ℝ ℝ E) ((0, 0) : ℝ × E) := hasFDerivAt_snd
  have dg := (hg.differentiable (by simp) (0 : E)).hasFDerivAt.comp ((0, 0) : ℝ × E) f2
  have h := (f1.prodMk (f2.sub (f1.smul dg))).fderiv
  change Function.Surjective (fderiv ℝ
    (fun z : ℝ × E => (z.1, z.2 - z.1 • g z.2)) (0, 0))
  rintro ⟨τ, ξ⟩
  refine ⟨(τ, ξ + τ • g 0), ?_⟩
  refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (τ, ξ + τ • g 0)) h).trans ?_
  simp

/-- Step 1: a smooth bounded map has a fixed point. -/
theorem smooth_bounded [FiniteDimensional ℝ E] (hg : ContDiff ℝ ∞ g) {b : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ b) : ∃ x, g x = x := by
  have sm := (joined_smooth hg).contMDiff
  have pr := joined_proper hg.continuous hb
  have one : deg₂ 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (joined g) = 1 := by
    rw [deg₂_eq rfl sm pr (joined_regular hg), joined_fibre, ncard_singleton]
  obtain ⟨⟨t, x⟩, h⟩ := surjective rfl sm pr one (1, 0)
  obtain ⟨rfl, h2⟩ := Prod.mk.inj h
  refine ⟨x, ?_⟩
  simpa using (sub_eq_zero.mp h2).symm

end smooth

variable [InnerProductSpace ℝ E] {C : Set E}

/-- The nearest point depends on the point with Lipschitz constant one: add the two inequalities
for the angle. -/
theorem nearest_dist (cv : Convex ℝ C) {x y p q : E} (hp : p ∈ C) (hq : q ∈ C)
    (hx : Best C x p) (hy : Best C y q) : dist p q ≤ dist x y := by
  have sum : ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
    have a := angle cv hp hx q hq
    have b := angle cv hq hy p hp
    have e : ‖p - q‖ ^ 2 - ⟪x - y, p - q⟫ = ⟪x - p, q - p⟫ + ⟪y - q, p - q⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      ring
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  rcases (norm_nonneg (p - q)).eq_or_lt with h | h
  · exact h ▸ norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    rw [← sq]
    exact sum.trans (real_inner_le_norm _ _)

/-- If a bounded continuous map has no fixed point, `|x - h x|` is bounded below. -/
theorem gap [FiniteDimensional ℝ E] {h : E → E} (ch : Continuous h) {b : ℝ}
    (hb : ∀ x, ‖h x‖ ≤ b) (no : ∀ x, h x ≠ x) : ∃ δ > 0, ∀ x, δ ≤ ‖x - h x‖ := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  obtain ⟨m, -, hm⟩ := (isCompact_closedBall (0 : E) (b + 1)).exists_isMinOn
    ⟨0, mem_closedBall_self (by linarith)⟩ (continuous_id.sub ch).norm.continuousOn
  refine ⟨min 1 ‖m - h m‖, lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (no m).symm)),
    fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : E) (b + 1)
  · exact (min_le_right _ _).trans (hm hx)
  · rw [mem_closedBall_zero_iff, not_le] at hx
    refine (min_le_left _ _).trans ?_
    linarith [norm_sub_norm_le x (h x), hb x]

/-- Averaging with a smooth function of integral one: a bounded uniformly continuous map is
uniformly close to a smooth map. -/
theorem average [FiniteDimensional ℝ E] {h : E → E} (uh : UniformContinuous h) {δ : ℝ}
    (hδ : 0 < δ) : ∃ g : E → E, ContDiff ℝ ∞ g ∧ ∀ x, ‖g x - h x‖ < δ := by
  borelize E
  obtain ⟨η, hη, close⟩ := Metric.uniformContinuous_iff.mp uh (δ / 2) (by positivity)
  let β : ContDiffBump (0 : E) := ⟨η / 2, η, by positivity, by linarith⟩
  let μ : Measure E := volume
  refine ⟨β.normed μ ⋆[.lsmul ℝ ℝ, μ] h, ?_, fun x => ?_⟩
  · exact β.hasCompactSupport_normed.contDiff_convolution_left _ β.contDiff_normed
      uh.continuous.locallyIntegrable
  · rw [← dist_eq_norm]
    refine (β.dist_normed_convolution_le uh.continuous.aestronglyMeasurable
      fun z hz => (close hz).le).trans_lt (by linarith)

/-- top.simplicial.brouwer.proof-by-counting-modulo-two. A continuous map of a nonempty compact
convex set in a finite-dimensional Euclidean space to itself has a fixed point. -/
theorem brouwer [FiniteDimensional ℝ E] (hC : IsCompact C) (hn : C.Nonempty) (cv : Convex ℝ C)
    (f : C → C) (hf : Continuous f) : ∃ x, f x = x := by
  choose π hp hπ using fun x => attain hC.isClosed hn x
  have lip : LipschitzWith 1 fun x => (⟨π x, hp x⟩ : C) := LipschitzWith.of_dist_le_mul
    fun x y => by
      rw [NNReal.coe_one, one_mul]
      exact nearest_dist cv (hp x) (hp y) (hπ x) (hπ y)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let h : E → E := fun x => f ⟨π x, hp x⟩
  have uh : UniformContinuous h := uniformContinuous_subtypeVal.comp
    ((CompactSpace.uniformContinuous_of_continuous hf).comp lip.uniformContinuous)
  obtain ⟨b, hb⟩ := hC.isBounded.exists_norm_le
  have bh (x : E) : ‖h x‖ ≤ b := hb _ (f _).2
  by_contra! no
  have noh (x : E) : h x ≠ x := by
    intro hx
    have xC : x ∈ C := hx ▸ (f ⟨π x, hp x⟩).2
    have px : π x = x := by
      have := hπ x x xC
      rw [sub_self, norm_zero] at this
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp this)).symm
    refine no ⟨x, xC⟩ (Subtype.ext ?_)
    have e : (⟨π x, hp x⟩ : C) = ⟨x, xC⟩ := Subtype.ext px
    rw [← e]
    exact hx.trans px.symm
  obtain ⟨δ, hδ, far⟩ := gap uh.continuous bh noh
  obtain ⟨g, sg, near⟩ := average uh hδ
  obtain ⟨x, hx⟩ := smooth_bounded sg (b := b + δ) fun x => by
    linarith [norm_sub_norm_le (g x) (h x), near x, bh x]
  have := near x
  rw [hx] at this
  exact absurd (far x) (not_le.mpr this)

end Arche.Lessons.Manifolds.BrouwerModTwo
