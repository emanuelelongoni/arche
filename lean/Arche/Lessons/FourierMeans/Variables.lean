import Arche.Lessons.FourierMeans.OneVariable
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The transform in all variables as a product of transforms in one variable

Auxiliary file for `Transform.lean`: the second step of `ana.multipliers.transform.proof`, and the inversion
and the equality of the mean squares in one variable, which the third step uses.
-/

open MeasureTheory Complex ComplexConjugate
open scoped SchwartzMap FourierTransform RealInnerProductSpace Real

namespace Arche.Lessons.FourierMeans.Variables
noncomputable section
set_option linter.unusedSectionVars false

open OneVariable

variable {E T U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

lemma inner_prod (x : WithLp 2 (T × U)) (a : T) (b : U) :
    ⟪x, WithLp.toLp 2 (a, b)⟫ = ⟪x.fst, a⟫ + ⟪x.snd, b⟫ := rfl

/-- The variables of `A` and of `B` together, if they are orthogonal. -/
def pair (A : T →ₗᵢ[ℝ] E) (B : U →ₗᵢ[ℝ] E) (h : ∀ t u, ⟪A t, B u⟫ = 0) : WithLp 2 (T × U) →ₗᵢ[ℝ] E where
  toFun x := A x.fst + B x.snd
  map_add' x y := by simp only [WithLp.add_fst, WithLp.add_snd, map_add]; abel
  map_smul' a x := by simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_add, RingHom.id_apply]
  norm_map' x := by
    change ‖A x.fst + B x.snd‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, h, WithLp.prod_norm_sq_eq_of_L2,
      A.norm_map, B.norm_map]
    ring

section
variable {A : T →ₗᵢ[ℝ] E} {B : U →ₗᵢ[ℝ] E} (h : ∀ t u, ⟪A t, B u⟫ = 0)

lemma pair_apply (x : WithLp 2 (T × U)) : pair A B h x = A x.fst + B x.snd := rfl

lemma R_pair (ξ : E) : R (pair A B h) ξ = WithLp.toLp 2 (R A ξ, R B ξ) :=
  ext_inner_left ℝ fun x => by
    rw [inner_R, pair_apply, inner_add_left, inner_prod, ← inner_R, ← inner_R]

include h in
lemma R_cross (t : T) : R B (A t) = 0 :=
  ext_inner_left ℝ fun u => by rw [inner_R, real_inner_comm, h, inner_zero_right]

variable [MeasurableSpace T] [BorelSpace T] [MeasurableSpace U] [BorelSpace U]

/-- The integrand in both variables. -/
def Φ (c : ℝ) (A : T →ₗᵢ[ℝ] E) (B : U →ₗᵢ[ℝ] E) (f : E → ℂ) (ξ : E) (t : T) (u : U) : ℂ :=
  ker c A ξ t * ker c B ξ u * f (ξ - A (R A ξ) - B (R B ξ) + A t + B u)

include h in
lemma double (c : ℝ) (f : E → ℂ) (ξ : E) :
    K c A (K c B f) ξ = ∫ t, ∫ u, Φ c A B f ξ t u := by
  unfold K
  congr 1; funext t
  rw [← integral_const_mul]
  congr 1; funext u
  have e : R B (Pr A ξ + A t) = R B ξ := by
    rw [map_add, Pr_apply, map_sub, R_cross h, R_cross h, sub_zero, add_zero]
  have e2 : ker c B (Pr A ξ + A t) u = ker c B ξ u := by unfold ker; rw [e]
  rw [e2, Pr_apply B, e, Pr_apply A, Φ]
  rw [show ξ - A (R A ξ) + A t - B (R B ξ) + B u = ξ - A (R A ξ) - B (R B ξ) + A t + B u by abel]
  ring

lemma pair_integrand (c : ℝ) (f : E → ℂ) (ξ : E) (x : WithLp 2 (T × U)) :
    ker c (pair A B h) ξ x * f (Pr (pair A B h) ξ + pair A B h x) = Φ c A B f ξ x.fst x.snd := by
  have e : ker c (pair A B h) ξ x = ker c A ξ x.fst * ker c B ξ x.snd := by
    unfold ker
    rw [R_pair, inner_prod, ← Complex.exp_add]
    congr 1; push_cast; ring
  have p : Pr (pair A B h) ξ + pair A B h x = ξ - A (R A ξ) - B (R B ξ) + A x.fst + B x.snd := by
    rw [Pr_apply, R_pair]
    change ξ - (A (R A ξ) + B (R B ξ)) + (A x.fst + B x.snd) = _
    abel
  rw [e, p, Φ]

include h in
lemma Φ_integrable (c : ℝ) (f : 𝓢(E, ℂ)) (ξ : E) :
    Integrable (fun p : T × U => Φ c A B f ξ p.1 p.2) (volume.prod volume) := by
  have i := (integrand_integrable c (pair A B h) f ξ ξ).congr (ae_of_all _ (pair_integrand h c f ξ))
  exact ((WithLp.volume_preserving_toLp T U).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (T × U)).measurableEmbedding).mpr i

/-- Fubini's theorem: first the variables of `B` and then those of `A`, or all at once. -/
lemma K_pair (c : ℝ) (f : 𝓢(E, ℂ)) (ξ : E) : K c (pair A B h) f ξ = K c A (K c B f) ξ := by
  rw [double h, K, integral_congr_ae (ae_of_all _ (pair_integrand h c f ξ)),
    ← (WithLp.volume_preserving_toLp T U).integral_comp
    (MeasurableEquiv.toLp 2 (T × U)).measurableEmbedding]
  exact integral_prod _ (Φ_integrable h c f ξ)

include h in
/-- The transforms in different variables commute. -/
theorem K_comm (c : ℝ) (f : 𝓢(E, ℂ)) (ξ : E) : K c A (K c B f) ξ = K c B (K c A f) ξ := by
  rw [double h, double (fun u t => by rw [real_inner_comm, h]), integral_integral_swap (Φ_integrable h c f ξ)]
  refine integral_congr_ae (ae_of_all _ fun u => integral_congr_ae (ae_of_all _ fun t => ?_))
  change Φ c A B f ξ t u = Φ c B A f ξ u t
  rw [Φ, Φ, show ξ - A (R A ξ) - B (R B ξ) + A t + B u = ξ - B (R B ξ) - A (R A ξ) + B u + A t by abel]
  ring

end

/-! ### All variables of `ℝⁿ`, one after the other -/

section Coordinates
variable {n : ℕ}

/-- The space `ℝⁿ`. -/
abbrev Sp (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The direction of the `j`-th axis. -/
abbrev e (j : Fin n) : Sp n := EuclideanSpace.single j 1

lemma norm_e (j : Fin n) : ‖e j‖ = 1 := by simp

lemma inner_e (j : Fin n) (x : Sp n) : ⟪e j, x⟫ = x j := by simp [EuclideanSpace.inner_single_left]

/-- The `j`-th axis, `t ↦ t e_j`. -/
def axis (j : Fin n) : ℝ →ₗᵢ[ℝ] Sp n := LinearIsometry.toSpanSingleton ℝ (Sp n) (norm_e j)

lemma axis_apply (j : Fin n) (t : ℝ) : axis j t = t • e j := rfl

lemma R_axis (j : Fin n) (ξ : Sp n) : R (axis j) ξ = ξ j := by
  have h := inner_R (axis j) 1 ξ
  rw [axis_apply, one_smul, inner_e] at h
  simpa using h

lemma axis_adapted (j : Fin n) : Adapted (EuclideanSpace.basisFun (Fin n) ℝ) (axis j) := by
  intro i
  rw [EuclideanSpace.basisFun_apply]
  by_cases h : i = j
  · exact Or.inl ⟨1, by rw [axis_apply, one_smul, h]⟩
  · right; rw [R_axis]; simp [Ne.symm h]

/-- For `c = -1` this is `F_j f(ξ) = ∫ f(ξ₁, …, t, …, ξ_n) e^(-2πi t ξ_j) dt`, the transform in the variable
`x_j`. -/
lemma K_axis (c : ℝ) (j : Fin n) (f : Sp n → ℂ) (ξ : Sp n) : K c (axis j) f ξ =
    ∫ t : ℝ, cexp ((2 * π * c * (t * ξ j) : ℝ) * I) * f (WithLp.toLp 2 (Function.update ξ j t)) := by
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change ker c (axis j) ξ t * f (Pr (axis j) ξ + axis j t) = _
  have p : Pr (axis j) ξ + axis j t = WithLp.toLp 2 (Function.update ξ j t) := by
    ext i
    rw [Pr_apply, R_axis, axis_apply, axis_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [p, ker, R_axis]
  simp [mul_comm t]

/-- `F_j f` (for `c = -1`) and `G_j f` (for `c = 1`) as Schwartz functions. -/
def Kj {c : ℝ} (hc : c ≠ 0) (j : Fin n) (f : 𝓢(Sp n, ℂ)) : 𝓢(Sp n, ℂ) :=
  (K_schwartz hc (axis_adapted j) f).choose

lemma Kj_coe {c : ℝ} (hc : c ≠ 0) (j : Fin n) (f : 𝓢(Sp n, ℂ)) : ⇑(Kj hc j f) = K c (axis j) f :=
  (K_schwartz hc (axis_adapted j) f).choose_spec

/-- `F_{j₁} F_{j₂} ⋯ f` for a list of variables. -/
def iter {c : ℝ} (hc : c ≠ 0) (l : List (Fin n)) (f : 𝓢(Sp n, ℂ)) : 𝓢(Sp n, ℂ) := l.foldr (Kj hc) f

/-- For different variables this is the transform in all of them at once. -/
lemma frames {c : ℝ} (hc : c ≠ 0) (l : List (Fin n)) (hl : l.Nodup) :
    ∃ (T : Type) (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T)
      (_ : MeasurableSpace T) (_ : BorelSpace T) (A : T →ₗᵢ[ℝ] Sp n),
      (∀ j, j ∉ l → ∀ t, A t j = 0) ∧ (∀ j ∈ l, ∃ t, A t = e j) ∧
      ∀ f : 𝓢(Sp n, ℂ), ⇑(iter hc l f) = K c A f := by
  induction l with
  | nil =>
    refine ⟨EuclideanSpace ℝ (Fin 0), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ⟨0, fun x => by simp [Subsingleton.elim x 0]⟩, fun j _ t => rfl, by simp, fun f => ?_⟩
    funext ξ
    have v : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      have := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage (s := Set.univ) nullMeasurableSet_univ
      rw [Set.preimage_univ] at this
      rw [Measure.real, this, volume_pi, Measure.pi_of_empty]
      simp
    let O : EuclideanSpace ℝ (Fin 0) →ₗᵢ[ℝ] Sp n := ⟨0, fun x => by simp [Subsingleton.elim x 0]⟩
    have z (t) : ker c O ξ t * f (Pr O ξ + O t) = f ξ := by
      have h1 : ker c O ξ t = 1 := by rw [ker, Subsingleton.elim t 0]; simp
      have h2 : Pr O ξ + O t = ξ := by
        rw [Pr_apply]; change ξ - 0 + 0 = ξ; simp
      rw [h1, h2, one_mul]
    change f ξ = ∫ t, ker c O ξ t * f (Pr O ξ + O t)
    rw [integral_congr_ae (ae_of_all _ z), integral_const, v, one_smul]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨T, _, _, _, _, _, A, hA, hs, hf⟩ := ih hl
    have h : ∀ (t : ℝ) (u : T), ⟪axis j t, A u⟫ = 0 := fun t u => by
      rw [axis_apply, real_inner_smul_left, inner_e, hA j hj, mul_zero]
    refine ⟨WithLp 2 (ℝ × T), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      pair (axis j) A h, fun i hi t => ?_, fun i hi => ?_, fun f => ?_⟩
    · rw [List.mem_cons, not_or] at hi
      rw [pair_apply, PiLp.add_apply, hA i hi.2, axis_apply]
      simp [hi.1]
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨WithLp.toLp 2 (1, 0), by simp [pair_apply, axis_apply]⟩
      · obtain ⟨t, ht⟩ := hs i hi
        exact ⟨WithLp.toLp 2 (0, t), by simp [pair_apply, ht]⟩
    · funext ξ
      rw [K_pair, ← hf]
      exact congrFun (Kj_coe hc j (iter hc l f)) ξ

/-- The transform in all variables is the product of the transforms in one variable, in any order. -/
theorem all_variables {c : ℝ} (hc : c ≠ 0) {l : List (Fin n)} (hl : l.Nodup) (full : ∀ j, j ∈ l)
    (f : 𝓢(Sp n, ℂ)) (ξ : Sp n) :
    iter hc l f ξ = ∫ x, cexp ((2 * π * c * ⟪x, ξ⟫ : ℝ) * I) * f x := by
  obtain ⟨T, _, _, _, _, _, A, -, hs, hf⟩ := frames hc l hl
  have surj : Function.Surjective A := by
    rw [← LinearIsometry.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff,
      ← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨t, ht⟩ := hs j (full j)
    exact ⟨t, by simpa using ht⟩
  let E := LinearIsometryEquiv.ofSurjective A surj
  rw [hf, K, ← E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding]
  congr 1; funext t
  have p : Pr A ξ = 0 := by
    obtain ⟨s, rfl⟩ := surj ξ
    rw [Pr_apply, R_A, sub_self]
  rw [p, zero_add, ker, inner_R]
  rfl

end Coordinates

/-! ### One variable: inversion and the mean squares -/

section Line
variable [MeasurableSpace E] [BorelSpace E] (A : ℝ →ₗᵢ[ℝ] E)

/-- The restriction of a Schwartz function to a line parallel to the axis. -/
def slice (v : E) (f : 𝓢(E, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun t => v + A t) (K := 1)
    ((Function.HasTemperateGrowth.const v).add A.toContinuousLinearMap.hasTemperateGrowth)
    (((IsometryEquiv.addLeft v).isometry.comp A.isometry).antilipschitzWith) f

@[simp] lemma slice_apply (v : E) (f : 𝓢(E, ℂ)) (t : ℝ) : slice A v f t = f (v + A t) := rfl

lemma slice_neg (f : 𝓢(E, ℂ)) (ξ : E) (t : ℝ) :
    K (-1) A f (Pr A ξ + A t) = 𝓕 (slice A (Pr A ξ) f) t := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, K]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : 2 * π * -1 * ⟪u, t⟫ = -2 * π * u * t := by simp; ring
  simp only [ker, R_pt, Pr_pt, slice_apply, smul_eq_mul, e]

lemma slice_pos (f : 𝓢(E, ℂ)) (ξ : E) (t : ℝ) :
    K 1 A f (Pr A ξ + A t) = 𝓕⁻ (slice A (Pr A ξ) f) t := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', K]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [ker, R_pt, Pr_pt, slice_apply, smul_eq_mul, mul_one]

lemma pt_self (ξ : E) : Pr A ξ + A (R A ξ) = ξ := by rw [Pr_apply, sub_add_cancel]

/-- `G_j F_j f = f`: the inversion theorem on each line parallel to the axis. -/
theorem inv_one {f g : 𝓢(E, ℂ)} (hg : ⇑g = K (-1) A f) (ξ : E) : K 1 A g ξ = f ξ := by
  have : slice A (Pr A ξ) g = 𝓕 (slice A (Pr A ξ) f) := by
    ext t; rw [slice_apply, hg, slice_neg]
  rw [← pt_self A ξ, slice_pos, this, FourierTransform.fourierInv_fourier_eq, slice_apply]

/-- `F_j G_j f = f`. -/
theorem inv_two {f g : 𝓢(E, ℂ)} (hg : ⇑g = K 1 A f) (ξ : E) : K (-1) A g ξ = f ξ := by
  have : slice A (Pr A ξ) g = 𝓕⁻ (slice A (Pr A ξ) f) := by
    ext t; rw [slice_apply, hg, slice_pos]
  rw [← pt_self A ξ, slice_neg, this, FourierTransform.fourier_fourierInv_eq, slice_apply]

/-- Fubini's theorem for the lines parallel to the axis. -/
lemma fibres {h : E → ℂ} (hh : Integrable h) :
    ∫ x, h x = ∫ u : (LinearMap.range A.toLinearMap)ᗮ, ∫ t : ℝ, h (u + A t) := by
  let B := (LinearMap.range A.toLinearMap)ᗮ.subtypeₗᵢ
  have o : ∀ (t : ℝ) (u : (LinearMap.range A.toLinearMap)ᗮ), ⟪A t, B u⟫ = 0 := fun t u =>
    u.2 (A t) ⟨t, rfl⟩
  have surj : Function.Surjective (pair A B o) := fun ξ => by
    refine ⟨WithLp.toLp 2 (R A ξ, ⟨Pr A ξ, ?_⟩), ?_⟩
    · rintro _ ⟨t, rfl⟩
      change ⟪A t, Pr A ξ⟫ = 0
      rw [← inner_R, R_Pr, inner_zero_right]
    · rw [pair_apply, add_comm]; exact pt_self A ξ
  let e := LinearIsometryEquiv.ofSurjective _ surj
  have m := e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (LinearMap.range A.toLinearMap)ᗮ)
  have me : MeasurableEmbedding (e ∘ WithLp.toLp 2) :=
    e.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 _).measurableEmbedding
  rw [← m.integral_comp me]
  have i := (m.integrable_comp_emb me).mpr hh
  refine (integral_prod_symm _ i).trans ?_
  congr 1; funext u; congr 1; funext t
  exact congrArg h (add_comm (A t) (B u))

/-- `∫ F_j f conj (F_j g) = ∫ f conj g`: the theorem of Plancherel on each line, and Fubini's theorem. -/
theorem parseval_one {f g F G : 𝓢(E, ℂ)} (hF : ⇑F = K (-1) A f) (hG : ⇑G = K (-1) A g) :
    ∫ x, F x * conj (G x) = ∫ x, f x * conj (g x) := by
  have i (f g : 𝓢(E, ℂ)) : Integrable fun x => f x * conj (g x) := by
    refine f.integrable.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 g)
      (continuous_conj.comp g.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [RCLike.norm_conj]; exact g.norm_le_seminorm ℝ x
  rw [fibres A (i F G), fibres A (i f g)]
  congr 1; funext u
  have hu : Pr A (u : E) = u := by
    have : R A (u : E) = 0 := ext_inner_left ℝ fun t => by
      rw [inner_R, inner_zero_right]; exact u.2 (A t) ⟨t, rfl⟩
    rw [Pr_apply, this, map_zero, sub_zero]
  have h := SchwartzMap.integral_inner_fourier_fourier (slice A u g) (slice A u f)
  simp only [RCLike.inner_apply, slice_apply] at h
  rw [← h]
  congr 1; funext t
  have s1 := slice_neg A f u t
  have s2 := slice_neg A g u t
  rw [hu] at s1 s2
  rw [hF, hG, s1, s2]

end Line

end
end Arche.Lessons.FourierMeans.Variables
