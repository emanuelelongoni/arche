import Arche.Lessons.GeoPlane.Weyl
import Arche.Lessons.GeoPlane.PieceOperators
import Arche.Lessons.GeoPlane.Plans
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The lowest tone of a rectangle, and rectangles with the same tones. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Rectangles
open MeasureTheory Filter Set Shared Tones Sines Box Lipschitz Real PieceOperators
open scoped Topology ENNReal RealInnerProductSpace ContDiff

lemma smul_out {φ : E → ℝ} {c : E → ℝ} {x : E} (h : x ∉ tsupport φ) :
    (fun y => φ y * c y) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with y hy
  rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- For a test function on a set where `0 < x i < s` one has `∫ (∂_i φ)² ≥ (π/s)² ∫ φ²`. With
`c = (π/s) cot (π x_i/s)` the square `(∂_i φ - c φ)² ≥ 0` is integrated by parts. -/
lemma strip {Ω : Set E} {φ : E → ℝ} (h : Test Ω φ) {s : ℝ} (hs : 0 < s) (i : Fin 2)
    (hΩ : ∀ x ∈ Ω, x i ∈ Ioo 0 s) :
    (π/s)^2 * ∫ x, φ x^2 ≤ ∫ x, (fderiv ℝ φ x (EuclideanSpace.single i 1))^2 := by
  set v : E := EuclideanSpace.single i 1 with hv
  let k := π/s
  have k0 : 0 < k := div_pos pi_pos hs
  let c : E → ℝ := fun x => k * cos (k * x i) / sin (k * x i)
  have sp : ∀ x ∈ Ω, sin (k * x i) ≠ 0 := fun x hx => by
    refine (sin_pos_of_pos_of_lt_pi (mul_pos k0 (hΩ x hx).1) ?_).ne'
    calc k * x i < k * s := mul_lt_mul_of_pos_left (hΩ x hx).2 k0
      _ = π := div_mul_cancel₀ _ hs.ne'
  let ψ : E → ℝ := fun x => φ x * c x
  have cψ : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have a : ContDiffAt ℝ 1 (fun x : E => sin (k * x i)) x := by fun_prop
      have b : ContDiffAt ℝ 1 (fun x : E => k * cos (k * x i)) x := by fun_prop
      exact (h.smooth.contDiffAt.of_le (by simp)).mul (b.div a (sp x (h.inside hx)))
    · exact contDiffAt_const.congr_of_eventuallyEq (smul_out hx)
  have sψ : HasCompactSupport ψ := h.compact.mul_right
  have dφ : ∀ x, DifferentiableAt ℝ φ x := h.smooth.differentiable (by simp)
  have dψ : ∀ x, DifferentiableAt ℝ ψ x := cψ.differentiable (by simp)
  have cdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have cdψ : Continuous (fun x => fderiv ℝ ψ x v) :=
    (cψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have sdφ : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    (h.compact.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L v) rfl
  have cφ := h.smooth.continuous
  have i1 : Integrable fun x => fderiv ℝ φ x v * ψ x :=
    (cdφ.mul cψ.continuous).integrable_of_hasCompactSupport sψ.mul_left
  have i2 : Integrable fun x => φ x * fderiv ℝ ψ x v :=
    (cφ.mul cdψ).integrable_of_hasCompactSupport h.compact.mul_right
  have i3 : Integrable fun x => φ x * ψ x :=
    (cφ.mul cψ.continuous).integrable_of_hasCompactSupport h.compact.mul_right
  have i4 : Integrable fun x => φ x^2 := by
    simp_rw [pow_two]; exact (cφ.mul cφ).integrable_of_hasCompactSupport h.compact.mul_right
  have i5 : Integrable fun x => (fderiv ℝ φ x v)^2 := by
    simp_rw [pow_two]; exact (cdφ.mul cdφ).integrable_of_hasCompactSupport sdφ.mul_right
  have parts : ∫ x, (φ x * fderiv ℝ ψ x v + fderiv ℝ φ x v * ψ x) = 0 := by
    rw [integral_add i2 i1, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun x _ => dφ x) (fun x _ => dψ x)]
    exact neg_add_cancel _
  have pt : ∀ x, φ x * fderiv ℝ ψ x v + fderiv ℝ φ x v * ψ x ≤
      (fderiv ℝ φ x v)^2 - k^2 * φ x^2 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have ne := sp x (h.inside hx)
      have dp : HasFDerivAt (fun y : E => k * y i) (k • (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ)) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).hasFDerivAt).const_mul k
      have dc : HasFDerivAt c ((-(k^2) - c x^2) • (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ)) x := by
        have q : HasDerivAt (fun r : ℝ => k * cos r / sin r)
            ((k * (-sin (k * x i)) * sin (k * x i) - k * cos (k * x i) * cos (k * x i)) / sin (k * x i)^2)
            (k * x i) := ((hasDerivAt_cos _).const_mul k).div (hasDerivAt_sin _) ne
        have := q.comp_hasFDerivAt x dp
        refine this.congr_fderiv ?_
        rw [smul_smul]
        congr 1
        simp only [c]; field_simp
      have e : fderiv ℝ ψ x v = φ x * (-(k^2) - c x^2) + c x * fderiv ℝ φ x v := by
        rw [show fderiv ℝ ψ x = _ from ((dφ x).hasFDerivAt.mul dc).fderiv]
        simp [hv]
      rw [e]
      have : 0 ≤ (fderiv ℝ φ x v - c x * φ x)^2 := sq_nonneg _
      simp only [ψ]
      nlinarith
    · have z : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have z' : fderiv ℝ φ x = 0 := by
        by_contra k; exact hx (support_fderiv_subset ℝ k)
      simp [z, z']
  have := integral_mono (i2.add i1) (i5.sub (i4.const_mul (k^2))) pt
  have q : ∫ x, ((fderiv ℝ φ x v)^2 - k^2 * φ x^2) = (∫ x, (fderiv ℝ φ x v)^2) - k^2 * ∫ x, φ x^2 := by
    rw [integral_sub i5 (i4.const_mul _), integral_const_mul]
  have p : 0 ≤ ∫ x, ((fderiv ℝ φ x v)^2 - k^2 * φ x^2) := parts ▸ this
  rw [q] at p
  linarith

lemma iso_form (g : E ≃ᵃⁱ[ℝ] E) : (g : E → E) = fun x => g.linearIsometryEquiv x + g 0 := by
  funext x
  have := g.map_vadd 0 x
  simpa using this

/-- An isometry does not change the length of the gradient. -/
lemma gradient_isometry (g : E ≃ᵃⁱ[ℝ] E) (f : E → ℝ) (x : E) :
    ‖gradient (fun y => f (g y)) x‖ = ‖gradient f (g x)‖ := by
  have dg : ∀ (g : E ≃ᵃⁱ[ℝ] E) x, HasFDerivAt g
      (g.linearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E) x := by
    intro g x
    rw [iso_form g]
    exact (g.linearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt.add_const _
  rw [norm_gradient, norm_gradient]
  by_cases d : DifferentiableAt ℝ f (g x)
  · rw [show fderiv ℝ (fun y => f (g y)) x = _ from (d.hasFDerivAt.comp x (dg g x)).fderiv]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ g.linearIsometryEquiv
  · have d' : ¬ DifferentiableAt ℝ (fun y => f (g y)) x := by
      intro k
      apply d
      have k' : DifferentiableAt ℝ (fun y => f (g y)) (g.symm (g x)) := by simpa using k
      have := k'.comp (g x) (dg g.symm (g x)).differentiableAt
      simpa [Function.comp_def] using this
    rw [fderiv_zero_of_not_differentiableAt d, fderiv_zero_of_not_differentiableAt d']

/-- The rectangle with the sides `s.1`, `s.2` in the position given by `g`. -/
def rect (g : E ≃ᵃⁱ[ℝ] E) (s : ℝ × ℝ) : Set E := g '' sq s (0, 0)

variable (g : E ≃ᵃⁱ[ℝ] E) {s : ℝ × ℝ}

lemma rect_open : IsOpen (rect g s) := g.toHomeomorph.isOpenMap _ (sq_open _ _)
lemma rect_bounded : Bornology.IsBounded (rect g s) := g.lipschitzWith.isBounded_image (sq_bounded _ _)

lemma rect_volume (h1 : 0 < s.1) (h2 : 0 < s.2) : volume.real (rect g s) = s.1 * s.2 := by
  have : volume (rect g s) = volume (sq s (0,0)) := by
    rw [rect, ← (preserves g).measure_preimage_emb (emb g), preimage_image_eq _ g.injective]
  rw [measureReal_def, this, Sines.sq, volume_box]
  simp [h1.le, h2.le]

/-- The energy of a function in `H¹₀` of the rectangle is at least `π² (1/s₁² + 1/s₂²) ∫ u²`. -/
lemma above (h1 : 0 < s.1) (h2 : 0 < s.2) {u : L2 (rect g s) × G2 (rect g s)}
    (hu : u ∈ H (rect g s)) :
    π^2 * (1/s.1^2 + 1/s.2^2) * ⟪u.1, u.1⟫ ≤ ⟪u.2, u.2⟫ := by
  have cl : IsClosed {u : L2 (rect g s) × G2 (rect g s) |
      π^2 * (1/s.1^2 + 1/s.2^2) * ⟪u.1, u.1⟫ ≤ ⟪u.2, u.2⟫} :=
    isClosed_le (continuous_const.mul (continuous_fst.inner continuous_fst))
      (continuous_snd.inner continuous_snd)
  refine closure_minimal ?_ cl hu
  rintro u ⟨φ, h, a, c⟩
  have out : ∀ x ∉ rect g s, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun k => hx (h.inside k)
  have outg : ∀ x ∉ rect g s, gradient φ x = 0 := fun x hx => by
    have : fderiv ℝ φ x = 0 := by
      by_contra k
      exact hx (h.inside (support_fderiv_subset ℝ k))
    simp [gradient, this]
  have E0 : ⟪u.1, u.1⟫ = ∫ x, φ x^2 := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := rect g s)
      fun x hx => by rw [out x hx]; norm_num)
    refine integral_congr_ae ?_
    filter_upwards [a] with x a
    rw [a, real_inner_self_eq_norm_sq]; simp
  have E1 : ⟪u.2, u.2⟫ = ∫ x, ‖gradient φ x‖^2 := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := rect g s)
      fun x hx => by rw [outg x hx]; norm_num)
    refine integral_congr_ae ?_
    filter_upwards [c] with x a
    rw [a, real_inner_self_eq_norm_sq]
  have cg : ContDiff ℝ ∞ g := by
    rw [iso_form g]
    exact g.linearIsometryEquiv.contDiff.add contDiff_const
  have h' : Test (sq s (0,0)) (fun y => φ (g y)) := by
    refine ⟨h.smooth.comp cg, h.compact.comp_homeomorph g.toHomeomorph, ?_⟩
    intro y hy
    have k := tsupport_comp_subset_preimage φ (f := g) g.continuous hy
    obtain ⟨z, hz, e⟩ := h.inside k
    rwa [← g.injective e]
  have F0 : ∫ x, φ (g x)^2 = ∫ x, φ x^2 := (preserves g).integral_comp (emb g) fun x => φ x^2
  have F1 : ∫ x, ‖gradient (fun y => φ (g y)) x‖^2 = ∫ x, ‖gradient φ x‖^2 := by
    simp_rw [gradient_isometry g φ]
    exact (preserves g).integral_comp (emb g) fun x => ‖gradient φ x‖^2
  have S1 := strip h' h1 0 fun x hx => by
    have : x 0 ∈ Ioo (0:ℝ) (0+s.1) := hx.1
    rwa [zero_add] at this
  have S2 := strip h' h2 1 fun x hx => by
    have : x 1 ∈ Ioo (0:ℝ) (0+s.2) := hx.2
    rwa [zero_add] at this
  have int : ∀ i : Fin 2, Integrable fun x => (fderiv ℝ (fun y => φ (g y)) x (EuclideanSpace.single i 1))^2 := by
    intro i
    have c : Continuous fun x => fderiv ℝ (fun y => φ (g y)) x (EuclideanSpace.single i 1) :=
      (h'.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    have d : HasCompactSupport fun x => fderiv ℝ (fun y => φ (g y)) x (EuclideanSpace.single i 1) :=
      (h'.compact.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L _) rfl
    simp_rw [pow_two]; exact (c.mul c).integrable_of_hasCompactSupport d.mul_right
  have sum : ∫ x, ‖gradient (fun y => φ (g y)) x‖^2 =
      (∫ x, (fderiv ℝ (fun y => φ (g y)) x (EuclideanSpace.single 0 1))^2) +
      ∫ x, (fderiv ℝ (fun y => φ (g y)) x (EuclideanSpace.single 1 1))^2 := by
    rw [← integral_add (int 0) (int 1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Waves.grad_co, Waves.grad_co]
    simp only [Real.norm_eq_abs, sq_abs]
  change π^2 * (1/s.1^2 + 1/s.2^2) * ⟪u.1, u.1⟫ ≤ ⟪u.2, u.2⟫
  rw [E0, E1, ← F0, ← F1, sum]
  refine le_trans (le_of_eq ?_) (add_le_add S1 S2)
  ring

/-- The product of two sines belongs to `H¹₀` of the rectangle and has the energy
`π² (1/s₁² + 1/s₂²) ∫ u²`. -/
lemma first (h1 : 0 < s.1) (h2 : 0 < s.2) : ∃ u ∈ H (rect g s), u.1 ≠ 0 ∧
    ⟪u.2, u.2⟫ = π^2 * (1/s.1^2 + 1/s.2^2) * ⟪u.1, u.1⟫ := by
  let w := wave s (0,0) (1,1)
  have lip := (wave_lip h1 h2 (0,0) (1,1)).comp g.symm.lipschitzWith
  have back : ∀ x, w (g.symm (g x)) = w x := fun x => by rw [g.symm_apply_apply]
  obtain ⟨u, hu, a, c⟩ := lipschitz_rep (rect_bounded g) (rect_open g) lip fun x hx =>
    wave_out h1 h2 _ fun k => hx ⟨_, k, g.apply_symm_apply x⟩
  have E0 : ⟪u.1, u.1⟫ = s.1*s.2/4 := by
    have := wave_orth h1 h2 (0,0) (m := (1,1)) (k := (1,1)) le_rfl le_rfl
    rw [ite_eq_left rfl] at this
    rw [L2.inner_def, ← this, integral_congr_ae (g := fun x => w (g.symm x) * w (g.symm x)),
      rect, (preserves g).setIntegral_image_emb (emb g)]
    · simp only [g.symm_apply_apply]; rfl
    · filter_upwards [a] with x a
      rw [a]; rfl
  have E1 : ⟪u.2, u.2⟫ = π^2 * (1/s.1^2 + 1/s.2^2) * (s.1*s.2/4) := by
    have := slope_orth h1 h2 (0,0) (m := (1,1)) (k := (1,1)) le_rfl le_rfl
    rw [ite_eq_left rfl] at this
    have m : fr s.1 1^2 + fr s.2 1^2 = π^2 * (1/s.1^2 + 1/s.2^2) := by
      simp only [fr]; push_cast; ring
    rw [L2.inner_def, ← m, ← this, integral_congr_ae (g := fun x => ‖gradient (fun y => w (g.symm y)) x‖^2),
      rect, (preserves g).setIntegral_image_emb (emb g)]
    · refine setIntegral_congr_fun (sq_open _ _).measurableSet fun x hx => ?_
      beta_reduce
      rw [gradient_isometry g.symm w, g.symm_apply_apply, wave_gradient _ hx, real_inner_self_eq_norm_sq]
    · filter_upwards [c] with x a
      rw [a, real_inner_self_eq_norm_sq]; rfl
  refine ⟨u, hu, fun z => ?_, by rw [E1, E0]⟩
  rw [z, inner_zero_left] at E0
  have := mul_pos h1 h2
  linarith

/-- The lowest tone of a rectangle. -/
theorem lowest (h1 : 0 < s.1) (h2 : 0 < s.2) {e : HilbertBasis ℕ ℝ (L2 (rect g s))}
    {G : ℕ → G2 (rect g s)} {l : ℕ → ℝ} (T : IsTones (rect g s) e G l) :
    l 0 = π^2 * (1/s.1^2 + 1/s.2^2) := by
  apply le_antisymm
  · obtain ⟨u, hu, u0, en⟩ := first g h1 h2
    have ne : u ≠ 0 := fun h => u0 (by rw [h]; rfl)
    have := little_energy T (π^2 * (1/s.1^2 + 1/s.2^2)) (Submodule.span ℝ {u}) (by
      rw [Submodule.span_singleton_le_iff_mem]; exact hu) (fun x hx => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp only [Prod.smul_snd, Prod.smul_fst, real_inner_smul_left, real_inner_smul_right, en]
        exact le_of_eq (by ring))
    rw [finrank_span_singleton ne] at this
    obtain ⟨k, hk⟩ := (ncard_pos (finite_le T _)).mp this
    exact (T.mono (Nat.zero_le k)).trans hk
  · have := above g h1 h2 (T.mem 0)
    rw [T.weak 0 _ (T.mem 0)] at this
    have n : ⟪e 0, e 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 0]; norm_num
    simpa only [n, mul_one] using this

/-- Two numbers are determined by their sum and their product up to the order. -/
lemma order {a b c d : ℝ} (h1 : a + b = c + d) (h2 : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have : (a - c) * (a - d) = 0 := by linear_combination a * h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- **x.geo.drums.rectangles.solution**. Two rectangles with the same area and the same lowest
tone are congruent. -/
theorem area_and_lowest {s s' : ℝ × ℝ} (h1 : 0 < s.1) (h2 : 0 < s.2) (h1' : 0 < s'.1)
    (h2' : 0 < s'.2) (g g' : E ≃ᵃⁱ[ℝ] E) {e : HilbertBasis ℕ ℝ (L2 (rect g s))}
    {G : ℕ → G2 (rect g s)} {l : ℕ → ℝ} (T : IsTones (rect g s) e G l)
    {e' : HilbertBasis ℕ ℝ (L2 (rect g' s'))} {G' : ℕ → G2 (rect g' s')} {l' : ℕ → ℝ}
    (T' : IsTones (rect g' s') e' G' l') (low : l 0 = l' 0)
    (area : volume.real (rect g s) = volume.real (rect g' s')) :
    ∃ f : E ≃ᵃⁱ[ℝ] E, f '' rect g s = rect g' s' := by
  rw [rect_volume g h1 h2, rect_volume g' h1' h2'] at area
  rw [lowest g h1 h2 T, lowest g' h1' h2' T'] at low
  have sum : 1/s.1^2 + 1/s.2^2 = 1/s'.1^2 + 1/s'.2^2 := mul_left_cancel₀ (by positivity) low
  have prod : 1/s.1^2 * (1/s.2^2) = 1/s'.1^2 * (1/s'.2^2) := by
    rw [one_div_mul_one_div, one_div_mul_one_div, ← mul_pow, ← mul_pow, area]
  have inj : ∀ {a b : ℝ}, 0 < a → 0 < b → 1/a^2 = 1/b^2 → a = b := fun {a b} ha hb h => by
    have : a^2 = b^2 := by simpa using h
    exact (pow_left_inj₀ ha.le hb.le two_ne_zero).mp this
  rcases order sum prod with ⟨a, b⟩ | ⟨a, b⟩
  · have : s = s' := Prod.ext (inj h1 h1' a) (inj h2 h2' b)
    subst this
    refine ⟨g.symm.trans g', ?_⟩
    simp only [rect, image_image, AffineIsometryEquiv.coe_trans, Function.comp_apply, g.symm_apply_apply]
  · have e1 : s.1 = s'.2 := inj h1 h2' a
    have e2 : s.2 = s'.1 := inj h2 h1' b
    -- the reflection in the diagonal exchanges the sides
    let r : E ≃ᵃⁱ[ℝ] E := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toAffineIsometryEquiv
    have r0 : ∀ x : E, r x 0 = x 1 := fun x => by simp [r]
    have r1 : ∀ x : E, r x 1 = x 0 := fun x => by simp [r]
    have rr : ∀ x, r (r x) = x := fun x => PiLp.ext fun i => by
      fin_cases i
      · exact (r0 _).trans (r1 x)
      · exact (r1 _).trans (r0 x)
    have im : r '' sq s (0,0) = sq s' (0,0) := by
      have sub : ∀ {s s' : ℝ × ℝ}, s.1 = s'.2 → s.2 = s'.1 → ∀ x ∈ sq s (0,0), r x ∈ sq s' (0,0) := by
        intro s s' e1 e2 x hx
        refine ⟨?_, ?_⟩
        · change r x 0 ∈ _; rw [r0, ← e2]; exact hx.2
        · change r x 1 ∈ _; rw [r1, ← e1]; exact hx.1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact sub e1 e2 y hy
      · intro hx; exact ⟨r x, sub e2.symm e1.symm x hx, rr x⟩
    refine ⟨(g.symm.trans r).trans g', ?_⟩
    rw [rect, rect, ← im]
    simp only [image_image, AffineIsometryEquiv.coe_trans, Function.comp_apply, g.symm_apply_apply]

/-- **x.geo.drums.rectangles.solution**. Two rectangles with the same tones are congruent: Step 1
gives the area by Weyl's law, and Step 2 uses the lowest tone. -/
theorem solution {s s' : ℝ × ℝ} (h1 : 0 < s.1) (h2 : 0 < s.2) (h1' : 0 < s'.1)
    (h2' : 0 < s'.2) (g g' : E ≃ᵃⁱ[ℝ] E) {e : HilbertBasis ℕ ℝ (L2 (rect g s))}
    {G : ℕ → G2 (rect g s)} {l : ℕ → ℝ} (T : IsTones (rect g s) e G l)
    {e' : HilbertBasis ℕ ℝ (L2 (rect g' s'))} {G' : ℕ → G2 (rect g' s')}
    (T' : IsTones (rect g' s') e' G' l) :
    ∃ f : E ≃ᵃⁱ[ℝ] E, f '' rect g s = rect g' s' := by
  have ne : ∀ {s : ℝ × ℝ} (g : E ≃ᵃⁱ[ℝ] E), 0 < s.1 → 0 < s.2 → (rect g s).Nonempty := by
    intro s g h1 h2
    refine Set.Nonempty.image _ ⟨Plans.pt (s.1/2) (s.2/2), ?_, ?_⟩
    · change s.1/2 ∈ Ioo (0:ℝ) (0+s.1); constructor <;> linarith
    · change s.2/2 ∈ Ioo (0:ℝ) (0+s.2); constructor <;> linarith
  exact area_and_lowest h1 h2 h1' h2' g g' T T' rfl (Weyl.same_area (rect_bounded g) (rect_open g)
    (ne g h1 h2) (rect_bounded g') (rect_open g') (ne g' h1' h2') T T')

end Arche.Lessons.GeoPlane.Rectangles
