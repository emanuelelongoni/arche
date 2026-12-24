import Arche.Lessons.Forms.Divergence
import Arche.Lessons.Multipliers.Shared

/-!
# A continuous right side does not give two continuous derivatives

The function `x y ln(-ln r)` in the plane. With `s = r²` and `L = ln s = 2 ln r` all formulas are
rational in the coordinates, `L` and `ln(-L/2)`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Arche.Lessons.Multipliers.ContinuousSource
noncomputable section

/-- `g(r) = ln(-ln r)`. -/
def g (r : ℝ) : ℝ := Real.log (-Real.log r)

/-- `u = x y g(r)`. -/
def u (x : Sp 2) : ℝ := x 0 * x 1 * g ‖x‖

/-- The disc `r < 1/2`. -/
def U : Set (Sp 2) := ball 0 (1 / 2)

/-- `F = -(x y / r²) (4 / ln r - 1 / (ln r)²)`, and `F(0,0) = 0`. -/
def F (x : Sp 2) : ℝ :=
  -(x 0 * x 1 / ‖x‖ ^ 2 * (4 / Real.log ‖x‖ - 1 / Real.log ‖x‖ ^ 2))

/-- The first partial derivatives of `u`: `y g + x² y g'/r` and `x g + x y² g'/r`. -/
def p (i : Fin 2) (x : Sp 2) : ℝ :=
  x (1 - i) * g ‖x‖ + x i ^ 2 * x (1 - i) / (‖x‖ ^ 2 * Real.log ‖x‖)

/-- The second partial derivatives `∂_i ∂_i u` for `r > 0`. -/
def q (i : Fin 2) (x : Sp 2) : ℝ :=
  3 * (x i * x (1 - i)) / (‖x‖ ^ 2 * Real.log ‖x‖) -
    x i ^ 3 * x (1 - i) * (2 * Real.log ‖x‖ + 1) / (‖x‖ ^ 2 * Real.log ‖x‖) ^ 2

section Away
variable {x : Sp 2}

lemma coord (i : Fin 2) (x : Sp 2) :
    HasFDerivAt (fun y : Sp 2 => y i) (EuclideanSpace.proj i : Sp 2 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Sp 2 →L[ℝ] ℝ).hasFDerivAt

lemma sq_norm (x : Sp 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

lemma log_neg (h : x ≠ 0) (h1 : ‖x‖ < 1) : Real.log ‖x‖ < 0 :=
  Real.log_neg (norm_pos_iff.mpr h) h1

/-- The derivative of `ln r` is `(x dx + y dy)/r²`. -/
lemma log_deriv (h : x ≠ 0) : HasFDerivAt (fun y : Sp 2 => Real.log ‖y‖)
    ((‖x‖ ^ 2)⁻¹ • (x 0 • EuclideanSpace.proj 0 + x 1 • EuclideanSpace.proj 1 : Sp 2 →L[ℝ] ℝ)) x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := by simpa using h
  have e : (fun y : Sp 2 => Real.log ‖y‖) = fun y => 1 / 2 * Real.log (y 0 ^ 2 + y 1 ^ 2) := by
    funext y; rw [← sq_norm, Real.log_pow]; push_cast; ring
  rw [sq_norm] at hn ⊢
  rw [e]
  refine ((((coord 0 x).pow 2).add ((coord 1 x).pow 2)).log hn |>.const_mul (1 / 2)).congr_fderiv ?_
  ext v; simp; ring

lemma g_deriv (h : x ≠ 0) (h1 : ‖x‖ < 1) : HasFDerivAt (fun y : Sp 2 => g ‖y‖)
    ((‖x‖ ^ 2 * Real.log ‖x‖)⁻¹ •
      (x 0 • EuclideanSpace.proj 0 + x 1 • EuclideanSpace.proj 1 : Sp 2 →L[ℝ] ℝ)) x := by
  have hl := (log_neg h h1).ne
  refine ((log_deriv h).neg.log (neg_ne_zero.mpr hl)).congr_fderiv ?_
  ext v; simp; ring

/-- For `0 < r < 1` the partial derivatives of `u` are the functions `p`. -/
lemma u_deriv (h : x ≠ 0) (h1 : ‖x‖ < 1) : HasFDerivAt u
    (p 0 x • EuclideanSpace.proj 0 + p 1 x • EuclideanSpace.proj 1 : Sp 2 →L[ℝ] ℝ) x := by
  have hl := (log_neg h h1).ne
  have hn : ‖x‖ ^ 2 ≠ 0 := by simpa using h
  refine (((coord 0 x).mul (coord 1 x)).mul (g_deriv h h1)).congr_fderiv ?_
  ext v; simp [p]; field_simp; ring

lemma p_deriv (i : Fin 2) (h : x ≠ 0) (h1 : ‖x‖ < 1) :
    ∃ A : Sp 2 →L[ℝ] ℝ, HasFDerivAt (p i) A x ∧ A (e i) = q i x := by
  have hl := (log_neg h h1).ne
  have hn : ‖x‖ ^ 2 ≠ 0 := by simpa using h
  have hs : HasFDerivAt (fun y : Sp 2 => ‖y‖ ^ 2)
      (2 • (x 0 • EuclideanSpace.proj 0 + x 1 • EuclideanSpace.proj 1) : Sp 2 →L[ℝ] ℝ) x := by
    rw [funext sq_norm]
    refine (((coord 0 x).pow 2).add ((coord 1 x).pow 2)).congr_fderiv ?_
    ext v; simp; ring
  refine ⟨_, ((coord (1 - i) x).mul (g_deriv h h1)).add
    ((((coord i x).pow 2).mul (coord (1 - i) x)).mul
      ((hasDerivAt_inv (mul_ne_zero hn hl)).comp_hasFDerivAt x (hs.mul (log_deriv h)))), ?_⟩
  fin_cases i <;> simp [q] <;> field_simp <;> ring

/-- The Laplacian for `0 < r < 1`: the sum of the second partial derivatives is `-F`. -/
lemma laplacian (h : x ≠ 0) (h1 : ‖x‖ < 1) : q 0 x + q 1 x = -F x := by
  have hl := (log_neg h h1).ne
  have hn : ‖x‖ ^ 2 ≠ 0 := by simpa using h
  have hs := sq_norm x
  have : q 0 x + q 1 x = 6 * (x 0 * x 1) / (‖x‖ ^ 2 * Real.log ‖x‖) -
      x 0 * x 1 * (x 0 ^ 2 + x 1 ^ 2) * (2 * Real.log ‖x‖ + 1) / (‖x‖ ^ 2 * Real.log ‖x‖) ^ 2 := by
    simp [q]; ring
  rw [this, ← hs, F]
  field_simp
  ring

end Away
/-! ### The behaviour at the origin -/

lemma coord_le (i : Fin 2) (x : Sp 2) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

lemma prod_le (x : Sp 2) : |x 0 * x 1| ≤ ‖x‖ ^ 2 := by
  rw [abs_mul, sq]; exact mul_le_mul (coord_le 0 x) (coord_le 1 x) (abs_nonneg _) (norm_nonneg _)

/-- `1 / ln r → 0`. -/
lemma inv_log : Tendsto (fun x : Sp 2 => (Real.log ‖x‖)⁻¹) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun x : Sp 2 => (Real.log ‖x‖)⁻¹) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simp only [norm_zero, Real.log_zero, inv_zero]
    exact tendsto_inv_atBot_zero.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_norm_nhdsNE_zero (E := Sp 2)))
  simpa [ContinuousAt] using h

/-- `r g(r) → 0`: the function `g` grows more slowly than every power of `1/r`. -/
lemma slow : Tendsto (fun x : Sp 2 => ‖x‖ * |g ‖x‖|) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x : Sp 2 => |‖x‖ * Real.log ‖x‖|) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_mul_log.comp (continuous_norm (E := Sp 2))).abs.tendsto 0
    simpa using this
  refine squeeze_zero' (.of_forall fun x => by positivity) ?_ h
  filter_upwards [ball_mem_nhds (0 : Sp 2) (Real.exp_pos (-1))] with x hx
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr h0
  have hl : 1 ≤ -Real.log ‖x‖ := by
    have := (Real.log_lt_iff_lt_exp hr).mpr (mem_ball_zero_iff.mp hx)
    linarith
  rw [abs_mul, abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [g, abs_of_nonneg (Real.log_nonneg hl), abs_of_neg (by linarith : Real.log ‖x‖ < 0)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < -Real.log ‖x‖ by linarith)]

lemma p_zero (i : Fin 2) : p i 0 = 0 := by simp [p]

/-- The first derivatives of `u` are at most `r |g| + r / |ln r|`, and so they tend to `0`. -/
lemma p_le (i : Fin 2) (x : Sp 2) : ‖p i x‖ ≤ ‖x‖ * |g ‖x‖| + ‖x‖ * |(Real.log ‖x‖)⁻¹| := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [p]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr h
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs, abs_mul]; gcongr; exact coord_le _ x
  · rw [Real.norm_eq_abs, div_eq_mul_inv, mul_inv, ← mul_assoc, abs_mul]
    gcongr
    rw [abs_mul, abs_mul, abs_inv, abs_pow, abs_pow, abs_norm, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    calc |x i| ^ 2 * |x (1 - i)| ≤ ‖x‖ ^ 2 * ‖x‖ := by gcongr <;> exact coord_le _ x
      _ = _ := by ring

lemma p_tendsto (i : Fin 2) : Tendsto (p i) (𝓝 0) (𝓝 0) := by
  refine squeeze_zero_norm (p_le i) ?_
  simpa using slow.add ((continuous_norm (E := Sp 2)).tendsto 0 |>.mul inv_log.abs)

lemma F_tendsto : Tendsto F (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x : Sp 2 => 4 * |(Real.log ‖x‖)⁻¹| + |(Real.log ‖x‖)⁻¹| ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (inv_log.abs.const_mul 4).add (inv_log.abs.pow 2)
  refine squeeze_zero_norm (fun x => ?_) h
  rw [F, norm_neg, Real.norm_eq_abs, abs_mul]
  have h1 : |x 0 * x 1 / ‖x‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_pow, abs_norm]; exact div_le_one_of_le₀ (prod_le x) (by positivity)
  refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((abs_sub _ _).trans (le_of_eq ?_))
  simp [div_eq_mul_inv, abs_mul]

/-- `u` is differentiable at the origin, with the gradient `0`. -/
lemma u_deriv_zero : HasFDerivAt u (0 : Sp 2 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h : (fun x : Sp 2 => u x) =o[𝓝 0] fun x : Sp 2 => x := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [slow.eventually (gt_mem_nhds hc)] with x hx
    rw [u, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |x 0 * x 1| * |g ‖x‖| ≤ ‖x‖ ^ 2 * |g ‖x‖| := by gcongr; exact prod_le x
      _ = (‖x‖ * |g ‖x‖|) * ‖x‖ := by ring
      _ ≤ c * ‖x‖ := by gcongr
  simpa [u] using h

/-- The gradient of `u` as a linear map. -/
def P (x : Sp 2) : Sp 2 →L[ℝ] ℝ := p 0 x • EuclideanSpace.proj 0 + p 1 x • EuclideanSpace.proj 1

lemma u_hasFDerivAt {x : Sp 2} (h : ‖x‖ < 1) : HasFDerivAt u (P x) x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa [P, p_zero] using u_deriv_zero
  · exact u_deriv h0 h

lemma D_u {x : Sp 2} (h : ‖x‖ < 1) (i : Fin 2) : D i u x = p i x := by
  rw [D, (u_hasFDerivAt h).fderiv]
  fin_cases i <;> simp [P]

lemma smooth_away {x : Sp 2} (h : x ≠ 0) (h1 : ‖x‖ < 1) :
    ContDiffAt ℝ 1 u x ∧ (∀ i, ContDiffAt ℝ 1 (p i) x) ∧ ContDiffAt ℝ 1 F x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hl := (log_neg h h1).ne
  have c (i : Fin 2) : ContDiffAt ℝ 1 (fun y : Sp 2 => y i) x :=
    (EuclideanSpace.proj i : Sp 2 →L[ℝ] ℝ).contDiff.contDiffAt
  have n : ContDiffAt ℝ 1 (fun y : Sp 2 => ‖y‖) x := contDiffAt_norm ℝ h
  have l : ContDiffAt ℝ 1 (fun y : Sp 2 => Real.log ‖y‖) x := n.log hr
  have G : ContDiffAt ℝ 1 (fun y : Sp 2 => g ‖y‖) x := l.neg.log (neg_ne_zero.mpr hl)
  refine ⟨((c 0).mul (c 1)).mul G, fun i => ((c _).mul G).add
    ((((c i).pow 2).mul (c _)).div ((n.pow 2).mul l) (mul_ne_zero (pow_ne_zero 2 hr) hl)), ?_⟩
  exact ((((c 0).mul (c 1)).div (n.pow 2) (pow_ne_zero 2 hr)).mul
    ((contDiffAt_const.div l hl).sub (contDiffAt_const.div (l.pow 2) (pow_ne_zero 2 hl)))).neg

lemma p_cont {x : Sp 2} (h : ‖x‖ < 1) (i : Fin 2) : ContinuousAt (p i) x := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [ContinuousAt, p_zero]; exact p_tendsto i
  · exact ((smooth_away h0 h).2.1 i).continuousAt

lemma F_cont {x : Sp 2} (h : ‖x‖ < 1) : ContinuousAt F x := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [ContinuousAt, show F 0 = 0 by simp [F]]; exact F_tendsto
  · exact (smooth_away h0 h).2.2.continuousAt

lemma U_lt {x : Sp 2} (h : x ∈ U) : ‖x‖ < 1 := by
  have := mem_ball_zero_iff.mp h; linarith

/-! ### The equation at the origin -/

section Equation
open Arche.Lessons.Forms.Divergence (divergence ballFlux σ S)
variable {φ : Sp 2 → ℝ}

/-- The field `u ∇φ - φ ∇u`, whose divergence is `u Δφ - φ Δu`. -/
def V (φ : Sp 2 → ℝ) (x : Sp 2) : Sp 2 := WithLp.toLp 2 fun i => u x * D i φ x - φ x * p i x

lemma V_smooth (hφ : Test U φ) {x : Sp 2} (h : x ≠ 0) : ContDiffAt ℝ 1 (V φ) x := by
  by_cases hx : x ∈ tsupport φ
  · obtain ⟨a, b, -⟩ := smooth_away h (U_lt (hφ.sub hx))
    refine contDiffAt_euclidean.mpr fun i => ?_
    exact (a.mul ((D_smooth hφ.smooth i).contDiffAt.of_le (by simp))).sub
      ((hφ.smooth.contDiffAt.of_le (by simp)).mul (b i))
  · refine (contDiffAt_const (c := (0 : Sp 2))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    have h1 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have h2 (i : Fin 2) : D i φ y = 0 := image_eq_zero_of_notMem_tsupport fun k => hy (D_support i φ k)
    ext i; simp [V, h1, h2]

lemma V_div (hφ : Test U φ) {x : Sp 2} (h : x ≠ 0) :
    divergence (V φ) x = u x * lap φ x + F x * φ x := by
  have hc (i : Fin 2) : fderiv ℝ (V φ) x (e i) i = fderiv ℝ (fun y => V φ y i) x (e i) := by
    have := ((EuclideanSpace.proj i : Sp 2 →L[ℝ] ℝ).hasFDerivAt.comp x
      ((V_smooth hφ h).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact (congrArg (fun L : Sp 2 →L[ℝ] ℝ => L (e i)) this).symm
  have hd : divergence (V φ) x = ∑ i, fderiv ℝ (fun y => V φ y i) x (e i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp
  rw [hd]
  by_cases hx : x ∈ tsupport φ
  · have h1 := U_lt (hφ.sub hx)
    have one (i : Fin 2) : fderiv ℝ (fun y => V φ y i) x (e i) =
        u x * D i (D i φ) x - φ x * q i x := by
      obtain ⟨A, hA, hq⟩ := p_deriv i h h1
      have d1 := ((D_smooth hφ.smooth i).differentiable (by simp) x).hasFDerivAt
      have d0 := (hφ.smooth.differentiable (by simp) x).hasFDerivAt
      have := ((u_hasFDerivAt h1).mul d1).sub (d0.mul hA)
      have e1 : (fun y => V φ y i) = u * D i φ - φ * p i := rfl
      rw [e1, this.fderiv, ← hq]
      have e2 : P x (e i) = p i x := by fin_cases i <;> simp [P]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, e2]
      change u x * D i (D i φ) x + D i φ x * p i x - (φ x * A (e i) + p i x * D i φ x) = _
      ring
    rw [Fin.sum_univ_two, one, one, lap, Fin.sum_univ_two]
    linear_combination (-φ x) * laplacian h h1
  · have z {f : Sp 2 → ℝ} (hf : tsupport f ⊆ tsupport φ) : f x = 0 :=
      image_eq_zero_of_notMem_tsupport fun k => hx (hf k)
    have e0 (i : Fin 2) : (fun y => V φ y i) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      have h1 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
      have h2 (i : Fin 2) : D i φ y = 0 := image_eq_zero_of_notMem_tsupport fun k => hy (D_support i φ k)
      simp [V, h1, h2]
    simp [(e0 _).fderiv_eq, lap, z subset_rfl, z ((D_support _ _).trans (D_support _ φ))]

lemma V_out (hφ : Test U φ) {x : Sp 2} (h : 1 / 2 ≤ ‖x‖) : V φ x = 0 := by
  have hx : x ∉ tsupport φ := fun k => (mem_ball_zero_iff.mp (hφ.sub k)).not_ge h
  ext i
  simp [V, image_eq_zero_of_notMem_tsupport hx,
    image_eq_zero_of_notMem_tsupport fun k => hx (D_support i φ k)]

/-- A continuous function on `U` times a function supported in `U` is bounded. -/
lemma bounded {a ψ : Sp 2 → ℝ} (ha : ∀ x ∈ U, ContinuousAt a x) (hψ : Test U ψ) :
    Continuous (fun x => a x * ψ x) ∧ HasCompactSupport (fun x => a x * ψ x) := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_, hψ.compact.mul_left⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (ha x (hψ.sub hx)).mul hψ.smooth.continuous.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

lemma u_cont {x : Sp 2} (h : x ∈ U) : ContinuousAt u x := (u_hasFDerivAt (U_lt h)).continuousAt

lemma V_cont (hφ : Test U φ) : ∃ M, ∀ x, ‖V φ x‖ ≤ M := by
  have c (i : Fin 2) : Continuous (fun x => u x * D i φ x - φ x * p i x) :=
    (bounded (fun x hx => u_cont hx) (hφ.D i)).1.sub
      (by simpa [mul_comm] using (bounded (fun x hx => p_cont (U_lt hx) i) hφ).1)
  have h : Continuous (V φ) := (PiLp.continuous_toLp 2 _).comp (continuous_pi c)
  refine h.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_closedBall 0 (1 / 2)) ?_)
  exact fun x hx => V_out hφ (by simpa using (not_le.mp (by simpa using hx)).le)

/-- Green's identity outside of the circle `r = ε`: the divergence theorem for `u ∇φ - φ ∇u` on
`ε < r < 1` leaves only the integral over the circle `r = ε`. -/
lemma outside (hφ : Test U φ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∫ x in ball (0 : Sp 2) 1 \ ball 0 ε, (u x * lap φ x + F x * φ x) =
      -(ε * ∫ θ : S 2, ⟪V φ (ε • θ.val), θ.val⟫ ∂σ 2) := by
  -- a smooth function that is `0` near the origin and `1` for `r ≥ ε / 2`
  let b : ContDiffBump (0 : Sp 2) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  let κ := fun x => 1 - b x
  let W := fun x => κ x • V φ x
  have k0 {x : Sp 2} (h : ‖x‖ < ε / 3) : κ x = 0 := by
    simp [κ, b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h.le)]
  have k1 {x : Sp 2} (h : ε / 2 ≤ ‖x‖) : κ x = 1 := by
    simp [κ, b.zero_of_le_dist (x := x) (by simpa using h)]
  have sW (x : Sp 2) : ContDiffAt ℝ 1 W x := by
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : Sp 2))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : Sp 2) (show 0 < ε / 3 by positivity)] with y hy
      simp [W, k0 (mem_ball_zero_iff.mp hy)]
    · exact (contDiffAt_const.sub b.contDiffAt).smul (V_smooth hφ hx)
  have cW : Continuous (divergence W) := by
    have hW : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.mpr sW
    exact continuous_finsetSum _ fun i _ =>
      ((hW.continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const
  have big := ballFlux 0 one_pos W fun x _ => sW x
  have small := ballFlux 0 h0 W fun x _ => sW x
  have hθ (θ : S 2) {r : ℝ} (hr : 0 < r) : ‖r • θ.val‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.property, mul_one, Real.norm_of_nonneg hr.le]
  have z : ∫ x in ball (0 : Sp 2) 1, divergence W x = 0 := by
    rw [big]
    have (θ : S 2) : W (0 + (1 : ℝ) • θ.val) = 0 := by
      simp only [W, zero_add]; rw [V_out hφ (by rw [hθ θ one_pos]; norm_num), smul_zero]
    simp only [this, inner_zero_left, integral_zero, mul_zero]
  have eq (x : Sp 2) (h : ε ≤ ‖x‖) : divergence W x = u x * lap φ x + F x * φ x := by
    have hx : x ≠ 0 := by rintro rfl; simp at h; linarith
    rw [← V_div hφ hx]
    have : W =ᶠ[𝓝 x] V φ := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds
        (show ε / 2 < ‖x‖ by linarith))] with y hy
      simp [W, k1 hy.le]
    simp only [divergence, this.fderiv_eq]
  have hi : IntegrableOn (divergence W) (ball (0 : Sp 2) 1) :=
    (cW.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [← setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
      (fun x hx => eq x (by simpa using hx.2)),
    setIntegral_sdiff measurableSet_ball hi (ball_subset_ball h1.le), z, small, zero_sub, pow_one]
  congr 3
  funext θ
  simp [W, k1 (show ε / 2 ≤ ‖ε • θ.val‖ by rw [hθ θ h0]; linarith)]

/-- `-Δu = F` in the sense of distributions on `U`. -/
theorem equation (hφ : Test U φ) : ∫ x in U, u x * lap φ x = -∫ x in U, F x * φ x := by
  have c1 := bounded (a := u) (ψ := fun x => D 0 (D 0 φ) x) (fun x => u_cont) ((hφ.D 0).D 0)
  have c2 := bounded (a := u) (ψ := fun x => D 1 (D 1 φ) x) (fun x => u_cont) ((hφ.D 1).D 1)
  have c3 := bounded (a := F) (fun x hx => F_cont (U_lt hx)) hφ
  have e : (fun x => u x * lap φ x) = fun x => u x * D 0 (D 0 φ) x + u x * D 1 (D 1 φ) x := by
    funext x; rw [lap, Fin.sum_univ_two, mul_add]
  have i1 : Integrable (fun x => u x * lap φ x) := by
    rw [e]
    exact (c1.1.integrable_of_hasCompactSupport c1.2).add (c2.1.integrable_of_hasCompactSupport c2.2)
  have i2 : Integrable (fun x => F x * φ x) := c3.1.integrable_of_hasCompactSupport c3.2
  have full {f : Sp 2 → ℝ} (hf : ∀ x, x ∉ tsupport φ → f x = 0) :
      ∫ x in U, f x = ∫ x in ball (0 : Sp 2) 1, f x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x fun k => hx (hφ.sub k),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x fun k => hx
        (mem_ball_zero_iff.mpr (U_lt (hφ.sub k)))]
  have z1 (x : Sp 2) (hx : x ∉ tsupport φ) : u x * lap φ x = 0 := by
    have (i : Fin 2) : D i (D i φ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun k => hx (((D_support _ _).trans (D_support _ φ)) k)
    simp [lap, this]
  have z2 (x : Sp 2) (hx : x ∉ tsupport φ) : F x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [full z1, full z2, eq_neg_iff_add_eq_zero, ← integral_add i1.integrableOn i2.integrableOn]
  -- the integral over `ε < r < 1` tends to the whole integral
  have a : Tendsto (fun ε => ∫ x in ball (0 : Sp 2) 1 \ ball 0 ε, (u x * lap φ x + F x * φ x))
      (𝓝[>] 0) (𝓝 (∫ x in ball (0 : Sp 2) 1, (u x * lap φ x + F x * φ x))) := by
    have hj := i1.add i2
    simp_rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball),
      ← integral_indicator measurableSet_ball]
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun ε => hj.aestronglyMeasurable.indicator (measurableSet_ball.diff measurableSet_ball))
      (.of_forall fun ε => .of_forall fun x => norm_indicator_le_norm_self _ x) hj.norm ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : Sp 2))] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hx)] with ε hε
    have : x ∉ ball (0 : Sp 2) ε := by simpa using hε.2.le
    by_cases hb : x ∈ ball (0 : Sp 2) 1
    · rw [indicator_of_mem hb, indicator_of_mem (show x ∈ ball 0 1 \ ball 0 ε from ⟨hb, this⟩)]
    · rw [indicator_of_notMem hb,
        indicator_of_notMem (show x ∉ ball 0 1 \ ball 0 ε from fun k => hb k.1)]
  -- the integral over the circle tends to `0`
  have b : Tendsto (fun ε : ℝ => -(ε * ∫ θ : S 2, ⟪V φ (ε • θ.val), θ.val⟫ ∂σ 2)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨M, hM⟩ := V_cont hφ
    refine squeeze_zero_norm' (a := fun ε => ε * (M * (σ 2).real univ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [norm_neg, norm_mul, Real.norm_of_nonneg (le_of_lt hε)]
      refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const (.of_forall fun θ => ?_)) (le_of_lt hε)
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mem_sphere_zero_iff_norm.mp θ.property, mul_one]
      exact hM _
    · have : Tendsto (fun ε : ℝ => ε * (M * (σ 2).real univ)) (𝓝 0) (𝓝 (0 * _)) :=
        tendsto_id.mul_const _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique a (b.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact (outside hφ hε.1 hε.2).symm

end Equation

/-! ### The mixed derivative -/

/-- `∂u/∂x (0, y) = y g(|y|)`, so the quotients of differences of `∂u/∂x` tend to `∞`. -/
theorem mixed : Tendsto (fun y : ℝ => y⁻¹ * (D 0 u (y • e 1) - D 0 u 0)) (𝓝[≠] 0) atTop := by
  have h : Tendsto (fun y : ℝ => g |y|) (𝓝[≠] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp (tendsto_abs_nhdsNE_zero (G := ℝ))))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) one_pos)]
    with y hy h1
  have n : ‖y • (e 1 : Sp 2)‖ = |y| := by simp [norm_smul]
  rw [D_u (by rw [n]; simpa using h1), D_u (by simp), p_zero]
  have hy : y ≠ 0 := hy
  simp only [p, n]
  simp
  field_simp

/-- The claim of ana.sobolev.false-continuous-source. -/
def Claim : Prop := ∀ U : Set (Sp 2), IsOpen U → ∀ F u : Sp 2 → ℝ, ContinuousOn F U →
  ContinuousOn u U → (∀ φ : Sp 2 → ℝ, Test U φ → -∫ x in U, u x * lap φ x = ∫ x in U, F x * φ x) →
  -- the partial derivatives up to the order two exist and are continuous on `U`
  ∀ i, (∀ x ∈ U, LineDifferentiableAt ℝ u x (e i)) ∧ ContinuousOn (fun x => lineDeriv ℝ u x (e i)) U ∧
    ∀ j, (∀ x ∈ U, LineDifferentiableAt ℝ (fun x => lineDeriv ℝ u x (e i)) x (e j)) ∧
      ContinuousOn (fun x => lineDeriv ℝ (fun x => lineDeriv ℝ u x (e i)) x (e j)) U

/-- ana.sobolev.false-continuous-source.witness. The function `u = x y ln(-ln r)` on the disc
`r < 1/2` is continuously differentiable and satisfies `-Δu = F` in the sense of distributions with a
continuous `F`, but the quotients of differences of `∂u/∂x` in the direction of `y` tend to `∞` at the
origin. So the claim is false. -/
theorem witness :
    (ContinuousOn F U ∧ ContinuousOn u U ∧
      (∀ x ∈ U, DifferentiableAt ℝ u x) ∧ (∀ i, ContinuousOn (D i u) U) ∧
      (∀ φ : Sp 2 → ℝ, Test U φ → -∫ x in U, u x * lap φ x = ∫ x in U, F x * φ x) ∧
      ¬ LineDifferentiableAt ℝ (D 0 u) 0 (e 1)) ∧ ¬ Claim := by
  have cF : ContinuousOn F U := fun x hx => (F_cont (U_lt hx)).continuousWithinAt
  have cu : ContinuousOn u U := fun x hx => (u_cont hx).continuousWithinAt
  have eq (φ : Sp 2 → ℝ) (hφ : Test U φ) : -∫ x in U, u x * lap φ x = ∫ x in U, F x * φ x := by
    rw [equation hφ, neg_neg]
  have no : ¬ LineDifferentiableAt ℝ (D 0 u) 0 (e 1) := by
    intro h
    have := (hasDerivAt_iff_tendsto_slope_zero.mp h.hasLineDerivAt)
    simp only [zero_add, zero_smul, smul_eq_mul] at this
    exact not_tendsto_nhds_of_tendsto_atTop mixed _ this
  refine ⟨⟨cF, cu, fun x hx => (u_hasFDerivAt (U_lt hx)).differentiableAt, fun i x hx => ?_, eq, no⟩,
    fun claim => no ?_⟩
  · exact ((p_cont (U_lt hx) i).continuousWithinAt (s := U)).congr (fun y hy => D_u (U_lt hy) i)
      (D_u (U_lt hx) i)
  · have h0 : (0 : Sp 2) ∈ U := mem_ball_self (by norm_num)
    have h := ((claim U isOpen_ball F u cF cu eq 0).2.2 1).1 0 h0
    refine DifferentiableAt.congr_of_eventuallyEq h ?_
    have c : Continuous fun t : ℝ => (0 : Sp 2) + t • e 1 := by fun_prop
    filter_upwards [c.continuousAt.eventually (isOpen_ball.mem_nhds
      (show (0 : Sp 2) + (0 : ℝ) • e 1 ∈ U by simpa using h0))] with t ht
    exact ((u_hasFDerivAt (U_lt ht)).differentiableAt.lineDeriv_eq_fderiv).symm
end
end Arche.Lessons.Multipliers.ContinuousSource
