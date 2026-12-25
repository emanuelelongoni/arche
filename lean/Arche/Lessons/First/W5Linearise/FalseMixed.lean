import Arche.Lessons.First.W5Linearise.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two slopes of opposite sign

The function `x y (x² - y²) / (x² + y²)` is continuously differentiable on the plane and has both
mixed second partial derivatives everywhere, but at the origin they are `-1` and `1`.
The same function shows that the limit of the alternating sum over `t²` may exist at a point where
the derivative is not differentiable.
-/

open Filter Topology Set

namespace Arche.Lessons.First.W5Linearise.FalseMixed

/-- The partial derivative in the first variable. -/
noncomputable def dx (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => g (s, p.2)) p.1

/-- The partial derivative in the second variable. -/
noncomputable def dy (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => g (p.1, s)) p.2

/-- The claim `ana.linearise.false-mixed`: if `f` is continuously differentiable on the plane and
`∂x ∂y f` and `∂y ∂x f` exist at every point, then they are equal at every point. -/
def Claim : Prop :=
  ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f →
    (∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun s => dy f (s, p.2)) p.1) →
    (∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun s => dx f (p.1, s)) p.2) →
    ∀ p, dx (dy f) p = dy (dx f) p

/-- The function of the witness. -/
noncomputable def f (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else p.1 * p.2 * ((p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2))

/-- The formula for `∂x f`, with the value `0` at the origin. -/
noncomputable def gx (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else
    p.2 * (p.1 ^ 4 + 4 * p.1 ^ 2 * p.2 ^ 2 - p.2 ^ 4) / (p.1 ^ 2 + p.2 ^ 2) ^ 2

/-- The formula for `∂y f`, with the value `0` at the origin. -/
noncomputable def gy (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else
    p.1 * (p.1 ^ 4 - 4 * p.1 ^ 2 * p.2 ^ 2 - p.2 ^ 4) / (p.1 ^ 2 + p.2 ^ 2) ^ 2

/-! In Lean `c / 0 = 0`, so the three formulas hold at the origin too. This saves cases. -/

theorem f_eq (x y : ℝ) : f (x, y) = x * y * ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2)) := by
  unfold f; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h; simp
  · rfl

theorem gx_eq (x y : ℝ) :
    gx (x, y) = y * (x ^ 4 + 4 * x ^ 2 * y ^ 2 - y ^ 4) / (x ^ 2 + y ^ 2) ^ 2 := by
  unfold gx; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h; simp
  · rfl

theorem gy_eq (x y : ℝ) :
    gy (x, y) = x * (x ^ 4 - 4 * x ^ 2 * y ^ 2 - y ^ 4) / (x ^ 2 + y ^ 2) ^ 2 := by
  unfold gy; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h; simp
  · rfl

theorem sq_pos {x y : ℝ} (h : (x, y) ≠ (0 : ℝ × ℝ)) : 0 < x ^ 2 + y ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : y ≠ 0 := fun hy => h (by simp [hy])
    positivity
  · positivity

/-- `f` is `0` on the axes. -/
theorem f_axes (s : ℝ) : f (s, 0) = 0 ∧ f (0, s) = 0 := by simp [f_eq]

/-! ### The first partial derivatives -/

theorem hasDerivAt_x (x y : ℝ) : HasDerivAt (fun s => f (s, y)) (gx (x, y)) x := by
  by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h
    simpa [f_axes, gx_eq] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have r := (sq_pos h).ne'
    simp only [f_eq, gx_eq]
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine (((hasDerivAt_id' x).mul_const y).fun_mul
      ((h2.sub_const (y ^ 2)).fun_div (h2.add_const (y ^ 2)) r)).congr_deriv ?_
    field_simp
    ring

theorem hasDerivAt_y (x y : ℝ) : HasDerivAt (fun s => f (x, s)) (gy (x, y)) y := by
  by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h
    simpa [f_axes, gy_eq] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have r := (sq_pos h).ne'
    simp only [f_eq, gy_eq]
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    refine (((hasDerivAt_id' y).const_mul x).fun_mul
      ((h2.const_sub (x ^ 2)).fun_div (h2.const_add (x ^ 2)) r)).congr_deriv ?_
    field_simp
    ring

theorem dx_f : dx f = gx := funext fun p => (hasDerivAt_x p.1 p.2).deriv

theorem dy_f : dy f = gy := funext fun p => (hasDerivAt_y p.1 p.2).deriv

/-- Both numerators are at most `6 r⁵` in absolute value, where `r² = x² + y²`. -/
theorem numerators {x y r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 = x ^ 2 + y ^ 2) :
    |y * (x ^ 4 + 4 * x ^ 2 * y ^ 2 - y ^ 4)| ≤ 6 * r ^ 5 ∧
    |x * (x ^ 4 - 4 * x ^ 2 * y ^ 2 - y ^ 4)| ≤ 6 * r ^ 5 := by
  have hx : |x| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hr
  have hy : |y| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) hr
  have r4 : r ^ 4 = (x ^ 2 + y ^ 2) ^ 2 := by rw [← h]; ring
  have xy : 0 ≤ x ^ 2 * y ^ 2 := by positivity
  have x4 : 0 ≤ x ^ 4 := by positivity
  have y4 : 0 ≤ y ^ 4 := by positivity
  have e : 6 * r ^ 5 = r * (6 * r ^ 4) := by ring
  constructor
  · rw [abs_mul, e]
    refine mul_le_mul hy ?_ (abs_nonneg _) hr
    rw [r4, abs_le]; constructor <;> nlinarith
  · rw [abs_mul, e]
    refine mul_le_mul hx ?_ (abs_nonneg _) hr
    rw [r4, abs_le]; constructor <;> nlinarith

/-- The bound `6 r` for both partial derivatives. -/
theorem bound (x y : ℝ) :
    |gx (x, y)| ≤ 6 * √(x ^ 2 + y ^ 2) ∧ |gy (x, y)| ≤ 6 * √(x ^ 2 + y ^ 2) := by
  by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h
    simp [gx_eq, gy_eq]
  · have hp := sq_pos h
    set r := √(x ^ 2 + y ^ 2) with hr
    have r0 : 0 < r := Real.sqrt_pos.mpr hp
    have r2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hp.le
    have N := numerators r0.le r2
    have e : 6 * r * (r ^ 2) ^ 2 = 6 * r ^ 5 := by ring
    rw [gx_eq, gy_eq, ← r2, abs_div, abs_div, abs_of_pos (by positivity : 0 < (r ^ 2) ^ 2),
      div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), e]
    exact N

theorem continuous_of_bound {g q : ℝ × ℝ → ℝ} (h0 : g 0 = 0)
    (hg : ∀ p, g p = q p / (p.1 ^ 2 + p.2 ^ 2) ^ 2) (hq : Continuous q)
    (hb : ∀ p, |g p| ≤ 6 * √(p.1 ^ 2 + p.2 ^ 2)) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p = 0
  · -- At the origin the bound gives the continuity.
    subst h
    have c : Tendsto (fun p : ℝ × ℝ => 6 * √(p.1 ^ 2 + p.2 ^ 2)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun p : ℝ × ℝ => 6 * √(p.1 ^ 2 + p.2 ^ 2) := by fun_prop
      simpa using this.tendsto 0
    rw [ContinuousAt, h0]
    exact squeeze_zero_norm hb c
  · rw [funext hg]
    exact hq.continuousAt.div (by fun_prop) (pow_ne_zero 2 (sq_pos (x := p.1) (y := p.2) h).ne')

theorem continuous_gx : Continuous gx :=
  continuous_of_bound (ite_eq_left rfl) (fun p => gx_eq p.1 p.2) (by fun_prop)
    fun p => (bound p.1 p.2).1

theorem continuous_gy : Continuous gy :=
  continuous_of_bound (ite_eq_left rfl) (fun p => gy_eq p.1 p.2) (by fun_prop)
    fun p => (bound p.1 p.2).2

/-- The derivative of `f`, from the continuous partial derivatives (`ana.linearise.partials`). -/
theorem hasFDerivAt_f (p : ℝ × ℝ) : HasFDerivAt f
    (gx p • ContinuousLinearMap.fst ℝ ℝ ℝ + gy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have H := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := fun x y => f (x, y))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (gx (x, y)))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (gy (x, y)))
    (Eventually.of_forall fun v => (hasDerivAt_x v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (hasDerivAt_y v.1 v.2).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
      continuous_gx).continuousAt
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
      continuous_gy).continuousAt
  refine H.hasFDerivAt.congr_fderiv ?_
  ext <;> simp [Function.HasUncurry.uncurry]

/-- `f` is continuously differentiable. -/
theorem contDiff_f : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun p => (hasFDerivAt_f p).differentiableAt, ?_⟩
  rw [funext fun p => (hasFDerivAt_f p).fderiv]
  exact (continuous_gx.smul continuous_const).add (continuous_gy.smul continuous_const)

/-! ### The second ones at the origin -/

theorem gx_axis (y : ℝ) : gx (0, y) = -y := by
  rw [gx_eq]
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · field_simp; ring

theorem gy_axis (x : ℝ) : gy (x, 0) = x := by
  rw [gy_eq]
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · field_simp; ring

theorem mixed_yx : HasDerivAt (fun s => gx (0, s)) (-1) 0 := by
  simpa only [gx_axis] using (hasDerivAt_id' (0 : ℝ)).fun_neg

theorem mixed_xy : HasDerivAt (fun s => gy (s, 0)) 1 0 := by
  simpa only [gy_axis] using hasDerivAt_id' (0 : ℝ)

/-- Away from the origin `f` is a quotient of polynomials, and all partial derivatives of all
orders exist. -/
theorem smooth_away {p : ℝ × ℝ} (h : p ≠ 0) (n : ℕ∞) : ContDiffAt ℝ n f p := by
  have e : f = fun p : ℝ × ℝ => p.1 * p.2 * ((p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2)) :=
    funext fun p => f_eq p.1 p.2
  rw [e]
  have r := (sq_pos (x := p.1) (y := p.2) h).ne'
  exact (contDiffAt_fst.mul contDiffAt_snd).mul
    (((contDiffAt_fst.pow 2).sub (contDiffAt_snd.pow 2)).div
      ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)) r)

theorem exists_yx (p : ℝ × ℝ) : DifferentiableAt ℝ (fun s => gx (p.1, s)) p.2 := by
  obtain ⟨x, y⟩ := p
  by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h
    exact mixed_yx.differentiableAt
  · have r := (sq_pos h).ne'
    simp only [gx_eq]
    fun_prop (disch := exact pow_ne_zero 2 r)

theorem exists_xy (p : ℝ × ℝ) : DifferentiableAt ℝ (fun s => gy (s, p.2)) p.1 := by
  obtain ⟨x, y⟩ := p
  by_cases h : (x, y) = (0 : ℝ × ℝ)
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp h
    exact mixed_xy.differentiableAt
  · have r := (sq_pos h).ne'
    simp only [gy_eq]
    fun_prop (disch := exact pow_ne_zero 2 r)

/-! ### Where the argument breaks -/

/-- The alternating sum over the rectangle with the sides `h` and `k` at the origin, divided by
`hk`. -/
noncomputable def quotient (h k : ℝ) : ℝ :=
  (f (h, k) - f (h, 0) - f (0, k) + f (0, 0)) / (h * k)

theorem quotient_eq {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    quotient h k = (h ^ 2 - k ^ 2) / (h ^ 2 + k ^ 2) := by
  rw [quotient, (f_axes h).1, (f_axes k).2, (f_axes 0).1, f_eq]
  field_simp
  ring

/-- If `h` goes to `0` first, the quotient tends to `-1`, for each `k ≠ 0`. -/
theorem first_h {k : ℝ} (hk : k ≠ 0) : Tendsto (fun h => quotient h k) (𝓝[≠] 0) (𝓝 (-1)) := by
  have c : ContinuousAt (fun h : ℝ => (h ^ 2 - k ^ 2) / (h ^ 2 + k ^ 2)) 0 :=
    by fun_prop (disch := positivity)
  have v : ((0 : ℝ) ^ 2 - k ^ 2) / (0 ^ 2 + k ^ 2) = -1 := by field_simp; ring
  rw [ContinuousAt, v] at c
  refine (c.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (quotient_eq hh hk).symm

/-- If `k` goes to `0` first, the quotient tends to `1`, for each `h ≠ 0`. -/
theorem first_k {h : ℝ} (hh : h ≠ 0) : Tendsto (fun k => quotient h k) (𝓝[≠] 0) (𝓝 1) := by
  have c : ContinuousAt (fun k : ℝ => (h ^ 2 - k ^ 2) / (h ^ 2 + k ^ 2)) 0 :=
    by fun_prop (disch := positivity)
  have v : (h ^ 2 - (0 : ℝ) ^ 2) / (h ^ 2 + 0 ^ 2) = 1 := by field_simp; ring
  rw [ContinuousAt, v] at c
  refine (c.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (quotient_eq hh hk).symm

/-- The two orders of differentiation are the two iterated limits: the inner limit is the
difference quotient of the first partial derivative along the other axis. -/
theorem inner_limits {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun h => quotient h s) (𝓝[≠] 0) (𝓝 ((dx f (0, s) - dx f (0, 0)) / s)) ∧
    Tendsto (fun k => quotient s k) (𝓝[≠] 0) (𝓝 ((dy f (s, 0) - dy f (0, 0)) / s)) := by
  rw [dx_f, dy_f, gx_axis, gx_axis, gy_axis, gy_axis]
  constructor
  · have e : (-s - -0) / s = -1 := by field_simp; ring
    rw [e]; exact first_h hs
  · have e : (s - 0) / s = 1 := by field_simp; ring
    rw [e]; exact first_k hs

/-- `ana.linearise.false-mixed.witness`. The formulas for the first partial derivatives, the bound
`6 r`, `f` is continuously differentiable, both mixed derivatives exist everywhere and are `-1`
and `1` at the origin, all partial derivatives exist elsewhere, the alternating sum and its two
iterated limits, and the claim is false. -/
theorem witness :
    (∀ x y, (x, y) ≠ (0 : ℝ × ℝ) →
      dx f (x, y) = y * (x ^ 4 + 4 * x ^ 2 * y ^ 2 - y ^ 4) / (x ^ 2 + y ^ 2) ^ 2 ∧
      dy f (x, y) = x * (x ^ 4 - 4 * x ^ 2 * y ^ 2 - y ^ 4) / (x ^ 2 + y ^ 2) ^ 2) ∧
    (dx f 0 = 0 ∧ dy f 0 = 0) ∧
    (∀ x y, |dx f (x, y)| ≤ 6 * √(x ^ 2 + y ^ 2) ∧ |dy f (x, y)| ≤ 6 * √(x ^ 2 + y ^ 2)) ∧
    ContDiff ℝ 1 f ∧
    ((∀ y, dx f (0, y) = -y) ∧ ∀ x, dy f (x, 0) = x) ∧
    (dy (dx f) 0 = -1 ∧ dx (dy f) 0 = 1) ∧
    (∀ p ≠ 0, ∀ n : ℕ∞, ContDiffAt ℝ n f p) ∧
    (∀ h k, h ≠ 0 → k ≠ 0 → quotient h k = f (h, k) / (h * k) ∧
      quotient h k = (h ^ 2 - k ^ 2) / (h ^ 2 + k ^ 2)) ∧
    ((∀ k ≠ 0, Tendsto (fun h => quotient h k) (𝓝[≠] 0) (𝓝 (-1))) ∧
      ∀ h ≠ 0, Tendsto (fun k => quotient h k) (𝓝[≠] 0) (𝓝 1)) ∧
    ¬ Claim := by
  have yx : dy (dx f) 0 = -1 := by rw [dx_f]; exact mixed_yx.deriv
  have xy : dx (dy f) 0 = 1 := by rw [dy_f]; exact mixed_xy.deriv
  refine ⟨fun x y _ => ?_, ?_, ?_, contDiff_f, ?_, ⟨yx, xy⟩, fun p hp n => smooth_away hp n,
    fun h k hh hk => ⟨?_, quotient_eq hh hk⟩, ⟨fun k => first_h, fun h => first_k⟩, fun C => ?_⟩
  · rw [dx_f, dy_f]; exact ⟨gx_eq x y, gy_eq x y⟩
  · rw [dx_f, dy_f]; exact ⟨ite_eq_left rfl, ite_eq_left rfl⟩
  · rw [dx_f, dy_f]; exact bound
  · rw [dx_f, dy_f]; exact ⟨gx_axis, gy_axis⟩
  · simp [quotient, f_axes]
  · have := C f contDiff_f (by rw [dy_f]; exact exists_xy) (by rw [dx_f]; exact exists_yx) 0
    rw [xy, yx] at this
    norm_num at this

/-! ### The last remark of `ana.linearise.symmetric.proof` -/

/-- `f (t p) = t² f p`. -/
theorem f_smul (t : ℝ) (p : ℝ × ℝ) : f (t • p) = t ^ 2 * f p := by
  obtain ⟨x, y⟩ := p
  rcases eq_or_ne t 0 with rfl | ht
  · simp [f]
  rw [Prod.smul_mk, f_eq, f_eq, smul_eq_mul, smul_eq_mul,
    show (t * x) ^ 2 - (t * y) ^ 2 = t ^ 2 * (x ^ 2 - y ^ 2) by ring,
    show (t * x) ^ 2 + (t * y) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht)]
  ring

/-- The derivative of `f` is not differentiable at the origin: a second derivative there would be
symmetric, but its values at the two standard vectors would be `-1` and `1`. -/
theorem not_differentiable : ¬ DifferentiableAt ℝ (fderiv ℝ f) 0 := by
  intro hD
  have sym := (Symmetric.all_parts isOpen_univ (mem_univ (0 : ℝ × ℝ))
    (fun p _ => (hasFDerivAt_f p).differentiableAt) hD).1 (0, 1) (1, 0)
  have val (v w : ℝ × ℝ) :
      HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v) w) (fderiv ℝ (fderiv ℝ f) 0 v w) 0 := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp 0 hD.hasFDerivAt).hasLineDerivAt v
    simpa [HasLineDerivAt] using h
  have a := val (0, 1) (1, 0)
  have b := val (1, 0) (0, 1)
  simp only [(hasFDerivAt_f _).fderiv] at a b
  have a' := a.unique (by simpa using mixed_yx)
  have b' := b.unique (by simpa using mixed_xy)
  rw [a', b'] at sym
  norm_num at sym

/-- The last remark of `ana.linearise.symmetric.proof`, with an example: `f` is continuously
differentiable, the limit in (b) exists at the origin for all `h` and `k`, and `Df` is not
differentiable there. -/
theorem limit_without_second_derivative :
    ContDiff ℝ 1 f ∧
    (∀ h k : ℝ × ℝ, ∃ l : ℝ, Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
      (f (0 + t • h + t • k) - f (0 + t • h) - f (0 + t • k) + f 0)) (𝓝[≠] 0) (𝓝 l)) ∧
    ¬ DifferentiableAt ℝ (fderiv ℝ f) 0 := by
  refine ⟨contDiff_f, fun h k => ⟨f (h + k) - f h - f k, ?_⟩, not_differentiable⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  have z : f 0 = 0 := ite_eq_left rfl
  rw [zero_add, zero_add, ← smul_add, f_smul, f_smul, f_smul, z, smul_eq_mul]
  field_simp
  ring

end Arche.Lessons.First.W5Linearise.FalseMixed
