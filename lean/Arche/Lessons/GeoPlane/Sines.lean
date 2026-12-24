import Arche.Lessons.GeoPlane.Box
import Arche.Lessons.GeoPlane.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The products of sines on a square belong to `H¹₀`, and they are orthogonal both for `∫ uv` and
for the energy. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Sines
open MeasureTheory Filter Set Shared Box Real Lipschitz
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-- The frequency `jπ/s`. -/
def fr (s : ℝ) (j : ℕ) : ℝ := j * π / s

/-- The function `sin (jπ (t-p)/s)` between `p` and `p + s`, and `0` elsewhere. -/
def hump (s : ℝ) (j : ℕ) (p t : ℝ) : ℝ := sin (fr s j * max 0 (min s (t - p)))

lemma hump_in {s p t : ℝ} {j : ℕ} (h : t ∈ Ioo p (p+s)) : hump s j p t = sin (fr s j * (t-p)) := by
  rw [hump, min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])]

lemma hump_out {s p t : ℝ} {j : ℕ} (hs : 0 < s) (h : t ∉ Ioo p (p+s)) : hump s j p t = 0 := by
  rw [hump]
  by_cases a : p < t
  · have : p + s ≤ t := not_lt.mp fun b => h ⟨a, b⟩
    rw [min_eq_left (by linarith), max_eq_right hs.le, fr, div_mul_cancel₀ _ hs.ne', sin_nat_mul_pi]
  · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, sin_zero]

lemma hump_abs (s : ℝ) (j : ℕ) (p t : ℝ) : |hump s j p t| ≤ 1 := abs_sin_le_one _

lemma hump_lip {s : ℝ} (hs : 0 < s) (j : ℕ) (p a b : ℝ) :
    |hump s j p a - hump s j p b| ≤ fr s j * |a - b| := by
  have f0 : 0 ≤ fr s j := by unfold fr; positivity
  have h1 : ∀ x y : ℝ, |sin x - sin y| ≤ |x - y| := fun x y => by
    have := Real.lipschitzWith_sin.dist_le_mul x y
    simpa [Real.dist_eq] using this
  refine (h1 _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg f0]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) f0
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- The rectangle with the corner `p` and the sides `s.1`, `s.2`. -/
def sq (s : ℝ × ℝ) (p : ℝ × ℝ) : Set E := box (Ioo p.1 (p.1+s.1)) (Ioo p.2 (p.2+s.2))

/-- The product of two sines on the rectangle, extended by `0`. -/
def wave (s : ℝ × ℝ) (p : ℝ × ℝ) (m : ℕ × ℕ) (x : E) : ℝ := hump s.1 m.1 p.1 (x 0) * hump s.2 m.2 p.2 (x 1)

/-- Its gradient. -/
def slope (s : ℝ × ℝ) (p : ℝ × ℝ) (m : ℕ × ℕ) (x : E) : E :=
  !₂[fr s.1 m.1 * cos (fr s.1 m.1 * (x 0 - p.1)) * sin (fr s.2 m.2 * (x 1 - p.2)),
    sin (fr s.1 m.1 * (x 0 - p.1)) * (fr s.2 m.2 * cos (fr s.2 m.2 * (x 1 - p.2)))]

lemma sq_open (s : ℝ × ℝ) (p : ℝ × ℝ) : IsOpen (sq s p) := by
  have c0 : Continuous fun x : E => x 0 := by fun_prop
  have c1 : Continuous fun x : E => x 1 := by fun_prop
  exact (isOpen_Ioo.preimage c0).inter (isOpen_Ioo.preimage c1)

lemma wave_out {s : ℝ × ℝ} (h1 : 0 < s.1) (h2 : 0 < s.2) {p : ℝ × ℝ} (m : ℕ × ℕ) {x : E} (h : x ∉ sq s p) :
    wave s p m x = 0 := by
  rw [wave]
  by_cases a : x 0 ∈ Ioo p.1 (p.1+s.1)
  · rw [hump_out (t := x 1) h2 fun b => h ⟨a, b⟩, mul_zero]
  · rw [hump_out h1 a, zero_mul]

lemma wave_lip {s : ℝ × ℝ} (h1 : 0 < s.1) (h2 : 0 < s.2) (p : ℝ × ℝ) (m : ℕ × ℕ) :
    LipschitzWith (Real.toNNReal (fr s.1 m.1 + fr s.2 m.2)) (wave s p m) := by
  have f1 : 0 ≤ fr s.1 m.1 := by unfold fr; positivity
  have f2 : 0 ≤ fr s.2 m.2 := by unfold fr; positivity
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.coe_toNNReal _ (add_nonneg f1 f2), Real.dist_eq, dist_eq_norm]
  have c : ∀ i, |a i - b i| ≤ ‖a - b‖ := fun i => PiLp.norm_apply_le (a - b) i
  have e : wave s p m a - wave s p m b =
      (hump s.1 m.1 p.1 (a 0) - hump s.1 m.1 p.1 (b 0)) * hump s.2 m.2 p.2 (a 1) +
      hump s.1 m.1 p.1 (b 0) * (hump s.2 m.2 p.2 (a 1) - hump s.2 m.2 p.2 (b 1)) := by
    unfold wave; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  have k1 := (hump_lip h1 m.1 p.1 (a 0) (b 0)).trans (mul_le_mul_of_nonneg_left (c 0) f1)
  have k2 := (hump_lip h2 m.2 p.2 (a 1) (b 1)).trans (mul_le_mul_of_nonneg_left (c 1) f2)
  refine add_le_add ?_ ?_
  · exact (mul_le_of_le_one_right (abs_nonneg _) (hump_abs ..)).trans k1
  · exact (mul_le_of_le_one_left (abs_nonneg _) (hump_abs ..)).trans k2

lemma wave_gradient {s : ℝ × ℝ} {p : ℝ × ℝ} (m : ℕ × ℕ) {x : E} (h : x ∈ sq s p) :
    gradient (wave s p m) x = slope s p m x := by
  have e : wave s p m =ᶠ[𝓝 x] fun y => sin (fr s.1 m.1 * (y 0 - p.1)) * sin (fr s.2 m.2 * (y 1 - p.2)) := by
    filter_upwards [(sq_open s p).mem_nhds h] with y hy
    rw [wave, hump_in (t := y 0) hy.1, hump_in (t := y 1) hy.2]
  have d : ∀ i : Fin 2, HasFDerivAt (fun y : E => y i) (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).hasFDerivAt
  have D := (((d 0).sub_const p.1).const_mul (fr s.1 m.1)).sin.mul
    (((d 1).sub_const p.2).const_mul (fr s.2 m.2)).sin
  have D' := D.congr_of_eventuallyEq e
  refine ext_inner_left ℝ fun v => ?_
  rw [real_inner_comm]
  refine (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).trans ?_
  rw [D'.fderiv]
  simp [slope, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The product of sines belongs to `H¹₀(Ω)` for every bounded open `Ω` that contains the
rectangle. -/
lemma wave_rep {Ω : Set E} (b : Bornology.IsBounded Ω) (o : IsOpen Ω) {s : ℝ × ℝ} (h1 : 0 < s.1) (h2 : 0 < s.2)
    {p : ℝ × ℝ} (h : sq s p ⊆ Ω) (m : ℕ × ℕ) :
    Rep Ω (wave s p m) ((sq s p).indicator (slope s p m)) := by
  obtain ⟨q, hq, a, c⟩ := lipschitz_rep b o (wave_lip h1 h2 p m) fun x hx => wave_out h1 h2 m fun k => hx (h k)
  refine ⟨q, hq, a, c.trans ?_⟩
  filter_upwards [ae_restrict_of_ae (zero_gradient (wave_lip h1 h2 p m))] with x hx
  by_cases k : x ∈ sq s p
  · rw [indicator_of_mem k, wave_gradient m k]
  · rw [indicator_of_notMem k, hx (wave_out h1 h2 m k)]

lemma shift (s p : ℝ) (hs : 0 < s) (f : ℝ → ℝ) :
    ∫ t in Ioo p (p+s), f (t - p) = ∫ t in (0:ℝ)..s, f t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right f p]
  simp

lemma cos_int {s : ℝ} (hs : 0 < s) (n : ℤ) :
    ∫ t in (0:ℝ)..s, cos (n * π / s * t) = if n = 0 then s else 0 := by
  split_ifs with h
  · simp [h]
  · have c : (n:ℝ) * π / s ≠ 0 := by have : (n:ℝ) ≠ 0 := by exact_mod_cast h
                                     positivity
    rw [intervalIntegral.integral_comp_mul_left _ c, integral_cos, div_mul_cancel₀ _ hs.ne',
      sin_int_mul_pi]
    simp

/-- The sines are orthogonal. -/
lemma sin_int {s : ℝ} (hs : 0 < s) (p : ℝ) {j k : ℕ} (hj : 1 ≤ j) :
    ∫ t in Ioo p (p+s), sin (fr s j * (t-p)) * sin (fr s k * (t-p)) = if j = k then s/2 else 0 := by
  rw [shift s p hs fun t => sin (fr s j * t) * sin (fr s k * t)]
  have e : ∀ t, sin (fr s j * t) * sin (fr s k * t) =
      (cos (((j - k : ℤ):ℝ) * π / s * t) - cos (((j + k : ℤ):ℝ) * π / s * t)) / 2 := by
    intro t
    have a : ((j - k : ℤ):ℝ) * π / s * t = fr s j * t - fr s k * t := by unfold fr; push_cast; ring
    have b : ((j + k : ℤ):ℝ) * π / s * t = fr s j * t + fr s k * t := by unfold fr; push_cast; ring
    rw [a, b, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    cos_int hs, cos_int hs, ite_eq_right (show ¬ ((j:ℤ) + k = 0) by omega)]
  by_cases h : j = k
  · simp [h]
  · rw [ite_eq_right (show ¬ ((j:ℤ) - k = 0) by omega), ite_eq_right h]; simp

/-- The cosines are orthogonal. -/
lemma cos_int' {s : ℝ} (hs : 0 < s) (p : ℝ) {j k : ℕ} (hj : 1 ≤ j) :
    ∫ t in Ioo p (p+s), cos (fr s j * (t-p)) * cos (fr s k * (t-p)) = if j = k then s/2 else 0 := by
  rw [shift s p hs fun t => cos (fr s j * t) * cos (fr s k * t)]
  have e : ∀ t, cos (fr s j * t) * cos (fr s k * t) =
      (cos (((j - k : ℤ):ℝ) * π / s * t) + cos (((j + k : ℤ):ℝ) * π / s * t)) / 2 := by
    intro t
    have a : ((j - k : ℤ):ℝ) * π / s * t = fr s j * t - fr s k * t := by unfold fr; push_cast; ring
    have b : ((j + k : ℤ):ℝ) * π / s * t = fr s j * t + fr s k * t := by unfold fr; push_cast; ring
    rw [a, b, cos_sub, cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    cos_int hs, cos_int hs, ite_eq_right (show ¬ ((j:ℤ) + k = 0) by omega)]
  by_cases h : j = k
  · simp [h]
  · rw [ite_eq_right (show ¬ ((j:ℤ) - k = 0) by omega), ite_eq_right h]; simp

/-- `∫ u v` for two products on the same rectangle. -/
lemma wave_orth {s : ℝ × ℝ} (s1 : 0 < s.1) (s2 : 0 < s.2) (p : ℝ × ℝ) {m k : ℕ × ℕ} (h1 : 1 ≤ m.1) (h2 : 1 ≤ m.2) :
    ∫ x in sq s p, wave s p m x * wave s p k x = if m = k then s.1*s.2/4 else 0 := by
  have e : ∫ x in sq s p, wave s p m x * wave s p k x = ∫ x in sq s p,
      (sin (fr s.1 m.1 * (x 0 - p.1)) * sin (fr s.1 k.1 * (x 0 - p.1))) *
      (sin (fr s.2 m.2 * (x 1 - p.2)) * sin (fr s.2 k.2 * (x 1 - p.2))) :=
    setIntegral_congr_fun (sq_open s p).measurableSet fun x hx => by
      simp only [wave, hump_in (t := x 0) hx.1, hump_in (t := x 1) hx.2]; ring
  rw [e, sq, integral_box _ _ (fun t => sin (fr s.1 m.1 * (t - p.1)) * sin (fr s.1 k.1 * (t - p.1)))
    (fun t => sin (fr s.2 m.2 * (t - p.2)) * sin (fr s.2 k.2 * (t - p.2))), sin_int s1 _ h1, sin_int s2 _ h2]
  by_cases a : m.1 = k.1 <;> by_cases b : m.2 = k.2 <;> simp [Prod.ext_iff, a, b]
  ring

lemma sq_bounded (s : ℝ × ℝ) (p : ℝ × ℝ) : Bornology.IsBounded (sq s p) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨(|p.1| + |s.1|) + (|p.2| + |s.2|), fun x hx => mem_closedBall_zero_iff.mpr ?_⟩
  have bd : ∀ {t q s : ℝ}, t ∈ Ioo q (q+s) → |t| ≤ |q| + |s| := fun {t q s} h => by
    rw [abs_le]
    constructor
    · linarith [h.1, neg_abs_le q, abs_nonneg s]
    · linarith [h.2, le_abs_self q, le_abs_self s]
  have h0 : |x 0| ≤ _ := bd hx.1
  have h1 : |x 1| ≤ _ := bd hx.2
  refine le_trans ?_ (add_le_add h0 h1)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]

/-- The energy of two products on the same rectangle. -/
lemma slope_orth {s : ℝ × ℝ} (s1 : 0 < s.1) (s2 : 0 < s.2) (p : ℝ × ℝ) {m k : ℕ × ℕ} (h1 : 1 ≤ m.1) (h2 : 1 ≤ m.2) :
    ∫ x in sq s p, ⟪slope s p m x, slope s p k x⟫ =
      (fr s.1 m.1^2 + fr s.2 m.2^2) * if m = k then s.1*s.2/4 else 0 := by
  have i : ∀ f : E → ℝ, Continuous f → IntegrableOn f (sq s p) := fun f hf =>
    (hf.locallyIntegrable.integrableOn_isCompact (sq_bounded s p).isCompact_closure).mono_set
      subset_closure
  have e : ∀ x : E, ⟪slope s p m x, slope s p k x⟫ =
      (fr s.1 m.1 * fr s.1 k.1) * ((cos (fr s.1 m.1 * (x 0 - p.1)) * cos (fr s.1 k.1 * (x 0 - p.1))) *
        (sin (fr s.2 m.2 * (x 1 - p.2)) * sin (fr s.2 k.2 * (x 1 - p.2)))) +
      (fr s.2 m.2 * fr s.2 k.2) * ((sin (fr s.1 m.1 * (x 0 - p.1)) * sin (fr s.1 k.1 * (x 0 - p.1))) *
        (cos (fr s.2 m.2 * (x 1 - p.2)) * cos (fr s.2 k.2 * (x 1 - p.2)))) := by
    intro x
    simp [slope, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  simp_rw [e]
  rw [integral_add (i _ (by fun_prop)) (i _ (by fun_prop)), integral_const_mul, integral_const_mul,
    sq,
    integral_box _ _ (fun t => cos (fr s.1 m.1 * (t - p.1)) * cos (fr s.1 k.1 * (t - p.1)))
      (fun t => sin (fr s.2 m.2 * (t - p.2)) * sin (fr s.2 k.2 * (t - p.2))),
    integral_box _ _ (fun t => sin (fr s.1 m.1 * (t - p.1)) * sin (fr s.1 k.1 * (t - p.1)))
      (fun t => cos (fr s.2 m.2 * (t - p.2)) * cos (fr s.2 k.2 * (t - p.2))),
    sin_int s1 _ h1, sin_int s2 _ h2, cos_int' s1 _ h1, cos_int' s2 _ h2]
  by_cases a : m.1 = k.1 <;> by_cases b : m.2 = k.2 <;> simp [Prod.ext_iff, a, b]
  ring

end Arche.Lessons.GeoPlane.Sines
