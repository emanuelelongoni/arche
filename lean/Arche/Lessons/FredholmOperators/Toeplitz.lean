import Arche.Lessons.FredholmOperators.ToeplitzProducts
import Arche.Lessons.FredholmOperators.Atkinson
import Arche.Lessons.FredholmOperators.Perturbation
import Arche.Lessons.Loops.Degree

noncomputable section
open Filter Topology
open scoped unitInterval Real

namespace Arche.Lessons.FredholmOperators.Toeplitz
open ToeplitzProducts Loops.Lifting Loops.Degree

/-- The parametrisation `t ↦ exp (2πit)` of the unit circle by `ℝ/ℤ`. -/
def circ : C(FourierSeries.Bessel.T, Circle) := ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩

/-- The Toeplitz operator with a symbol on the unit circle. -/
def op (f : C(Circle, ℂ)) : Hardy →L[ℂ] Hardy := toeplitz (f.comp circ)

/-- The map `f / |f|` from the circle to itself. -/
def unitMap (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) : C(Circle, Circle) :=
  ⟨fun z => ⟨f z / (‖f z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hf z])⟩,
    Continuous.subtype_mk (f.continuous.div (by fun_prop) fun z => by simpa using hf z) _⟩

/-- The winding number of `f` around `0`: the degree of `f / |f|`, which is `θ(1) - θ(0)` for
a continuous angle `θ` of the loop `s ↦ (f / |f|) (exp (2πis))`. -/
def winding (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) : ℤ := degree (unitMap f hf)

/-- The power `z ^ n` as a symbol. -/
def power (n : ℤ) : C(Circle, ℂ) := ⟨fun z => ((z ^ n : Circle) : ℂ), by fun_prop⟩

lemma op_power (n : ℤ) : op (power n) = toeplitz (AddCircle.fourier n) := by
  refine congrArg toeplitz (ContinuousMap.ext fun t => ?_)
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul]
  rfl

/-! ### Step 1 -/

theorem fredholm (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) : Fredholm (op f) := by
  let g : C(Circle, ℂ) := ⟨fun z => (f z)⁻¹, f.continuous.inv₀ hf⟩
  have gf : g.comp circ * f.comp circ = 1 := ContinuousMap.ext fun t => inv_mul_cancel₀ (hf _)
  have fg : f.comp circ * g.comp circ = 1 := ContinuousMap.ext fun t => mul_inv_cancel₀ (hf _)
  have h1 := diff_compact (g.comp circ) (f.comp circ)
  have h2 := diff_compact (f.comp circ) (g.comp circ)
  rw [diff, gf, toeplitz_one] at h1
  rw [diff, fg, toeplitz_one] at h2
  refine Atkinson.of_inverses (S := op g) (S' := op g) ?_ ?_
  · have := h1.neg
    convert this using 1
    funext x
    simp [op]
  · have := h2.neg
    convert this using 1
    funext x
    simp [op]

/-! ### Step 2 -/

/-- A continuous logarithm: `f(z) = z ^ n exp (g z)`. -/
theorem logarithm (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) :
    ∃ g : C(Circle, ℂ), ∀ z, f z = power (winding f hf) z * Complex.exp (g z) := by
  let n := winding f hf
  let θ := angle (unitMap f hf)
  have hθ : θ 1 - θ 0 = n := delta (unitMap f hf)
  let u (t : I) : ℂ := (Real.log ‖f (lap t)‖ : ℂ) + 2 * π * Complex.I * (θ t - n * (t : ℝ))
  have cu : Continuous u := by
    have : Continuous fun t : I => Real.log ‖f (lap t)‖ :=
      Continuous.log (by fun_prop) fun t => norm_ne_zero_iff.mpr (hf _)
    unfold u
    fun_prop
  have ends' : u 1 = u 0 := by
    have : (θ 1 : ℂ) = θ 0 + n := by
      rw [← sub_eq_iff_eq_add']
      exact_mod_cast hθ
    simp [u, this]
  obtain ⟨g, hg⟩ := descend lap clap onto u cu (ends u ends')
  refine ⟨g, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := onto z
  have h1 : f (lap t) = ‖f (lap t)‖ * Complex.exp (2 * π * Complex.I * θ t) := by
    have h := congrArg (Subtype.val) (angle_spec (unitMap f hf) t)
    have e1 : ((e (θ t) : Circle) : ℂ) = Complex.exp (2 * π * Complex.I * θ t) := by
      rw [e, Circle.coe_exp]
      congr 1
      push_cast
      ring
    rw [← e1]
    change ((e (θ t) : Circle) : ℂ) = f (lap t) / ‖f (lap t)‖ at h
    rw [h, mul_div_cancel₀]
    simpa using hf (lap t)
  have h2 : power n (lap t) = Complex.exp (2 * π * Complex.I * (n * (t : ℝ))) := by
    change ((lap t ^ n : Circle) : ℂ) = _
    rw [Circle.coe_zpow, lap, e, Circle.coe_exp, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  have h3 : (‖f (lap t)‖ : ℂ) = Complex.exp (Real.log ‖f (lap t)‖) := by
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr (hf _))]
  change f (lap t) = power n (lap t) * _
  rw [hg, h2, ← Complex.exp_add]
  conv_lhs => rw [h1, h3, ← Complex.exp_add]
  congr 1
  simp only [u]
  ring

/-! ### Step 3 -/

/-- The operator depends continuously on the symbol. -/
lemma continuous_toeplitz : Continuous toeplitz := by
  let L : FourierSeries.Bessel.F →L[ℂ] (Hardy →L[ℂ] Hardy) := LinearMap.mkContinuous
    { toFun := toeplitz
      map_add' := fun f g => by simpa using toeplitz_lin f g 1
      map_smul' := fun c f => by
        refine ContinuousLinearMap.ext fun x => ?_
        have h0 := DFunLike.congr_fun (toeplitz_lin 0 0 1) x
        rw [one_smul, one_smul, add_zero] at h0
        have h := DFunLike.congr_fun (toeplitz_lin 0 f c) x
        rw [zero_add] at h
        exact h.trans ((congrArg (· + c • toeplitz f x) (left_eq_add.mp h0)).trans (zero_add _)) } 1 fun f => by simpa using toeplitz_norm f
  exact L.continuous

/-- ana.fredholm.toeplitz.proof (Gohberg, Krein). -/
theorem index_eq (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) :
    Fredholm (op f) ∧ index (op f) = -winding f hf := by
  refine ⟨fredholm f hf, ?_⟩
  obtain ⟨g, hg⟩ := logarithm f hf
  let n := winding f hf
  let G : C(I × Circle, ℂ) :=
    ⟨fun p => power n p.2 * Complex.exp (((p.1 : ℝ) : ℂ) * g p.2), by fun_prop⟩
  let path (s : I) : C(Circle, ℂ) := G.curry s
  have hp (s z) : path s z = power n z * Complex.exp (((s : ℝ) : ℂ) * g z) := rfl
  have ne (s z) : path s z ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _)
  have cont : Continuous fun s => op (path s) :=
    continuous_toeplitz.comp ((ContinuousMap.continuous_precomp circ).comp G.curry.continuous)
  have h := Perturbation.path (fun s => op (path s)) cont (fun s => fredholm _ (ne s)) 1 0
  have h1 : path 1 = f := ContinuousMap.ext fun z => by rw [hp, hg z]; simp [n]
  have h0 : path 0 = power n := ContinuousMap.ext fun z => by rw [hp]; simp
  simp only [h1, h0] at h
  rw [h, op_power]
  exact (power_index n).2

end Arche.Lessons.FredholmOperators.Toeplitz

