import Mathlib
import Arche.Lessons.Conformal.Products
import Arche.Lessons.GammaFunction.BohrMollerup
import Arche.Lessons.GammaFunction.Reflection
import Arche.Lessons.GammaFunction.Duplication

/-! nt.explicit.continuation.proof, Step 1: the product for `1/Γ`. -/

open Set Filter Complex Metric
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.ExplicitFormula.GammaProduct
local notation "γ₀" => Real.eulerMascheroniConstant

/-- The product index `i` stands for `n = i+1`; `1 + f i s = (1+s/n)e^{-s/n}`. -/
def f (i : ℕ) (s : ℂ) : ℂ := (1 + s / (i + 1)) * exp (-(s / (i + 1))) - 1

lemma small (w : ℂ) : ‖(1 + w) * exp (-w) - 1‖ ≤ ‖w‖ ^ 2 * ((1 + ‖w‖) * Real.exp ‖w‖ + 1) := by
  have h := norm_exp_sub_sum_le_norm_mul_exp (-w) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, norm_neg] at h
  norm_num at h
  have e : (1 + w) * exp (-w) - 1 = (1 + w) * (exp (-w) - (1 + -w)) - w ^ 2 := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow]
  have h1 : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans (by simp)
  have := mul_le_mul h1 h (norm_nonneg _) (by positivity)
  linarith

lemma major : Conformal.Products.Major f univ := by
  intro c r hr _
  let ρ := ‖c‖ + r
  have sq : Summable fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine ⟨_, sq.mul_left (ρ ^ 2 * ((1 + ρ) * Real.exp ρ + 1)), fun i z hz => ?_⟩
  have hz' : ‖z‖ ≤ ρ := by
    have := mem_closedBall_iff_norm.mp hz
    linarith [norm_sub_norm_le z c]
  have n : ‖z / ((i : ℂ) + 1)‖ = ‖z‖ / (i + 1) := by
    rw [norm_div]; congr 1; exact_mod_cast Complex.norm_natCast (i + 1)
  refine (small _).trans ?_
  rw [n]
  have i1 : (1 : ℝ) ≤ i + 1 := by simp
  have b1 : ‖z‖ / (i + 1) ≤ ρ := (div_le_self (norm_nonneg _) i1).trans hz'
  have b2 : (‖z‖ / (i + 1)) ^ 2 ≤ ρ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2) := by
    rw [div_pow, mul_one_div]; gcongr
  calc _ ≤ ρ ^ 2 * (1 / ((i : ℝ) + 1) ^ 2) * ((1 + ρ) * Real.exp ρ + 1) := by gcongr
    _ = _ := by ring

lemma fDiff (i : ℕ) : Differentiable ℂ (f i) := by
  have : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  unfold f; fun_prop

/-- The `N`-th partial product with the factor `s e^{γ₀ s}`. -/
def part (N : ℕ) (s : ℂ) : ℂ := s * exp (γ₀ * s) * ∏ i ∈ Finset.range N, (1 + f i s)

lemma factorZero (i : ℕ) (s : ℂ) : 1 + f i s = 0 ↔ s = -((i : ℂ) + 1) := by
  have h : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  rw [f, add_sub_cancel, mul_eq_zero, or_iff_left (exp_ne_zero _)]
  rw [show 1 + s / ((i : ℂ) + 1) = (s + (i + 1)) / (i + 1) by field_simp; ring,
    div_eq_zero_iff, or_iff_left h, ← eq_neg_iff_add_eq_zero]

lemma factorOrder (i : ℕ) : analyticOrderAt (fun s => 1 + f i s) (-((i : ℂ) + 1)) = 1 := by
  have h : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  refine ((fDiff i).const_add 1).analyticAt _ |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((factorZero i _).mpr rfl) ?_
  have a : HasDerivAt (fun s : ℂ => s / ((i : ℂ) + 1)) (1 / ((i : ℂ) + 1)) (-((i : ℂ) + 1)) :=
    (hasDerivAt_id _).div_const _
  have d := (((a.const_add 1).mul a.neg.cexp).sub_const 1).const_add 1
  have e : (fun s => 1 + f i s) = fun s : ℂ => 1 + ((1 + s / ((i : ℂ) + 1)) *
      exp (-(s / ((i : ℂ) + 1))) - 1) := rfl
  have d' := d.deriv
  rw [e]
  refine (show deriv _ _ = _ from d').trans_ne ?_
  rw [neg_div, div_self h]
  simp [h, exp_ne_zero]

/-- The product converges to an entire function with simple zeros at `0,-1,-2,…`. -/
lemma limitFunction : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
    TendstoLocallyUniformlyOn part G atTop univ ∧
    (∀ s, G s = 0 ↔ ∃ n : ℕ, s = -(n : ℂ)) ∧ ∀ n : ℕ, analyticOrderAt G (-(n : ℂ)) = 1 := by
  obtain ⟨F, dF, uF, zF, oF⟩ := Conformal.Products.products isOpen_univ
    (fun i => (fDiff i).differentiableOn) major
  have dF' := differentiableOn_univ.mp dF
  have pre : Differentiable ℂ fun s : ℂ => s * exp (γ₀ * s) := by fun_prop
  have hz (s : ℂ) : s * exp (γ₀ * s) * F s = 0 ↔ ∃ n : ℕ, s = -(n : ℂ) := by
    rw [mul_eq_zero, mul_eq_zero, or_iff_left (exp_ne_zero _), zF s trivial]
    simp only [factorZero]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨i + 1, by simp [h]⟩
    · rintro ⟨n, h⟩
      cases n with
      | zero => left; simpa using h
      | succ i => right; exact ⟨i, by simpa using h⟩
  refine ⟨fun s => s * exp (γ₀ * s) * F s, pre.mul dF', ?_, hz, fun n => ?_⟩
  · have lf : TendstoLocallyUniformlyOn (fun N s => ∏ i ∈ Finset.range N, (1 + f i s)) F atTop
        univ := by
      intro u hu a _
      exact ⟨closedBall a 1, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a one_pos),
        uF a 1 (subset_univ _) u hu⟩
    have cst : TendstoLocallyUniformlyOn (fun (_ : ℕ) (s : ℂ) => s * exp (γ₀ * s))
        (fun s => s * exp (γ₀ * s)) atTop univ := by
      intro u hu a _
      exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
    exact cst.mul₀ lf pre.continuous.continuousOn dF'.continuous.continuousOn
  · have oE (a : ℂ) : analyticOrderAt (fun s : ℂ => exp (γ₀ * s)) a = 0 :=
      analyticOrderAt_eq_zero.mpr (.inr (exp_ne_zero _))
    have anE (a : ℂ) : AnalyticAt ℂ (fun s : ℂ => exp (γ₀ * s)) a :=
      (by fun_prop : Differentiable ℂ fun s : ℂ => exp (γ₀ * s)).analyticAt a
    have anI (a : ℂ) : AnalyticAt ℂ (fun s : ℂ => s) a := analyticAt_id
    have split : analyticOrderAt (fun s => s * exp (γ₀ * s) * F s) (-(n : ℂ)) =
        analyticOrderAt (fun s : ℂ => s) (-(n : ℂ)) + analyticOrderAt F (-(n : ℂ)) := by
      rw [show (fun s => s * exp (γ₀ * s) * F s) = ((fun s : ℂ => s) * fun s => exp (γ₀ * s)) * F
        from rfl, analyticOrderAt_mul ((anI _).mul (anE _)) (dF'.analyticAt _),
        analyticOrderAt_mul (anI _) (anE _), oE, add_zero]
    rw [split]
    cases n with
    | zero =>
      have F0 : F 0 ≠ 0 := by
        rw [Ne, zF 0 trivial]
        rintro ⟨i, h⟩
        simp only [f] at h; simp at h
      have : analyticOrderAt (fun s : ℂ => s) 0 = 1 :=
        analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
      simp [this, analyticOrderAt_eq_zero.mpr (.inr F0)]
    | succ i =>
      have n0 : -((i + 1 : ℕ) : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast i.succ_ne_zero)
      have H := oF isConnected_univ (fun j => ⟨0, trivial, by simp [f]⟩) (-((i + 1 : ℕ) : ℂ))
        trivial ((zF _ trivial).mpr ⟨i, by rw [factorZero]; push_cast; rfl⟩)
      have S := hasSum_single (f := fun j => analyticOrderAt (fun z => 1 + f j z)
        (-((i + 1 : ℕ) : ℂ))) i (fun j hj => by
          refine analyticOrderAt_eq_zero.mpr (.inr fun h => hj ?_)
          have := (factorZero j _).mp h
          push_cast at this
          have : (i : ℂ) = j := by linear_combination -this
          exact_mod_cast this.symm)
      have o1 : analyticOrderAt (fun s : ℂ => s) (-((i + 1 : ℕ) : ℂ)) = 0 :=
        analyticOrderAt_eq_zero.mpr (.inr n0)
      rw [H.unique S, o1, zero_add]
      push_cast
      exact factorOrder i

/-- For `x > 0` the partial products tend to `1/Γ(x)`, by the limit of Bohr and Mollerup. -/
lemma realLimit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N => part N x) atTop (𝓝 ((Real.Gamma x)⁻¹ : ℝ)) := by
  have B := ((GammaFunction.BohrMollerup.uniqueness (f := Real.Gamma)
    (fun _ h => Real.Gamma_pos_of_pos h) Real.Gamma_one (fun _ h => Real.Gamma_add_one h.ne')
    Real.convexOn_log_Gamma).2 x hx).inv₀ (Real.Gamma_pos_of_pos hx).ne'
  have E : Tendsto (fun N : ℕ => Real.exp (x * (γ₀ - (harmonic N - Real.log N)))) atTop
      (𝓝 (Real.exp (x * (γ₀ - γ₀)))) :=
    ((Real.tendsto_harmonic_sub_log.const_sub γ₀).const_mul x).rexp
  rw [sub_self, mul_zero, Real.exp_zero] at E
  have T := B.mul E
  rw [mul_one] at T
  refine ((continuous_ofReal.tendsto _).comp T).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have key : ∀ N : ℕ, x * ∏ i ∈ Finset.range N, ((1 + x / ((i : ℝ) + 1)) *
      Real.exp (-(x / ((i : ℝ) + 1)))) =
      GammaFunction.BohrMollerup.P x (N + 1) / N.factorial * Real.exp (-(x * harmonic N)) := by
    intro N
    induction N with
    | zero => simp [GammaFunction.BohrMollerup.P]
    | succ N ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, harmonic_succ, Nat.factorial_succ,
        show GammaFunction.BohrMollerup.P x (N + 1 + 1) =
          GammaFunction.BohrMollerup.P x (N + 1) * (x + ((N + 1 : ℕ) : ℝ)) from
          Finset.prod_range_succ _ _]
      push_cast
      rw [show -(x * ((harmonic N : ℝ) + ((N : ℝ) + 1)⁻¹)) =
        -(x * harmonic N) + -(x / ((N : ℝ) + 1)) by ring, Real.exp_add]
      have : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  have k := key N
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have real : (GammaFunction.BohrMollerup.G x N)⁻¹ *
      Real.exp (x * (γ₀ - (harmonic N - Real.log N))) = Real.exp (γ₀ * x) *
      (x * ∏ i ∈ Finset.range N, ((1 + x / ((i : ℝ) + 1)) *
      Real.exp (-(x / ((i : ℝ) + 1))))) := by
    rw [k, GammaFunction.BohrMollerup.G, inv_div, Real.rpow_def_of_pos N0,
      show x * (γ₀ - (harmonic N - Real.log N)) = γ₀ * x + -(x * harmonic N) + Real.log N * x by
        ring, Real.exp_add, Real.exp_add]
    have := Real.exp_ne_zero (Real.log N * x)
    field_simp
  simp only [Function.comp_apply]
  rw [real, part]
  simp only [f, add_sub_cancel]
  push_cast
  ring

/-- Entire functions that agree on `(0,1)` agree everywhere. -/
lemma entireEq {u v : ℂ → ℂ} (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (h : ∀ x : ℝ, 0 < x → x < 1 → u x = v x) (s : ℂ) : u s = v s := by
  refine (hu.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hv.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (mem_univ ((1/2 : ℝ) : ℂ)) ?_ (mem_univ s)
  have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1/2)) (𝓝[≠] ((1/2 : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with x hx h
      exact hx (ofReal_injective h)⟩
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (1/2 : ℝ) < 1))] with x hx
  exact h x hx.1 hx.2

lemma invDiff : Differentiable ℂ fun s => (Complex.Gamma s)⁻¹ := by
  simpa [one_div] using Complex.differentiable_one_div_Gamma

/-- The product is `1/Γ` with Mathlib's complex Gamma function. -/
lemma product : TendstoLocallyUniformlyOn part (fun s => (Complex.Gamma s)⁻¹) atTop univ ∧
    (∀ s, (Complex.Gamma s)⁻¹ = 0 ↔ ∃ n : ℕ, s = -(n : ℂ)) ∧
    ∀ n : ℕ, analyticOrderAt (fun s => (Complex.Gamma s)⁻¹) (-(n : ℂ)) = 1 := by
  obtain ⟨G, dG, lG, zG, oG⟩ := limitFunction
  have e : G = fun s => (Complex.Gamma s)⁻¹ := funext (entireEq dG invDiff fun x hx _ => by
    have t := (lG.tendsto_at (mem_univ (x : ℂ)))
    rw [tendsto_nhds_unique t (realLimit hx), Complex.Gamma_ofReal]
    push_cast; rfl)
  subst e
  exact ⟨lG, zG, oG⟩

/-- The reflection formula for all complex `s`, from the one on `(0,1)`. -/
lemma reflection (s : ℂ) :
    sin (π * s) = π * ((Complex.Gamma s)⁻¹ * (Complex.Gamma (1 - s))⁻¹) := by
  have d1 : Differentiable ℂ fun s : ℂ => sin (π * s) := by fun_prop
  have d2 : Differentiable ℂ fun s => (Complex.Gamma (1 - s))⁻¹ :=
    invDiff.comp (differentiable_id.const_sub 1)
  refine entireEq d1 ((invDiff.mul d2).const_mul (π : ℂ)) (fun x hx h1 => ?_) s
  have h := (GammaFunction.Reflection.byIntegral hx h1).1.trans
    (GammaFunction.Reflection.byIntegral hx h1).2
  have p : 0 < Real.sin (π * x) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_right Real.pi_pos h1)
  have g1 := (Real.Gamma_pos_of_pos hx).ne'
  have g2 := (Real.Gamma_pos_of_pos (show 0 < 1 - x by linarith)).ne'
  have r : Real.sin (π * x) = π * ((Real.Gamma x)⁻¹ * (Real.Gamma (1 - x))⁻¹) := by
    rw [← mul_inv, h]; field_simp
  change sin (π * x) = π * ((Complex.Gamma x)⁻¹ * (Complex.Gamma (1 - x))⁻¹)
  rw [← ofReal_one, ← ofReal_sub, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← ofReal_mul,
    ← ofReal_sin, r]
  push_cast; rfl

/-- The duplication formula for all complex `s`, from the one on `(0,1)`. -/
lemma duplication (s : ℂ) : (Complex.Gamma (2 * s))⁻¹ =
    (2 : ℂ) ^ (1 - 2 * s) * √π * ((Complex.Gamma s)⁻¹ * (Complex.Gamma (s + 1/2))⁻¹) := by
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have d1 : Differentiable ℂ fun s => (Complex.Gamma (2 * s))⁻¹ :=
    invDiff.comp (differentiable_id.const_mul 2)
  have d2 : Differentiable ℂ fun s => (Complex.Gamma (s + 1/2))⁻¹ :=
    invDiff.comp (differentiable_id.add_const _)
  have d3 : Differentiable ℂ fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s) * √π :=
    ((show Differentiable ℂ fun s : ℂ => 1 - 2 * s by fun_prop).const_cpow (.inl two)).mul_const _
  refine entireEq d1 (d3.mul (invDiff.mul d2)) (fun x hx h1 => ?_) s
  have h := GammaFunction.Duplication.duplication hx
  have g1 := (Real.Gamma_pos_of_pos hx).ne'
  have g2 := (Real.Gamma_pos_of_pos (show 0 < x + 1/2 by linarith)).ne'
  have g3 := (Real.Gamma_pos_of_pos (show 0 < 2 * x by linarith)).ne'
  have r : (Real.Gamma (2 * x))⁻¹ = (2 : ℝ) ^ (1 - 2 * x) * √π *
      ((Real.Gamma x)⁻¹ * (Real.Gamma (x + 1/2))⁻¹) := by
    rw [← mul_inv, h]
    have := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have : (2 : ℝ) ^ (1 - 2 * x) ≠ 0 := by positivity
    field_simp
  change (Complex.Gamma (2 * x))⁻¹ = (2 : ℂ) ^ (1 - 2 * (x : ℂ)) * √π *
    ((Complex.Gamma x)⁻¹ * (Complex.Gamma (x + 1/2))⁻¹)
  have c1 : (2 * x : ℂ) = ((2 * x : ℝ) : ℂ) := by push_cast; rfl
  have c2 : (x + 1/2 : ℂ) = ((x + 1/2 : ℝ) : ℂ) := by push_cast; rfl
  have c3 : (2 : ℂ) ^ (1 - ((2 * x : ℝ) : ℂ)) = ((2 : ℝ) ^ (1 - 2 * x) : ℝ) := by
    rw [ofReal_cpow (by norm_num)]; push_cast; rfl
  rw [c1, c2, c3, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← ofReal_inv, r]
  push_cast; rfl

/-- The series for the logarithmic derivative; `i` stands for `n = i+1`. -/
lemma logSeries {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    HasSum (fun i : ℕ => s / (((i : ℂ) + 1) * ((i : ℂ) + 1 + s)))
      (deriv Complex.Gamma s / Complex.Gamma s + γ₀ + 1 / s) := by
  obtain ⟨lG, zG, _⟩ := product
  have s0 : s ≠ 0 := by simpa using hs 0
  have g0 : (Complex.Gamma s)⁻¹ ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := (zG s).mp h; exact hs n hn
  have fd (i : ℕ) : Differentiable ℂ fun s => 1 + f i s := (fDiff i).const_add 1
  have nz (i : ℕ) : 1 + f i s ≠ 0 := fun h => hs (i + 1) (by
    rw [(factorZero i s).mp h]; push_cast; rfl)
  have pd (N : ℕ) : Differentiable ℂ (part N) := by
    unfold part
    exact Differentiable.mul (by fun_prop) (Differentiable.fun_finsetProd fun i _ => fd i)
  have T := ((lG.deriv (Eventually.of_forall fun N => (pd N).differentiableOn)
    isOpen_univ).tendsto_at (mem_univ s)).div (lG.tendsto_at (mem_univ s)) g0
  have one (i : ℕ) : logDeriv (fun s => 1 + f i s) s =
      1 / ((i : ℂ) + 1 + s) - 1 / ((i : ℂ) + 1) := by
    have h : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
    have h' : (i : ℂ) + 1 + s ≠ 0 := fun h' => hs (i + 1) (by
      push_cast; linear_combination h')
    have a : HasDerivAt (fun s : ℂ => s / ((i : ℂ) + 1)) (1 / ((i : ℂ) + 1)) s :=
      (hasDerivAt_id _).div_const _
    have d : HasDerivAt (fun s => 1 + f i s) _ s :=
      (((a.const_add 1).mul a.neg.cexp).sub_const 1).const_add 1
    have := nz i
    rw [logDeriv_apply, d.deriv, div_eq_iff this, f]
    have := exp_ne_zero (-(s / ((i : ℂ) + 1)))
    simp only [Pi.neg_apply]
    field_simp
    ring
  have fin (N : ℕ) : deriv (part N) s / part N s = 1 / s + γ₀ +
      ∑ i ∈ Finset.range N, (1 / ((i : ℂ) + 1 + s) - 1 / ((i : ℂ) + 1)) := by
    have e1 : logDeriv (fun s : ℂ => s * exp (γ₀ * s)) s = 1 / s + γ₀ := by
      have d : HasDerivAt (fun s : ℂ => s * exp (γ₀ * s)) _ s :=
        (hasDerivAt_id s).mul (((hasDerivAt_id s).const_mul (γ₀ : ℂ)).cexp)
      rw [logDeriv_apply, d.deriv]
      have := exp_ne_zero (γ₀ * s)
      simp only [id]
      field_simp
    rw [← logDeriv_apply]
    unfold part
    rw [logDeriv_fun_mul (f := fun s : ℂ => s * exp (γ₀ * s)) s (mul_ne_zero s0 (exp_ne_zero _)) (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
      (by fun_prop) (Differentiable.fun_finsetProd (fun i _ => fd i) s), e1]
    congr 1
    have := logDeriv_fun_prod (s := Finset.range N) (f := fun i s => 1 + f i s) (x := s)
      (fun i _ => nz i) (fun i _ => fd i s)
    rw [← Finset.sum_congr rfl fun i _ => one i, ← this]
  have inv : deriv (fun s => (Complex.Gamma s)⁻¹) s / (Complex.Gamma s)⁻¹ =
      -(deriv Complex.Gamma s / Complex.Gamma s) := by
    have g : Complex.Gamma s ≠ 0 := by simpa using g0
    have d := (Complex.differentiableAt_Gamma s hs).hasDerivAt.fun_inv g
    rw [d.deriv]; field_simp
  have T' : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
      s / (((i : ℂ) + 1) * ((i : ℂ) + 1 + s))) atTop
      (𝓝 (deriv Complex.Gamma s / Complex.Gamma s + γ₀ + 1 / s)) := by
    have := (T.neg.add_const (1 / s + (γ₀ : ℂ)))
    simp only [Pi.div_apply, Function.comp_apply] at this
    rw [inv] at this
    convert! this using 2 with N
    · rw [fin N, neg_add, ← Finset.sum_neg_distrib, neg_add_eq_sub, sub_add_cancel]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
      have h' : (i : ℂ) + 1 + s ≠ 0 := fun h' => hs (i + 1) (by
        push_cast; linear_combination h')
      field_simp
      ring
    · ring
  have S : Summable fun i : ℕ => s / (((i : ℂ) + 1) * ((i : ℂ) + 1 + s)) := by
    have sq : Summable fun i : ℕ => 2 * ‖s‖ * (1 / ((i : ℝ) + 1) ^ 2) := by
      simpa using ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left (2 * ‖s‖)
    refine Summable.of_norm_bounded_eventually_nat sq ?_
    filter_upwards [eventually_ge_atTop ⌈2 * ‖s‖⌉₊] with i hi
    have hi' : 2 * ‖s‖ ≤ i := (Nat.le_ceil _).trans (by exact_mod_cast hi)
    have n1 : ‖(i : ℂ) + 1‖ = i + 1 := by exact_mod_cast Complex.norm_natCast (i + 1)
    have n2 : ((i : ℝ) + 1) / 2 ≤ ‖(i : ℂ) + 1 + s‖ := by
      have := norm_sub_norm_le ((i : ℂ) + 1) (-s)
      rw [n1, norm_neg, sub_neg_eq_add] at this
      linarith
    rw [norm_div, norm_mul, n1]
    calc ‖s‖ / ((i + 1) * ‖(i : ℂ) + 1 + s‖) ≤ ‖s‖ / ((i + 1) * (((i : ℝ) + 1) / 2)) := by gcongr
      _ = _ := by field_simp
  exact (S.hasSum_iff_tendsto_nat).mpr T'

end Arche.Lessons.ExplicitFormula.GammaProduct
