import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false

namespace Arche.Developments.TiltedEllipse.Claim2

open Real

/-!
Certificate for the claim `m2` of `dev.lin.spectral.symmetric.tilted-ellipse`, stated in the section
"The longest and the shortest way" for the sine functions.
-/

/-- The space of all combinations of `sin x, sin 2x, ..., sin nx`, as functions on the real line. -/
def V (n : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ f = fun x => sin (k * x)}

/-- The integral of the product from `0` to `π`. -/
noncomputable def ip (f g : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..π, f x * g x

/-- `f` has a first derivative `d` and a continuous second derivative `e`, it is 0 at `0` and at
`π`, and `-e` lies in `V n` again. -/
def Smooth (n : ℕ) (f d e : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt f (d x) x) ∧ (∀ x, HasDerivAt d (e x) x) ∧ Continuous e ∧
    f 0 = 0 ∧ f π = 0 ∧ (fun x => -e x) ∈ V n

/-- The derivatives of `sin kx`. -/
theorem smooth_sin {n k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ n) :
    Smooth n (fun x => sin (k * x)) (fun x => k * cos (k * x))
      (fun x => -((k : ℝ) ^ 2 * sin (k * x))) := by
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (k : ℝ) * x) k x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (k : ℝ)
  refine ⟨fun x => ?_, fun x => ?_, by fun_prop, by simp, by simp [sin_nat_mul_pi], ?_⟩
  · exact (hl x).sin.congr_deriv (mul_comm _ _)
  · exact ((hl x).cos.const_mul (k : ℝ)).congr_deriv (by ring)
  · have h := (V n).smul_mem ((k : ℝ) ^ 2) (Submodule.subset_span ⟨k, h1, hn, rfl⟩)
    convert h using 1
    ext x
    simp

/-- Every function of `V n` is smooth in this sense. -/
theorem exists_smooth {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ V n) : ∃ d e, Smooth n f d e := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨k, h1, hn, rfl⟩ := h
    exact ⟨_, _, smooth_sin h1 hn⟩
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, fun x => hasDerivAt_const x 0, fun x => hasDerivAt_const x 0,
      continuous_const, rfl, rfl, ?_⟩
    simp only [neg_zero]
    exact (V n).zero_mem
  | add f g _ _ hf hg =>
    obtain ⟨d, e, h1, h2, h3, h4, h5, h6⟩ := hf
    obtain ⟨d', e', h1', h2', h3', h4', h5', h6'⟩ := hg
    refine ⟨fun x => d x + d' x, fun x => e x + e' x, fun x => (h1 x).add (h1' x),
      fun x => (h2 x).add (h2' x), h3.add h3', by simp [h4, h4'], by simp [h5, h5'], ?_⟩
    convert (V n).add_mem h6 h6' using 1
    ext x
    simp only [Pi.add_apply]
    ring
  | smul c f _ hf =>
    obtain ⟨d, e, h1, h2, h3, h4, h5, h6⟩ := hf
    refine ⟨fun x => c * d x, fun x => c * e x, fun x => (h1 x).const_mul c,
      fun x => (h2 x).const_mul c, h3.const_mul c, by simp [h4], by simp [h5], ?_⟩
    convert (V n).smul_mem c h6 using 1
    ext x
    simp

/-- The second derivative is the one that `deriv` gives. -/
theorem Smooth.deriv_deriv {n : ℕ} {f d e : ℝ → ℝ} (h : Smooth n f d e) :
    deriv (deriv f) = e := by
  have h1 : deriv f = d := funext fun x => (h.1 x).deriv
  rw [h1]
  exact funext fun x => (h.2.1 x).deriv

/-- The operator `f ↦ -f''` on `V n`. -/
noncomputable def T (n : ℕ) : V n →ₗ[ℝ] V n where
  toFun f := ⟨fun x => -deriv (deriv f) x, by
    obtain ⟨d, e, h⟩ := exists_smooth f.2
    rw [h.deriv_deriv]
    exact h.2.2.2.2.2⟩
  map_add' f g := by
    obtain ⟨d, e, h⟩ := exists_smooth f.2
    obtain ⟨d', e', h'⟩ := exists_smooth g.2
    ext x
    have h1 : deriv ((f + g : V n) : ℝ → ℝ) = fun x => d x + d' x :=
      funext fun x => ((h.1 x).add (h'.1 x)).deriv
    have h2 : deriv (deriv ((f + g : V n) : ℝ → ℝ)) x = e x + e' x := by
      rw [h1]; exact ((h.2.1 x).add (h'.2.1 x)).deriv
    change -deriv (deriv ((f + g : V n) : ℝ → ℝ)) x
      = -deriv (deriv (f : ℝ → ℝ)) x + -deriv (deriv (g : ℝ → ℝ)) x
    rw [h2, h.deriv_deriv, h'.deriv_deriv]
    ring
  map_smul' c f := by
    obtain ⟨d, e, h⟩ := exists_smooth f.2
    ext x
    have h1 : deriv ((c • f : V n) : ℝ → ℝ) = fun x => c * d x :=
      funext fun x => ((h.1 x).const_mul c).deriv
    have h2 : deriv (deriv ((c • f : V n) : ℝ → ℝ)) x = c * e x := by
      rw [h1]; exact ((h.2.1 x).const_mul c).deriv
    change -deriv (deriv ((c • f : V n) : ℝ → ℝ)) x = c * -deriv (deriv (f : ℝ → ℝ)) x
    rw [h2, h.deriv_deriv]
    ring

/-- Integration by parts, once: `⟨-f'', g⟩` is the integral of `f' g'`. -/
theorem parts {n m : ℕ} {f d e g d' e' : ℝ → ℝ} (hf : Smooth n f d e) (hg : Smooth m g d' e') :
    ∫ x in (0 : ℝ)..π, -e x * g x = ∫ x in (0 : ℝ)..π, d x * d' x := by
  have hd : Continuous d := continuous_iff_continuousAt.2 fun x => (hf.2.1 x).continuousAt
  have hd' : Continuous d' := continuous_iff_continuousAt.2 fun x => (hg.2.1 x).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
    (fun x _ => hf.2.1 x) (fun x _ => hg.1 x) (hf.2.2.1.intervalIntegrable _ _)
    (hd'.intervalIntegrable _ _)
  rw [hg.2.2.2.1, hg.2.2.2.2.1] at h
  rw [h]
  simp [intervalIntegral.integral_neg]

/-- `f ↦ -f''` is self-adjoint. -/
theorem selfAdjoint {n : ℕ} (f g : V n) : ip (T n f) g = ip f (T n g) := by
  obtain ⟨d, e, h⟩ := exists_smooth f.2
  obtain ⟨d', e', h'⟩ := exists_smooth g.2
  change ∫ x in (0 : ℝ)..π, -deriv (deriv (f : ℝ → ℝ)) x * (g : ℝ → ℝ) x
    = ∫ x in (0 : ℝ)..π, (f : ℝ → ℝ) x * -deriv (deriv (g : ℝ → ℝ)) x
  rw [h.deriv_deriv, h'.deriv_deriv, parts h h']
  simp only [mul_comm ((f : ℝ → ℝ) _)]
  rw [parts h' h]
  simp only [mul_comm]

/-- `sin kx` as an element of `V n`, for `1 ≤ k ≤ n`. -/
noncomputable def s {n k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ n) : V n :=
  ⟨fun x => sin (k * x), Submodule.subset_span ⟨k, h1, hn, rfl⟩⟩

/-- `T sin kx = k² sin kx`. -/
theorem T_s {n k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ n) : T n (s h1 hn) = ((k : ℝ) ^ 2) • s h1 hn := by
  ext x
  change -deriv (deriv fun x => sin (k * x)) x = (k : ℝ) ^ 2 * sin (k * x)
  rw [(smooth_sin h1 hn).deriv_deriv]
  ring

/-- `sin kx` is not the function 0. -/
theorem s_ne_zero {n k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ n) : s h1 hn ≠ 0 := by
  intro h
  have h2 : sin (k * (π / 2 / k)) = 0 := congrFun (congrArg Subtype.val h) (π / 2 / k)
  have hk : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  rw [mul_div_cancel₀ _ hk, sin_pi_div_two] at h2
  exact one_ne_zero h2

/-- A constant factor in the first place comes out of the integral of the product. -/
theorem ip_smul_left (c : ℝ) (f g : ℝ → ℝ) : ip (c • f) g = c * ip f g := by
  simp [ip, mul_assoc]

/-- A constant factor in the second place comes out of the integral of the product. -/
theorem ip_smul_right (c : ℝ) (f g : ℝ → ℝ) : ip f (c • g) = c * ip f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact intervalIntegral.integral_const_mul _ _

/-- The claim `m2`. -/
theorem certificate :
    (∀ n : ℕ,
      -- `T n` maps `V n` into itself (this is its type) and it is `f ↦ -f''`
      (∀ (f : V n) (x : ℝ), (T n f : ℝ → ℝ) x = -deriv (deriv (f : ℝ → ℝ)) x) ∧
      -- `deriv` is a true derivative here: each function of `V n` has two derivatives everywhere
      (∀ f : V n, Differentiable ℝ (f : ℝ → ℝ) ∧ Differentiable ℝ (deriv (f : ℝ → ℝ))) ∧
      -- `T n` is self-adjoint for the integral of the product
      (∀ f g : V n, ip (T n f) g = ip f (T n g)) ∧
      -- `sin kx` is an eigenvector with the eigenvalue `k²`
      (∀ (k : ℕ) (h1 : 1 ≤ k) (hn : k ≤ n),
        Module.End.HasEigenvector (T n) ((k : ℝ) ^ 2) (s h1 hn))) ∧
    -- different sine functions are perpendicular
    (∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k → ∫ x in (0 : ℝ)..π, sin (j * x) * sin (k * x) = 0) := by
  refine ⟨fun n => ⟨fun _ _ => rfl, fun f => ?_, selfAdjoint, fun k h1 hn =>
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (T_s h1 hn),
      s_ne_zero h1 hn⟩⟩, fun j k hj hk hjk => ?_⟩
  · obtain ⟨d, e, h⟩ := exists_smooth f.2
    have h1 : deriv (f : ℝ → ℝ) = d := funext fun x => (h.1 x).deriv
    exact ⟨fun x => (h.1 x).differentiableAt, h1 ▸ fun x => (h.2.1 x).differentiableAt⟩
  · have h := selfAdjoint (s hj (le_max_left j k)) (s hk (le_max_right j k))
    rw [T_s, T_s] at h
    change ip ((j : ℝ) ^ 2 • fun x => sin (j * x)) (fun x => sin (k * x))
      = ip (fun x => sin (j * x)) ((k : ℝ) ^ 2 • fun x => sin (k * x)) at h
    rw [ip_smul_left, ip_smul_right, ← sub_eq_zero, ← sub_mul] at h
    refine (mul_eq_zero.1 h).resolve_left fun h0 => hjk ?_
    have h2 : (j : ℝ) ^ 2 = (k : ℝ) ^ 2 := sub_eq_zero.1 h0
    have h3 : (j : ℝ) = k := by
      rwa [sq_eq_sq₀ (Nat.cast_nonneg j) (Nat.cast_nonneg k)] at h2
    exact_mod_cast h3

end Arche.Developments.TiltedEllipse.Claim2
