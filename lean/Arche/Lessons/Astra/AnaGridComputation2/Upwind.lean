import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation2.Upwind

open Set Real
noncomputable section

def S (r h : ℝ) (v : ℝ → ℝ) (x : ℝ) := (1-r)*v x + r*v (x-h)

variable {r h c k M : ℝ} {f : ℝ → ℝ}

/-- Step 1. Both weights are nonnegative and their sum is one. -/
lemma average (hr : 0 ≤ r) (hr' : r ≤ 1) (v : ℝ → ℝ) (m b : ℝ)
    (hv : ∀ x, m ≤ v x ∧ v x ≤ b) (x : ℝ) : m ≤ S r h v x ∧ S r h v x ≤ b := by
  have a := sub_nonneg.mpr hr'
  unfold S
  constructor
  · linarith [mul_le_mul_of_nonneg_left (hv x).1 a, mul_le_mul_of_nonneg_left (hv (x-h)).1 hr]
  · linarith [mul_le_mul_of_nonneg_left (hv x).2 a, mul_le_mul_of_nonneg_left (hv (x-h)).2 hr]

lemma remainder (hf : Differentiable ℝ f) (hd : Differentiable ℝ (deriv f))
    (hb : ∀ y, |deriv (deriv f) y| ≤ M) (y x : ℝ) :
    |f x - (f y + (x-y)*deriv f y)| ≤ M/2 * (x-y)^2 := by
  by_cases e : y = x
  · simp [e]
  have hu := uniqueDiffOn_uIcc e
  have eq : EqOn (iteratedDerivWithin 1 f (uIcc y x)) (deriv f) (uIcc y x) := by
    intro z hz
    rw [iteratedDerivWithin_one, (hf z).derivWithin (hu z hz)]
  have h1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr ⟨hf,hd.continuous⟩
  have h2 : DifferentiableOn ℝ (iteratedDerivWithin 1 f (uIcc y x)) (uIoo y x) :=
    hd.differentiableOn.congr (eq.mono Ioo_subset_Icc_self)
  obtain ⟨z,hz,hz'⟩ := taylor_mean_remainder_lagrange e h1.contDiffOn h2
  have hzi : z ∈ uIcc y x := Ioo_subset_Icc_self hz
  rw [iteratedDerivWithin_succ, derivWithin_congr eq (eq hzi),
    (hd z).derivWithin (hu z hzi)] at hz'
  change f x - taylorWithinEval f (0+1) (uIcc y x) y x = _ at hz'
  rw [taylorWithinEval_succ] at hz'
  norm_num [smul_eq_mul, Nat.factorial, (hf y).derivWithin (hu y left_mem_uIcc)] at hz'
  rw [hz', abs_div, abs_mul, abs_of_nonneg (sq_nonneg (x-y)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right (hb z) (sq_nonneg (x-y))]

/-- Step 2. At the interpolated point the two linear Taylor terms cancel. -/
lemma chord (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hb : ∀ y, |deriv (deriv f) y| ≤ M) (x : ℝ) :
    |S r h f x - f (x-r*h)| ≤ M/2*r*(1-r)*h^2 := by
  let y := x-r*h
  let R (t : ℝ) := f t - (f y + (t-y)*deriv f y)
  have he : S r h f x - f (x-r*h) = (1-r)*R x + r*R (x-h) := by
    unfold S R y
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have a := sub_nonneg.mpr hr'
  rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg hr]
  unfold R
  apply (add_le_add (mul_le_mul_of_nonneg_left (remainder hf hd hb y x) a)
    (mul_le_mul_of_nonneg_left (remainder hf hd hb y (x-h)) hr)).trans
  unfold y
  exact le_of_eq (by ring)

/-- Step 3. The old error is averaged, then the new chord error is added. -/
lemma many (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hb : ∀ y, |deriv (deriv f) y| ≤ M) (n : ℕ) (x : ℝ) :
    |(S r h)^[n] f x - f (x-n*r*h)| ≤ n * (M/2*r*(1-r)*h^2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let e := M/2*r*(1-r)*h^2
    let err (t : ℝ) := (S r h)^[n] f t - f (t-n*r*h)
    let y := x-n*r*h
    have old : |S r h err x| ≤ n*e := abs_le.mpr
      (average hr hr' err (-(n*e)) (n*e) (fun t => abs_le.mp (ih t)) x)
    rw [Function.iterate_succ_apply', Nat.cast_succ,
      show x - ((n:ℝ)+1)*r*h = y-r*h by unfold y; ring]
    have eq : S r h ((S r h)^[n] f) x - f (y-r*h) =
        S r h err x + (S r h f y - f (y-r*h)) := by
      simp only [S, err, y, show x-h-n*r*h = x-n*r*h-h by ring]
      ring
    rw [eq]
    exact (abs_add_le _ _).trans ((add_le_add old (chord hr hr' hf hd hb y)).trans
      (by unfold e; exact le_of_eq (by ring)))

def mode (h x : ℝ) := cos (π*x/h)

/-- Step 4. A single alternating mode detects the unstable ratios. -/
lemma outside (hh : 0 < h) (hr : r < 0 ∨ 1 < r) :
    1 < |1-2*r| ∧ ∀ (n : ℕ) (x : ℝ), (S r h)^[n] (mode h) x = (1-2*r)^n * mode h x := by
  constructor
  · rcases hr with a|a
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have flip (x : ℝ) : mode h (x-h) = -mode h x := by
    rw [mode, mode, show π*(x-h)/h = π*x/h-π by field_simp, cos_sub_pi]
  intro n x
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', S, ih, ih, flip, pow_succ]
    ring

/-- The upwind rule, with no continuity assumption on the second derivative. -/
theorem certificate (c h k r : ℝ) (hh : 0 < h) (_hk : 0 < k) (ratio : r = c*k/h) :
    (0 ≤ r → r ≤ 1 → ∀ (v : ℝ → ℝ) (m b : ℝ), (∀ x, m ≤ v x ∧ v x ≤ b) →
      ∀ x, m ≤ S r h v x ∧ S r h v x ≤ b) ∧
    (r = 1 → ∀ (v : ℝ → ℝ) (x : ℝ), S r h v x = v (x-c*k)) ∧
    (0 ≤ r → r ≤ 1 → ∀ (f : ℝ → ℝ) (M : ℝ), Differentiable ℝ f →
      Differentiable ℝ (deriv f) → (∀ y, |deriv (deriv f) y| ≤ M) →
      ∀ (n : ℕ) (x : ℝ), |(S r h)^[n] f x - f (x-c*(n*k))| ≤ M/2*(1-r)*h*(c*(n*k))) ∧
    (r < 0 ∨ 1 < r → 1 < |1-2*r| ∧
      ∀ (n : ℕ) (x : ℝ), (S r h)^[n] (mode h) x = (1-2*r)^n * mode h x) := by
  have move : r*h = c*k := (eq_div_iff hh.ne').mp ratio
  refine ⟨fun a b => average a b, ?_, ?_, outside hh⟩
  · intro e v x
    rw [← move, e, S]
    ring_nf
  · intro a b f M hf hd hb n x
    rw [show c*(n*k) = n*r*h by linear_combination -(n:ℝ)*move]
    exact (many a b hf hd hb n x).trans (le_of_eq (by ring))

end
end Arche.Lessons.Astra.AnaGridComputation2.Upwind
