import Mathlib

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped ContDiff

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.What

abbrev Rule := ℝ → Fin 3 → ℝ

/-- The three weights may change with the mesh size. -/
def step (a : Rule) (h : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  a h 0 * v (x-h) + a h 1 * v x + a h 2 * v (x+h)

/-- If k = λ h, a computation with n steps to time t has h = t / (n λ). -/
def computed (a : Rule) (f : ℝ → ℝ) (x t lam : ℝ) (n : ℕ) :=
  (step a (t / (n * lam)))^[n] f x

lemma unseen (a : Rule) {f : ℝ → ℝ} {d h : ℝ} (hh : 0 ≤ h)
    (hf : ∀ y, d ≤ y → f y = 0) (n : ℕ) (x : ℝ) (hx : d + n*h ≤ x) :
    (step a h)^[n] f x = 0 := by
  induction n generalizing x with
  | zero => exact hf x (by simpa using hx)
  | succ n ih =>
    push_cast at hx
    rw [Function.iterate_succ_apply',step,ih (x-h) (by linarith),ih x (by linarith),
      ih (x+h) (by linarith)]
    ring

lemma bump (x t c lam : ℝ) (ht : 0 < t) (hl : 0 < lam) (hr : c * lam = 3/2) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f (x-c*t) = 1 ∧
      ∀ a : Rule, (∀ n : ℕ, 0 < n → computed a f x t lam n = 0) ∧
        ¬ Tendsto (computed a f x t lam) atTop (𝓝 (f (x-c*t))) := by
  let R := t / lam
  have hp : 0 < R := by unfold R; positivity
  have eq : c*t = 3/2 * R := by
    unfold R
    field_simp
    linarith
  let f : ContDiffBump (x-c*t) := ⟨R/4,R/2,by positivity,by linarith⟩
  have hf : f (x-c*t) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    change 0 ≤ R / 4
    positivity))
  have hz (y : ℝ) (hy : x-R ≤ y) : f y = 0 := by
    apply f.zero_of_le_dist
    rw [Real.dist_eq]
    change R/2 ≤ _
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨f,f.contDiff,f.hasCompactSupport,hf,fun a => ?_⟩
  have zero (n : ℕ) (hn : 0 < n) : computed a f x t lam n = 0 := by
    apply unseen a (by positivity) hz
    rw [show (n:ℝ) * (t / (n * lam)) = R by unfold R; field_simp]
    exact (sub_add_cancel _ _).le
  refine ⟨zero,fun h => ?_⟩
  have h0 : Tendsto (computed a f x t lam) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (zero n hn).symm
  exact zero_ne_one ((tendsto_nhds_unique h0 h).trans hf)

def average : Rule := fun _ _ => 1 / 3

lemma stable {f : ℝ → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) (h : ℝ) (n : ℕ) (x : ℝ) :
    |(step average h)^[n] f x| ≤ B := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    rw [Function.iterate_succ_apply',step]
    unfold average at ih ⊢
    have h1 := abs_le.mp (ih (x-h))
    have h2 := abs_le.mp (ih x)
    have h3 := abs_le.mp (ih (x+h))
    rw [abs_le]
    constructor <;> linarith

/-- Only the third answer is forced. The same bump refutes convergence for
every choice of weights. The averaging rule genuinely uses all three entries,
preserves every constant and never amplifies a uniform bound. The zero rule
even kills arbitrary unbounded input after one step. -/
theorem certificate (x t c lam : ℝ) (ht : 0 < t) (hl : 0 < lam) (hr : c * lam = 3/2) :
    (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f (x-c*t) = 1 ∧
      ∀ a : Rule, (∀ n : ℕ, 0 < n → computed a f x t lam n = 0) ∧
        ¬ Tendsto (computed a f x t lam) atTop (𝓝 (f (x-c*t)))) ∧
    (¬ ∃ a : Rule, ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (computed a f x t lam) atTop (𝓝 (f (x-c*t)))) ∧
    (∀ v h : ℝ, ∀ n : ℕ, ∀ y : ℝ, (step average h)^[n] (fun _ => v) y = v) ∧
    (∀ f : ℝ → ℝ, ∀ B : ℝ, (∀ y, |f y| ≤ B) → ∀ h n y, |(step average h)^[n] f y| ≤ B) ∧
    (∀ f : ℝ → ℝ, ∀ h n y, (step 0 h)^[n+1] f y = 0) := by
  have hb := bump x t c lam ht hl hr
  refine ⟨hb, ?_, ?_, fun _ _ h => stable h, ?_⟩
  · rintro ⟨a,ha⟩
    obtain ⟨f,hf,hc,_,bad⟩ := hb
    exact (bad a).2 (ha f hf hc)
  · intro v h n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply',step,ih,ih,ih]
      unfold average
      ring
  · intro f h n y
    rw [Function.iterate_succ_apply',step]
    simp

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.What
