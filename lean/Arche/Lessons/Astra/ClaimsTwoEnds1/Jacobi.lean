import Mathlib

open Set MeasureTheory Filter
open scoped Topology NNReal Interval

noncomputable section
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi
set_option autoImplicit false

abbrev I := Icc (0:ℝ) 1

structure Rope (p w : ℝ → ℝ) : Prop where
  cp : ContinuousOn p I
  cw : ContinuousOn w I
  pp : ∀ x ∈ I, 0 < p x
  pw : ∀ x ∈ I, 0 < w x

def mass (w f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, w x * f x * g x

def energy (p f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, p x * deriv f x * deriv g x

/-- All Lipschitz shapes, including continuous piecewise C¹ shapes. -/
structure Shape (f : ℝ → ℝ) : Prop where
  left : f 0 = 0
  right : f 1 = 0
  lip : ∃ K : ℝ≥0, LipschitzOnWith K f I

structure Mode (p w : ℝ → ℝ) (L : ℝ) (u du : ℝ → ℝ) : Prop where
  left : u 0 = 0
  right : u 1 = 0
  diff : ∀ x ∈ I, HasDerivWithinAt u (du x) I x
  ode : ∀ x ∈ I, HasDerivWithinAt (fun t => p t * du t) (-L * w x * u x) I x

/-- Index zero denotes the first tone. For the bounds it suffices to cover
the interior zero set by at most n positions. -/
structure Tones (p w : ℝ → ℝ) (L : ℕ → ℝ) (u du : ℕ → ℝ → ℝ) : Prop where
  mode : ∀ n, Mode p w (L n) (u n) (du n)
  norm : ∀ n, mass w (u n) (u n) = 1
  pos : ∀ n, 0 < L n
  strict : StrictMono L
  zeros : ∀ n, ∃ z : Fin n → ℝ, ∀ x ∈ Ioo (0:ℝ) 1, u n x = 0 ↔ ∃ k, z k = x

def mix (u : ℕ → ℝ → ℝ) {n : ℕ} (a : Fin n → ℝ) : ℝ → ℝ :=
  fun x => ∑ i : Fin n, a i * u i x

def residual (w : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  f - mix u (fun i : Fin n => mass w f (u i))

variable {p w u du f g : ℝ → ℝ} {L : ℝ}

lemma unit : uIcc (0:ℝ) 1 = I := uIcc_of_le zero_le_one

lemma Shape.cont (h : Shape f) : ContinuousOn f I := h.lip.choose_spec.continuousOn

lemma Shape.ac (h : Shape f) : AbsolutelyContinuousOnInterval f 0 1 :=
  (show LipschitzOnWith _ f (uIcc 0 1) by rw [unit]; exact h.lip.choose_spec).absolutelyContinuousOnInterval

lemma Mode.cont (h : Mode p w L u du) : ContinuousOn u I :=
  fun x hx => (h.diff x hx).continuousWithinAt

lemma Mode.flux (h : Mode p w L u du) : ContinuousOn (fun t => p t * du t) I :=
  fun x hx => (h.ode x hx).continuousWithinAt

lemma Mode.slope (h : Mode p w L u du) (r : Rope p w) : ContinuousOn du I :=
  (h.flux.div r.cp (fun x hx => (r.pp x hx).ne')).congr fun x hx =>
    (mul_div_cancel_left₀ (du x) (r.pp x hx).ne').symm

lemma smooth_of_slope (d : ∀ x ∈ I, HasDerivWithinAt f (g x) I x)
    (c : ContinuousOn g I) : ContDiffOn ℝ 1 f I := by
  have H : ContDiffOn ℝ (0+1 : ℕ) f I := by
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun x hx => (d x hx).differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (c.congr fun x hx =>
      (d x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx))
  simpa using H

lemma Mode.shape (h : Mode p w L u du) (r : Rope p w) : Shape u :=
  ⟨h.left, h.right, (smooth_of_slope h.diff (h.slope r)).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc⟩

lemma Mode.flux_ac (h : Mode p w L u du) (r : Rope p w) :
    AbsolutelyContinuousOnInterval (fun t => p t * du t) 0 1 := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [unit]
  exact smooth_of_slope h.ode ((continuousOn_const.mul r.cw).mul h.cont)

#check LipschitzOnWith.of_dist_le_mul
#check LipschitzOnWith.dist_le_mul
#check LipschitzOnWith.add
#check LipschitzOnWith.const_smul
#check LipschitzOnWith.smul
#check LipschitzOnWith.union
#check intervalIntegral.integral_mono_ae
#check intervalIntegral.integral_mono_ae_restrict
#check intervalIntegral.tendsto_integral_filter_of_dominated_convergence
#check IntervalIntegrable.mono_fun
#check intervalIntegrable_iff_integrableOn_Icc_of_le
#check intervalIntegral.integral_congr_ae
#check intervalIntegral.integral_congr_uIoo
#check intervalIntegral.integral_nonneg
#check AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul
#check LipschitzWith.of_dist_le_mul
#check Real.dist_eq
#check dist_abs_abs_le_dist
#check Finset.lipschitzOnWith_sum
#check Set.OrdConnected.uIcc_subset

