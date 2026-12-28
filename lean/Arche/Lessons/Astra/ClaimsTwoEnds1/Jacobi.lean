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
  have H : ContDiffOn ℝ (0+1) f (Icc 0 1) := by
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


lemma Shape.ae_diff (h : Shape g) : ∀ᵐ x, x ∈ I → DifferentiableAt ℝ g x :=
  by simpa only [unit] using h.ac.ae_differentiableAt

lemma mass_int (r : Rope p w) (hf : Shape f) (hg : Shape g) :
    IntervalIntegrable (fun x => w x * f x * g x) volume 0 1 :=
  ((r.cw.mul hf.cont).mul hg.cont).intervalIntegrable_of_Icc zero_le_one

lemma energy_int (r : Rope p w) (hf : Shape f) (hg : Shape g) :
    IntervalIntegrable (fun x => p x * deriv f x * deriv g x) volume 0 1 := by
  obtain ⟨K,hK⟩ := hg.lip
  refine ((hf.ac.intervalIntegrable_deriv.continuousOn_mul
    (show ContinuousOn p (uIcc 0 1) by rw [unit]; exact r.cp)).mul_const (K:ℝ)).mono_fun ?_ ?_
  · exact ((hf.ac.intervalIntegrable_deriv.continuousOn_mul
      (show ContinuousOn p (uIcc 0 1) by rw [unit]; exact r.cp)).aestronglyMeasurable.mul
      (measurable_deriv g).aestronglyMeasurable)
  · rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖p x * deriv f x * deriv g x‖ ≤ ‖p x * deriv f x * (K:ℝ)‖
    rw [norm_mul, norm_mul (p x * deriv f x) (K:ℝ), Real.norm_of_nonneg K.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitzOn
      (Icc_mem_nhds hx.1 hx.2) hK) (norm_nonneg _)

lemma Mode.green_ac (h : Mode p w L u du) (r : Rope p w)
    (hg : AbsolutelyContinuousOnInterval g 0 1) (g0 : g 0 = 0) (g1 : g 1 = 0) :
    (∫ x in (0:ℝ)..1, p x * du x * deriv g x) = L * mass w u g := by
  rw [(h.flux_ac r).integral_mul_deriv_eq_deriv_mul hg, g0, g1, mul_zero, mul_zero,
    sub_zero, zero_sub, mass, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt zero_lt_one]
  intro x hx
  dsimp
  rw [((h.ode x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
  ring

lemma Mode.green (h : Mode p w L u du) (r : Rope p w) (hg : Shape g) :
    energy p u g = L * mass w u g := by
  rw [← h.green_ac r hg.ac hg.left hg.right]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt zero_lt_one]
  intro x hx
  dsimp
  rw [((h.diff x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]

def signed (u g : ℝ → ℝ) (x : ℝ) := if 0 ≤ u x then g x else -g x

lemma sign_ac (cu : ContinuousOn u I) (hg : Shape g)
    (zero : ∀ x ∈ I, u x = 0 → g x = 0) :
    AbsolutelyContinuousOnInterval (signed u g) 0 1 := by
  obtain ⟨K,hK⟩ := hg.lip
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  rw [unit]
  apply LipschitzOnWith.of_dist_le_mul
  suffices ∀ x ∈ I, ∀ y ∈ I, x ≤ y →
      dist (signed u g x) (signed u g y) ≤ K * dist x y by
    intro x hx y hy
    rcases le_total x y with h|h
    · exact this x hx y hy h
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx h
  intro x hx y hy h
  have sub : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  have corner (ex : ∃ t ∈ Icc x y, u t = 0) :
      dist (signed u g x) (signed u g y) ≤ K * dist x y := by
    obtain ⟨t,ht,hu⟩ := ex
    have hz := zero t (sub ht) hu
    have hl := hK.dist_le_mul x hx t (sub ht)
    have hr := hK.dist_le_mul t (sub ht) y hy
    rw [hz] at hl hr
    have norm (s : ℝ) : dist (signed u g s) 0 = dist (g s) 0 := by
      unfold signed
      split <;> simp
    refine (dist_triangle _ 0 _).trans ?_
    rw [norm, dist_comm 0, norm, dist_comm (g y) 0]
    refine (add_le_add hl hr).trans ?_
    rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr ht.2),
      abs_of_nonpos (sub_nonpos.mpr h)]
    exact le_of_eq (by ring)
  by_cases a : 0 ≤ u x
  · by_cases b : 0 ≤ u y
    · simpa [signed,a,b] using hK.dist_le_mul x hx y hy
    · exact corner (intermediate_value_Icc' h (cu.mono sub) ⟨(not_le.mp b).le,a⟩)
  · by_cases b : 0 ≤ u y
    · exact corner (intermediate_value_Icc h (cu.mono sub) ⟨(not_le.mp a).le,b⟩)
    · simpa [signed,a,b] using hK.dist_le_mul x hx y hy


#check intervalIntegral.tendsto_integral_filter_of_dominated_convergence
#check intervalIntegral.integral_mono_ae_restrict
#check LipschitzWith.comp_absolutelyContinuousOnInterval
#check intervalIntegral.integral_congr_ae
#check inv_sub_inv₀
#check abs_abs_sub_abs_le_abs_sub
#check EventuallyEq.deriv_eq
#check AbsolutelyContinuousOnInterval.mul
#check HasDerivAt.congr_of_eventuallyEq
#check intervalIntegral.integral_nonneg
#check LipschitzOnWith.const_smul
#check LinearMap.injective_iff_surjective

