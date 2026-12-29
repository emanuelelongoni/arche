import Mathlib
import Arche.Lessons.First.W5Near.NormMetric

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)

/-!
Use ℂ as the real coordinate plane. Its usual norm is used for directions and topology.
All polygon lengths use the arbitrary real norm N from ana.near.norm.
-/

def ball (N : ℂ → ℝ) := {x | N x ≤ 1}
def sphere (N : ℂ → ℝ) := {x | N x = 1}

/-- The vector at angle t in the ordinary Euclidean plane. -/
def dir (t : ℝ) : ℂ := circleMap 0 1 t

def Ray (t : ℝ) (x : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ x = r • dir t

/-- A turn in positive angular order. The last entry is the return to
the first ray. Repetitions and arbitrary starting directions are allowed. -/
structure Turn (n : ℕ) (t : ℕ → ℝ) : Prop where
  mono : MonotoneOn t (Iic n)
  last : t n = t 0 + 2*π

/-- The unique point of N-length one on the ray at angle t. -/
def unit (N : ℂ → ℝ) (t : ℝ) : ℂ := (N (dir t))⁻¹ • dir t

def travel (N : ℂ → ℝ) (n : ℕ) (p : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range n, N (p (i+1) - p i)

def lengths (N : ℂ → ℝ) : Set ℝ :=
  {L | ∃ (n : ℕ) (t : ℕ → ℝ), Turn n t ∧ travel N n (unit N ∘ t) = L}

def circumference (N : ℂ → ℝ) := sSup (lengths N)

def hull (n : ℕ) (p : ℕ → ℂ) := convexHull ℝ (p '' Iic n)

/-- An angular traversal of a polygon about the origin. Intermediate points
on a side are permitted. The polygon itself is the convex hull of its vertices. -/
structure Polygon (n : ℕ) (t : ℕ → ℝ) (p : ℕ → ℂ) : Prop extends Turn n t where
  ray : ∀ i ≤ n, Ray (t i) (p i)
  closed : p n = p 0
  inside : (0:ℂ) ∈ interior (hull n p)
  boundary : ∀ i ≤ n, p i ∉ interior (hull n p)

/-- A full boundary in polar coordinates, without any smoothness assumption. -/
structure Radial (X : ℝ → ℂ) : Prop where
  cont : Continuous X
  period : Function.Periodic X (2*π)
  ray : ∀ t, Ray t (X t)

def det (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

variable {N : ℂ → ℝ} {a b : ℝ} {x y : ℂ}

@[simp] lemma dir_norm (t : ℝ) : ‖dir t‖ = 1 := by simp [dir]
lemma dir_ne (t : ℝ) : dir t ≠ 0 := circleMap_ne_center one_ne_zero
lemma dir_eq (t : ℝ) : dir t = Complex.exp (t * Complex.I) := by
  simp [dir, circleMap]
lemma dir_cont : Continuous dir := continuous_circleMap 0 1
lemma dir_per : Function.Periodic dir (2*π) := periodic_circleMap 0 1

@[simp] lemma dir_pi (t : ℝ) : dir (t+π) = -dir t := by
  rw [dir_eq, dir_eq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

@[simp] lemma dir_zero : dir 0 = 1 := by simp [dir_eq]
@[simp] lemma dir_half : dir (π/2) = Complex.I := by simp [dir, circleMap_pi_div_two]

lemma Ray.ne (h : Ray a x) : x ≠ 0 := by
  obtain ⟨r,p,rfl⟩ := h
  exact smul_ne_zero p.ne' (dir_ne _)

lemma Ray.smul (h : Ray a x) (hb : 0 < b) : Ray a (b • x) := by
  obtain ⟨r,p,rfl⟩ := h
  exact ⟨b*r, mul_pos hb p, (mul_smul ..).symm⟩

lemma Ray.neg (h : Ray a x) : Ray (a+π) (-x) := by
  obtain ⟨r,p,rfl⟩ := h
  exact ⟨r,p,by rw [dir_pi, smul_neg]⟩

lemma ray_arg (h : x ≠ 0) : Ray x.arg x := by
  refine ⟨‖x‖, norm_pos_iff.mpr h, ?_⟩
  rw [dir_eq, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

lemma tri (h : IsNorm ℝ N) (x y z : ℂ) : N (z-x) ≤ N (y-x) + N (z-y) := by
  rw [show z - x = (y-x)+(z-y) by abel]
  exact h.add_le _ _

lemma homogeneous (h : IsNorm ℝ N) {r : ℝ} (p : 0 ≤ r) (x : ℂ) :
    N (r • x) = r * N x := by rw [h.smul, Real.norm_of_nonneg p]

lemma continuous_norm (h : IsNorm ℝ N) : Continuous N := by
  have est (z : ℂ) : N z ≤ (N 1 + N Complex.I) * ‖z‖ := by
    have e : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    have b := h.add_le (z.re • (1:ℂ)) (z.im • Complex.I)
    rw [e, h.smul, h.smul, Real.norm_eq_abs, Real.norm_eq_abs] at b
    nlinarith [mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (h.nonneg 1),
      mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (h.nonneg Complex.I)]
  let K : NNReal := ⟨N 1 + N Complex.I, add_nonneg (h.nonneg _) (h.nonneg _)⟩
  refine LipschitzWith.continuous (K := K) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, dist_eq_norm]
  have u := h.add_le (x-y) y
  have v := h.add_le (y-x) x
  rw [sub_add_cancel] at u
  rw [sub_add_cancel, h.sub_comm y x] at v
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans (est (x-y))

lemma unit_norm (h : IsNorm ℝ N) (t : ℝ) : N (unit N t) = 1 := by
  have p := h.pos (dir_ne t)
  rw [unit, homogeneous h (inv_nonneg.mpr p.le), inv_mul_cancel₀ p.ne']

lemma unit_radial (h : IsNorm ℝ N) : Radial (unit N) where
  cont := (((continuous_norm h).comp dir_cont).inv₀ (fun t => (h.pos (dir_ne t)).ne')).smul dir_cont
  period t := by rw [unit, unit, dir_per t]
  ray t := ⟨_,inv_pos.mpr (h.pos (dir_ne t)),rfl⟩

lemma unit_unique (h : IsNorm ℝ N) (ha : Ray a x) (hx : N x = 1) : unit N a = x := by
  obtain ⟨r,p,rfl⟩ := ha
  rw [homogeneous h p.le] at hx
  rw [unit, (eq_inv_of_mul_eq_one_left hx).symm]

lemma unit_pi (h : IsNorm ℝ N) (t : ℝ) : unit N (t+π) = -unit N t := by
  rw [unit, unit, dir_pi, h.neg, smul_neg]

lemma unit_arg (h : IsNorm ℝ N) (hx : N x = 1) : unit N x.arg = x := by
  apply unit_unique h _ hx
  exact ray_arg (by intro e; rw [e,h.zero] at hx; exact zero_ne_one hx)

lemma sphere_compact (h : IsNorm ℝ N) : IsCompact (sphere N) := by
  have e : sphere N = unit N '' Icc (-π) π := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · exact ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, unit_arg h hz⟩
    · rintro _ ⟨t,_,rfl⟩
      exact unit_norm h t
  rw [e]
  exact isCompact_Icc.image (unit_radial h).cont

lemma ball_convex (h : IsNorm ℝ N) : Convex ℝ (ball N) := by
  intro u hu v hv s t hs ht st
  change N u ≤ 1 at hu
  change N v ≤ 1 at hv
  refine (h.add_le _ _).trans ?_
  rw [homogeneous h hs,homogeneous h ht]
  nlinarith

lemma ball_interior (h : IsNorm ℝ N) : (0:ℂ) ∈ interior (ball N) := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((continuous_norm h).continuousAt.preimage_mem_nhds (Iio_mem_nhds (show N 0 < 1 from ?_))) ?_)
  · rw [h.zero]; exact zero_lt_one
  · intro x hx
    exact (show N x < 1 from hx).le

lemma unit_mem (h : IsNorm ℝ N) (t : ℝ) : unit N t ∈ ball N := (unit_norm h t).le

lemma hull_mem {n i : ℕ} (p : ℕ → ℂ) (hi : i ≤ n) : p i ∈ hull n p :=
  subset_convexHull ℝ _ ⟨i,hi,rfl⟩

lemma hull_compact (n : ℕ) (p : ℕ → ℂ) : IsCompact (hull n p) :=
  ((finite_Iic n).image p).isCompact_convexHull (𝕜 := ℝ)

lemma lin_hull {n : ℕ} {p : ℕ → ℂ} (L : ℂ →ₗ[ℝ] ℝ) {c : ℝ}
    (h : ∀ i ≤ n, L (p i) ≤ c) {z : ℂ} (hz : z ∈ hull n p) : L z ≤ c := by
  refine convexHull_min ?_ (convex_halfSpace_le L.isLinear c) hz
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared
