import Arche.Lessons.ConvexBodies.Polar
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman

open Set Metric
open scoped RealInnerProductSpace
namespace Arche.Lessons.ConvexBodies.CubePolar
open Polar (V polar)

variable {n : ℕ}

/-- The cube `[-1,1]ⁿ`. -/
def cube (n : ℕ) : Set (V n) := {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

/-- The point `e_i`. -/
noncomputable def e (i : Fin n) : V n := EuclideanSpace.single i 1

/-- The sign `1` or `-1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The points `±e_i`. -/
noncomputable def corner (p : Fin n × Bool) : V n := sgn p.2 • e p.1

/-- The faces `x_i = ±1` of the cube. -/
def face (p : Fin n × Bool) : Set (V n) := {x ∈ cube n | x p.1 = sgn p.2}

/-- The set of all `y` with `∑ |y_i| ≤ 1`. -/
def cross (n : ℕ) : Set (V n) := {y | ∑ i, |y i| ≤ 1}

lemma inner_sum (x y : V n) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma e_apply (i j : Fin n) : e i j = if j = i then 1 else 0 := by simp [e]

lemma corner_apply (p : Fin n × Bool) (j : Fin n) :
    corner p j = if j = p.1 then sgn p.2 else 0 := by simp [corner, e_apply]

lemma inner_corner (x : V n) (p : Fin n × Bool) : ⟪x, corner p⟫ = sgn p.2 * x p.1 := by
  simp [inner_sum, corner_apply, mul_comm]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma sgn_inj {b c : Bool} (h : sgn b = sgn c) : b = c := by
  cases b <;> cases c <;> simp [sgn] at h ⊢ <;> norm_num at h

lemma inner_le (x y : V n) (hx : x ∈ cube n) : ⟪x, y⟫ ≤ ∑ i, |y i| := by
  rw [inner_sum]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (hx i))

/-- The point of the cube with the signs of `y`. -/
noncomputable def signs (y : V n) : V n := WithLp.toLp 2 fun i => if 0 ≤ y i then 1 else -1

lemma signs_apply (y : V n) (i : Fin n) : signs y i = if 0 ≤ y i then 1 else -1 := rfl

lemma signs_mem (y : V n) : signs y ∈ cube n := by
  intro i
  rw [signs_apply]
  split_ifs <;> norm_num

lemma inner_signs (y : V n) : ⟪signs y, y⟫ = ∑ i, |y i| := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [signs_apply]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

lemma polar_cube : polar (cube n) = cross n := by
  ext y
  exact ⟨fun h => (inner_signs y).symm.trans_le (h _ (signs_mem y)), fun h x hx => (inner_le x y hx).trans h⟩

lemma corner_mem (p : Fin n × Bool) : corner p ∈ cross n := by
  simp [cross, corner_apply, apply_ite abs, abs_sgn]

lemma zero_mem_hull (hn : 1 ≤ n) : (0 : V n) ∈ convexHull ℝ (range (corner (n := n))) := by
  have h (b : Bool) := subset_convexHull ℝ _ (mem_range_self (f := corner) ((⟨0, hn⟩ : Fin n), b))
  have := convex_convexHull ℝ _ (h true) (h false) (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  simpa [corner, sgn] using this

lemma cross_eq_hull (hn : 1 ≤ n) : cross n = convexHull ℝ (range (corner (n := n))) := by
  apply Subset.antisymm
  · intro y hy
    let w : Option (Fin n) → ℝ := fun o => o.elim (1 - ∑ i, |y i|) fun i => |y i|
    let z : Option (Fin n) → V n := fun o => o.elim 0 fun i => corner (i, decide (0 ≤ y i))
    have h := (convex_convexHull ℝ (range (corner (n := n)))).sum_mem (t := Finset.univ)
      (w := w) (z := z) (by
        rintro (_ | i) _
        · exact sub_nonneg.mpr hy
        · exact abs_nonneg _) (by simp [w, Fintype.sum_option]) (by
        rintro (_ | i) _
        · exact zero_mem_hull hn
        · exact subset_convexHull ℝ _ (mem_range_self _))
    have e : ∑ o, w o • z o = y := by
      rw [Fintype.sum_option]
      ext j
      simp only [w, z, Option.elim, smul_zero, zero_add, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, corner_apply, smul_eq_mul, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
      by_cases hj : 0 ≤ y j
      · simp [hj, sgn, abs_of_nonneg hj]
      · simp [hj, sgn, abs_of_neg (not_le.mp hj)]
    exact e ▸ h
  · apply convexHull_min (range_subset_iff.mpr corner_mem)
    exact polar_cube (n := n) ▸ Polar.polar_convex

lemma polar_cross : polar (cross n) = cube n := by
  ext x
  constructor
  · intro h i
    have h1 := h _ (corner_mem (i, true))
    have h2 := h _ (corner_mem (i, false))
    rw [real_inner_comm, inner_corner] at h1 h2
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    constructor <;> linarith
  · intro hx y hy
    rw [real_inner_comm]
    exact (inner_le x y hx).trans hy

/-! The corners of the polar set are its extreme points. -/

lemma eq_corner {x : V n} {p : Fin n × Bool} (hx : x ∈ cross n) (h : sgn p.2 * x p.1 = 1) :
    x = corner p := by
  have hp : x p.1 = sgn p.2 := by
    have := congrArg (sgn p.2 * ·) h
    simpa [← mul_assoc, sgn_sq] using this
  have hs : ∑ i ∈ Finset.univ.erase p.1, |x i| ≤ 0 := by
    have := Finset.add_sum_erase Finset.univ (fun i => |x i|) (Finset.mem_univ p.1)
    simp only [hp, abs_sgn] at this
    have hx' : ∑ i, |x i| ≤ 1 := hx
    linarith
  ext j
  rw [corner_apply]
  split_ifs with hj
  · rw [hj, hp]
  · exact abs_nonpos_iff.mp ((Finset.single_le_sum (f := fun i => |x i|)
      (fun i _ => abs_nonneg _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans hs)

lemma corner_bound {x : V n} (hx : x ∈ cross n) (p : Fin n × Bool) : sgn p.2 * x p.1 ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sgn, one_mul]
  exact (Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ p.1)).trans hx

lemma extreme (hn : 1 ≤ n) : (cross n).extremePoints ℝ = range corner := by
  apply Subset.antisymm
  · rw [cross_eq_hull hn]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨p, rfl⟩
    refine mem_extremePoints.mpr ⟨corner_mem p, ?_⟩
    rintro x hx y hy ⟨a, b, ha, hb, hab, h⟩
    have bx := corner_bound hx p
    have hby := corner_bound hy p
    have hh : a * (sgn p.2 * x p.1) + b * (sgn p.2 * y p.1) = 1 := by
      have := congrArg (fun v : V n => sgn p.2 * v p.1) h
      simp only [corner_apply, ite_true, sgn_sq, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at this
      linarith
    exact ⟨eq_corner hx (by nlinarith), eq_corner hy (by nlinarith)⟩

lemma corner_injective : Function.Injective (corner (n := n)) := by
  intro p q h
  have h1 := congrArg (fun v : V n => v p.1) h
  simp only [corner_apply, ite_true] at h1
  split_ifs at h1 with hpq
  · exact Prod.ext hpq (sgn_inj h1)
  · have := abs_sgn p.2
    rw [h1, abs_zero] at this
    norm_num at this

lemma corner_mem_face (p : Fin n × Bool) : corner p ∈ face p := by
  refine ⟨fun i => abs_le.mp ?_, by simp [corner_apply]⟩
  rw [corner_apply]
  split_ifs <;> simp [abs_sgn]

lemma face_injective : Function.Injective (face (n := n)) := by
  intro p q h
  have h1 := (h ▸ corner_mem_face p : corner p ∈ face q).2
  rw [corner_apply] at h1
  split_ifs at h1 with hpq
  · exact Prod.ext hpq.symm (sgn_inj h1)
  · have := abs_sgn q.2
    rw [← h1, abs_zero] at this
    norm_num at this

lemma count {α : Type*} {f : Fin n × Bool → α} (hf : Function.Injective f) :
    (range f).ncard = 2 * n := by
  rw [← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card]
  simp [mul_comm]

lemma edge {p q : Fin n × Bool} (h1 : corner p ≠ corner q) (h2 : corner p ≠ -corner q) :
    dist (corner p) (corner q) = √2 := by
  have hpq : p.1 ≠ q.1 := by
    intro h
    obtain ⟨i, b⟩ := p
    obtain ⟨j, c⟩ := q
    obtain rfl : i = j := h
    cases b <;> cases c <;> simp [corner, sgn] at h1 h2
  have nm (p : Fin n × Bool) : ‖corner p‖ = 1 := by
    rw [corner, norm_smul, Real.norm_eq_abs, abs_sgn, e]
    simp
  rw [dist_eq_norm, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq,
    norm_sub_sq_real, nm, nm, inner_corner, corner_apply, ite_eq_right hpq.symm]
  norm_num

/-- geo.convex-bodies.eg-cube. All claims of the example. -/
theorem cube_polar (n : ℕ) :
    (∀ y : V n, IsGreatest ((fun x : V n => ⟪x, y⟫) '' cube n) (∑ i, |y i|) ∧
      ∀ x : V n, (∀ i, x i = if 0 ≤ y i then 1 else -1) → x ∈ cube n ∧ ⟪x, y⟫ = ∑ i, |y i|) ∧
    polar (cube n) = {y : V n | ∑ i, |y i| ≤ 1} ∧
    polar (polar (cube n)) = cube n ∧
    -- the points `±e_i` and the faces `x_i = ±1`
    (1 ≤ n → polar (cube n) = convexHull ℝ (range (corner (n := n))) ∧
      (polar (cube n)).extremePoints ℝ = range (corner (n := n))) ∧
    (range (corner (n := n))).ncard = 2 * n ∧ (range (face (n := n))).ncard = 2 * n ∧
    -- two corners that are not opposite have the distance `√2`
    (∀ v ∈ range (corner (n := n)), ∀ w ∈ range (corner (n := n)), v ≠ w → v ≠ -w →
      dist v w = √2) := by
  refine ⟨fun y => ⟨⟨⟨_, signs_mem y, inner_signs y⟩, ?_⟩, ?_⟩, polar_cube, ?_, fun hn => ?_,
    count corner_injective, count face_injective, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact inner_le x y hx
  · intro x hx
    obtain rfl : x = signs y := by
      ext i
      exact hx i
    exact ⟨signs_mem y, inner_signs y⟩
  · rw [polar_cube, polar_cross]
  · rw [polar_cube]
    exact ⟨cross_eq_hull hn, extreme hn⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h1 h2
    exact edge h1 h2

end Arche.Lessons.ConvexBodies.CubePolar
