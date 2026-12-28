import Arche.Lessons.ComplexAnalysis.Goursat
import Arche.Lessons.Triangles.TriangleArea
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

/-!
Certificate for `ana.plane.loop-area.proof`.

The closed path is the one of the certificate of Goursat's theorem: `Tri.J f` is the sum of the
integrals `seg f p q`, `seg f q r`, `seg f r p` over the three segments, each run through as
`u + t (v - u)` with `0 ≤ t ≤ 1`. The area of a triangle is the Lebesgue measure of its convex hull.
-/

namespace Arche.Lessons.Next.CxPlane.LoopArea

open Complex ComplexConjugate MeasureTheory
open Arche.Lessons.ComplexAnalysis.Primitive Arche.Lessons.ComplexAnalysis.Goursat

/-- The number `S` of the statement. -/
noncomputable def S (p q r : ℂ) : ℝ := 1 / 2 * (conj (q - p) * (r - p)).im

/-- The integral over the closed path from `p` to `q`, to `r` and back to `p`. -/
noncomputable def loop (f : ℂ → ℂ) (p q r : ℂ) : ℂ := (⟨p, q, r⟩ : Tri).J f

/-- The area of the triangle with the vertices `p`, `q`, `r`. -/
noncomputable def area (p q r : ℂ) : ℝ := (volume (convexHull ℝ {p, q, r})).toReal

/-- `p`, `q`, `r` are in counterclockwise order: the direction from `p` to `r` arises from the
direction from `p` to `q` by a turn to the left by an angle strictly between `0` and `π`. -/
def Counterclockwise (p q r : ℂ) : Prop :=
  p ≠ q ∧ 0 < arg ((r - p) / (q - p)) ∧ arg ((r - p) / (q - p)) < Real.pi

/-- `p`, `q`, `r` are in clockwise order: the turn is to the right. -/
def Clockwise (p q r : ℂ) : Prop :=
  p ≠ q ∧ arg ((r - p) / (q - p)) < 0

/-- Step 1: the integral of `c + a z` over a segment is the difference of `c z + a z² / 2`. -/
theorem seg_affine (a c u v : ℂ) :
    seg (fun z => c + a * z) u v = (c * v + a / 2 * v ^ 2) - (c * u + a / 2 * u ^ 2) := by
  have h : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (c + a * u) * (t : ℂ) + a * (v - u) / 2 * (t : ℂ) ^ 2)
      (c + a * AffineMap.lineMap u v t) t := by
    intro t
    have h₁ := ((hasDerivAt_id' (t : ℂ)).const_mul (c + a * u)).add
      (((hasDerivAt_id' (t : ℂ)).pow 2).const_mul (a * (v - u) / 2))
    convert h₁.comp_ofReal using 1
    simp only [AffineMap.lineMap_apply_module, real_smul]
    push_cast
    ring
  rw [seg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by
      simp only [AffineMap.lineMap_apply_module, real_smul]; fun_prop) _ _)]
  push_cast
  ring

/-- Step 2: the integral of the conjugate over a segment. -/
theorem seg_conj (u v : ℂ) :
    seg (fun z => conj z) u v = 1 / 2 * (v - u) * (conj u + conj v) := by
  have e : ∀ t : ℝ, conj (AffineMap.lineMap u v t : ℂ) =
      conj u + (conj v - conj u) * AffineMap.lineMap (0 : ℂ) 1 t := by
    intro t
    simp only [AffineMap.lineMap_apply_module, real_smul, map_add, map_mul, conj_ofReal]
    push_cast
    ring
  have h := seg_affine (conj v - conj u) (conj u) 0 1
  unfold seg at h ⊢
  simp_rw [e]
  rw [sub_zero, mul_one] at h
  rw [h]
  ring

/-- The integral over a segment is linear for functions of this form. -/
theorem seg_split (a b c u v : ℂ) :
    seg (fun z => c + a * z + b * conj z) u v =
      seg (fun z => c + a * z) u v + b * seg (fun z => conj z) u v := by
  have h₁ : Continuous fun t : ℝ => c + a * AffineMap.lineMap u v t := by
    simp only [AffineMap.lineMap_apply_module, real_smul]; fun_prop
  have h₂ : Continuous fun t : ℝ => b * conj (AffineMap.lineMap u v t : ℂ) := by
    simp only [AffineMap.lineMap_apply_module, real_smul]
    exact continuous_const.mul (continuous_conj.comp (by fun_prop))
  unfold seg
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  ring

/-- `S` in coordinates. -/
theorem S_eq (p q r : ℂ) :
    S p q r = 1 / 2 * ((q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)) := by
  simp only [S, mul_im, conj_re, conj_im, sub_re, sub_im]
  ring

/-- The absolute value of `S` is the area. -/
theorem area_eq_abs (p q r : ℂ) : area p q r = |S p q r| := by
  have h := Arche.Lessons.Triangles.TriangleArea.area_eq p q r
  rw [area, ← Arche.Lessons.Triangles.TriangleArea.area, h, S_eq, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [Arche.Lessons.Triangles.Centres.det, sub_re, sub_im]
  ring_nf

/-- The sign of `S` is the sign of the imaginary part of the quotient of the two directions. -/
theorem S_quotient (p q r : ℂ) (h : p ≠ q) :
    S p q r = 1 / 2 * normSq (q - p) * ((r - p) / (q - p)).im := by
  have hn : normSq (q - p) ≠ 0 := normSq_eq_zero.not.2 (sub_ne_zero.2 h.symm)
  rw [S, div_im]
  field_simp
  simp only [mul_im, conj_re, conj_im]
  ring

/-- Counterclockwise order means that `S` is positive. -/
theorem counterclockwise_iff (p q r : ℂ) : Counterclockwise p q r ↔ 0 < S p q r := by
  by_cases h : p = q
  · simp [Counterclockwise, h, S]
  have hn : 0 < 1 / 2 * normSq (q - p) :=
    mul_pos (by norm_num) (normSq_pos.2 (sub_ne_zero.2 (Ne.symm h)))
  rw [S_quotient p q r h, mul_pos_iff_of_pos_left hn]
  constructor
  · rintro ⟨-, h₀, h₁⟩
    have := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
    rw [sin_arg] at this
    exact (div_pos_iff_of_pos_right (norm_pos_iff.2 (by rintro e; simp [e] at h₀))).1 this
  · intro him
    refine ⟨h, lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun e => ?_,
      lt_of_le_of_ne (arg_le_pi _) fun e => ?_⟩
    · exact him.ne' (arg_eq_zero_iff.1 e.symm).2
    · exact him.ne' (arg_eq_pi_iff.1 e).2

/-- Clockwise order means that `S` is negative. -/
theorem clockwise_iff (p q r : ℂ) : Clockwise p q r ↔ S p q r < 0 := by
  by_cases h : p = q
  · simp [Clockwise, h, S]
  have hn : 0 < 1 / 2 * normSq (q - p) :=
    mul_pos (by norm_num) (normSq_pos.2 (sub_ne_zero.2 (Ne.symm h)))
  rw [S_quotient p q r h, Clockwise, arg_neg_iff]
  exact ⟨fun k => mul_neg_of_pos_of_neg hn k.2, fun k => ⟨h, neg_of_mul_neg_right k hn.le⟩⟩

/-- The integral round the triangle, by the three steps of the prose. -/
theorem loop_eq (p q r a b c : ℂ) :
    loop (fun z => c + a * z + b * conj z) p q r = 2 * I * b * S p q r := by
  have key : (q - p) * (conj p + conj q) + (r - q) * (conj q + conj r) +
      (p - r) * (conj r + conj p) = 4 * I * S p q r := by
    rw [S_eq]
    apply Complex.ext <;> simp <;> ring
  simp only [loop, Tri.J, seg_split, seg_affine, seg_conj]
  linear_combination b / 2 * key

/-- `ana.plane.loop-area`: the integral of `c + a z + b z̄` round the triangle is `2 i b S`, where
`S` is the area for counterclockwise order and minus the area for clockwise order. If the order is
neither, the three points lie on a line, and `S` and the area are `0`. -/
theorem loopArea (p q r : ℂ) :
    (Counterclockwise p q r → S p q r = area p q r) ∧
    (Clockwise p q r → S p q r = -area p q r) ∧
    (¬Counterclockwise p q r → ¬Clockwise p q r →
      Collinear ℝ {p, q, r} ∧ S p q r = 0 ∧ area p q r = 0) ∧
    ∀ a b c : ℂ, loop (fun z => c + a * z + b * conj z) p q r = 2 * I * b * S p q r := by
  refine ⟨fun h => ?_, fun h => ?_, fun h₁ h₂ => ?_, loop_eq p q r⟩
  · rw [area_eq_abs, abs_of_pos ((counterclockwise_iff p q r).1 h)]
  · rw [area_eq_abs, abs_of_neg ((clockwise_iff p q r).1 h), neg_neg]
  · rw [counterclockwise_iff, not_lt] at h₁
    rw [clockwise_iff, not_lt] at h₂
    have h₀ : S p q r = 0 := le_antisymm h₁ h₂
    refine ⟨?_, h₀, by rw [area_eq_abs, h₀, abs_zero]⟩
    by_cases h : p = q
    · subst h
      simpa using collinear_pair ℝ p r
    have hd : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have him : ((r - p) / (q - p)).im = 0 := by
      rw [S_quotient p q r h] at h₀
      exact (mul_eq_zero.1 h₀).resolve_left
        (mul_ne_zero (by norm_num) (normSq_eq_zero.not.2 hd))
    refine (collinear_iff_of_mem (p₀ := p) (by simp)).2 ⟨q - p, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, vadd_eq_add]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ((r - p) / (q - p)).re, ?_⟩
    have e : (((r - p) / (q - p)).re : ℂ) = (r - p) / (q - p) := by
      apply Complex.ext <;> simp [him]
    rw [real_smul, e, div_mul_cancel₀ _ hd]
    ring

end Arche.Lessons.Next.CxPlane.LoopArea
