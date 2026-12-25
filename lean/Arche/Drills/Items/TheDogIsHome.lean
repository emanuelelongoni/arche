import Arche.Lessons.First.G1Between.Polygon
import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TheDogIsHome

/-!
Certificates for the drills of `library/drills/dev.geo.between.hull.the-dog-is-home.yaml`.

The real plane is `ℝ × ℝ`. `segment ℝ P Q` is the set of the points `(1 - t)P + tQ` with
`0 ≤ t ≤ 1`, `Convex ℝ C` says that `C` contains with any two points the segment between them, and
`convexHull ℝ S` is the smallest convex set that contains `S`.
-/

open Set

/-! ### Is every segment inside? -/

/-- Drill `dev.geo.between.hull.the-dog-is-home/which-are-convex`. Options 0, 3 and 4 are convex,
options 1 and 2 are not. Then the reasons: a segment from `(0, 0)` to a point with `y > 0` has only
points with `y > 0` after its beginning; the disc without its centre contains `(-1, 0)` and `(1, 0)`
but not the middle; the set `xy ≥ 0` contains `(-1, 0)` and `(0, 1)` but not the middle; the fourth
set is an intersection of three half-planes; the segment from a point to itself is this point. -/
theorem which_are_convex :
    (Convex ℝ {p : ℝ × ℝ | 0 < p.2 ∨ p = (0, 0)} ∧
      ¬ Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4 ∧ p ≠ (0, 0)} ∧
      ¬ Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 * p.2} ∧
      Convex ℝ {p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ p.1 ≤ p.2} ∧
      Convex ℝ {((2, 5) : ℝ × ℝ)}) ∧
    (∀ Q : ℝ × ℝ, 0 < Q.2 → ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < ((1 - t) • (0, 0) + t • Q).2) ∧
    (((-1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4 ∧ p ≠ (0, 0)} ∧
      ((1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4 ∧ p ≠ (0, 0)} ∧
      (1 / 2 : ℝ) • ((-1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • (1, 0) = (0, 0)) ∧
    (((-1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 ≤ p.1 * p.2} ∧
      ((0, 1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 ≤ p.1 * p.2} ∧
      (1 / 2 : ℝ) • ((-1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • (0, 1) ∉ {p : ℝ × ℝ | 0 ≤ p.1 * p.2}) ∧
    ({p : ℝ × ℝ | (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ p.1 ≤ p.2} =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 ≤ 1} ∩ {p | p.1 ≤ p.2}) ∧
    ∀ P : ℝ × ℝ, segment ℝ P P = {P} := by
  have d1 : ((-1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4 ∧ p ≠ (0, 0)} := by
    refine ⟨by norm_num, by simp⟩
  have d2 : ((1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 4 ∧ p ≠ (0, 0)} := by
    refine ⟨by norm_num, by simp⟩
  have d3 : (1 / 2 : ℝ) • ((-1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • (1, 0) = (0, 0) := by
    ext <;> simp
  have e1 : ((-1, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 ≤ p.1 * p.2} := by simp
  have e2 : ((0, 1) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 ≤ p.1 * p.2} := by simp
  have e3 : (1 / 2 : ℝ) • ((-1, 0) : ℝ × ℝ) + (1 / 2 : ℝ) • (0, 1) ∉
      {p : ℝ × ℝ | 0 ≤ p.1 * p.2} := by
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    norm_num
  refine ⟨⟨?_, fun h => ?_, fun h => ?_, ?_, convex_singleton _⟩, ?_, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩,
    ?_, fun P => segment_same ℝ P⟩
  · rintro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    rcases hp with hp | rfl <;> rcases hq with hq | rfl
    · left
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using hq
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hb hq.le)
    · rcases ha.eq_or_lt with rfl | ha
      · right; simp
      · left; simpa using mul_pos ha hp
    · rcases hb.eq_or_lt with rfl | hb
      · right; simp
      · left; simpa using mul_pos hb hq
    · right; simp
  · have := h d1 d2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [d3] at this
    exact this.2 rfl
  · exact e3 (h e1 e2 (by norm_num) (by norm_num) (by norm_num))
  · rintro p ⟨⟨p0, p1⟩, p2⟩ q ⟨⟨q0, q1⟩, q2⟩ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left p1 ha
    have h2 := mul_le_mul_of_nonneg_left q1 hb
    have h3 := mul_le_mul_of_nonneg_left p2 ha
    have h4 := mul_le_mul_of_nonneg_left q2 hb
    exact ⟨⟨add_nonneg (mul_nonneg ha p0) (mul_nonneg hb q0), by linarith⟩, by linarith⟩
  · intro Q hQ t ht _
    simpa using mul_pos ht hQ
  · ext p; simp [and_assoc]

/-- Two segments `[A, B]` and `[C, D]` that cross in an inner point `O` of both, not all on one line:
the middle between `A` and `C` is in neither of them. -/
theorem crossing_segments {A B C D O : ℝ × ℝ} (h1 : O ∈ openSegment ℝ A B)
    (h2 : O ∈ openSegment ℝ C D) (h : ¬ Collinear ℝ {O, A, C}) :
    (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C ∉ segment ℝ A B ∪ segment ℝ C D := by
  obtain ⟨a, b, ha, hb, hab, hO⟩ := h1
  obtain ⟨c, d, hc, hd, hcd, hO'⟩ := h2
  have hi := affineIndependent_iff.1 (affineIndependent_iff_not_collinear_set.2 h) Finset.univ
  -- a relation between `O`, `A` and `C` has only the coefficients `0`
  have key : ∀ x y z : ℝ, x + y + z = 0 → x • O + y • A + z • C = 0 → y = 0 ∧ z = 0 := by
    intro x y z hs h0
    have := hi ![x, y, z] (by simpa [Fin.sum_univ_three] using hs)
      (by simpa [Fin.sum_univ_three] using h0)
    exact ⟨this 1 (Finset.mem_univ _), this 2 (Finset.mem_univ _)⟩
  rintro (⟨s, t, hs, ht, hst, e⟩ | ⟨s, t, hs, ht, hst, e⟩)
  · -- `b (A/2 + C/2) = b s A + t (O - a A)`
    have := key t (b * s - t * a - b / 2) (-(b / 2)) (by
      linear_combination (-t) * hab + b * hst) (by
      have e' : b • (s • A + t • B) = b • ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C) := by rw [e]
      rw [← hO]
      linear_combination (norm := module) e')
    linarith [this.2]
  · have := key t (-(d / 2)) (d * s - t * c - d / 2) (by
      linear_combination (-t) * hcd + d * hst) (by
      have e' : d • (s • C + t • D) = d • ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C) := by rw [e]
      rw [← hO']
      linear_combination (norm := module) e')
    linarith [this.1]

/-- Drill `dev.geo.between.hull.the-dog-is-home/union-with-common-point`. The union of two convex sets
with a common point need not be convex. Any two segments `[A, B]` and `[C, D]` of the plane that cross
(in a point `O` that is an end of neither, and they are not on one line) are a counterexample: the
segment between an end of the one and an end of the other is never contained in the union. There are
such segments. The intersection of two convex sets is convex. -/
theorem union_with_common_point :
    ¬ (∀ S T : Set (ℝ × ℝ), Convex ℝ S → Convex ℝ T → (S ∩ T).Nonempty → Convex ℝ (S ∪ T)) ∧
    (∀ A B C D O : ℝ × ℝ, O ∈ openSegment ℝ A B → O ∈ openSegment ℝ C D →
      ¬ Collinear ℝ {O, A, C} →
      (∀ P ∈ ({A, B} : Set (ℝ × ℝ)), ∀ Q ∈ ({C, D} : Set (ℝ × ℝ)),
        ¬ segment ℝ P Q ⊆ segment ℝ A B ∪ segment ℝ C D) ∧
      ¬ Convex ℝ (segment ℝ A B ∪ segment ℝ C D)) ∧
    (∃ A B C D O : ℝ × ℝ, O ∈ openSegment ℝ A B ∧ O ∈ openSegment ℝ C D ∧
      ¬ Collinear ℝ {O, A, C}) ∧
    ∀ S T : Set (ℝ × ℝ), Convex ℝ S → Convex ℝ T → Convex ℝ (S ∩ T) := by
  have mid : ∀ P Q : ℝ × ℝ, (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q ∈ segment ℝ P Q := fun P Q =>
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  -- an end may be replaced by the other end of its segment
  have flip : ∀ {A B C O : ℝ × ℝ}, O ∈ openSegment ℝ A B → ¬ Collinear ℝ {O, A, C} →
      ¬ Collinear ℝ {O, B, C} := by
    rintro A B C O ⟨a, b, ha, hb, hab, rfl⟩ h h'
    refine h ?_
    have hne : a • A + b • B ≠ B := by
      intro e
      have : A = B := by
        have h0 : a • (A - B) = 0 := by
          rw [← sub_eq_zero.2 e, show b = 1 - a by linarith]; module
        exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left ha.ne')
      subst this
      rw [e] at h
      rw [e] at h'
      exact h h'
    have hA : A ∈ line[ℝ, a • A + b • B, B] := by
      have e : AffineMap.lineMap (a • A + b • B) B (-(b / a)) = A := by
        rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
          show (1 - -(b / a)) * a = 1 by field_simp; linarith,
          show (1 - -(b / a)) * b + -(b / a) = 0 by field_simp; linear_combination b * hab,
          one_smul, zero_smul, add_zero]
      have := AffineMap.lineMap_mem_affineSpan_pair (-(b / a)) (a • A + b • B) B
      rwa [e] at this
    have hsub : ({a • A + b • B, B} : Set (ℝ × ℝ)) ⊆ {a • A + b • B, B, C} := by
      intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
    have := (collinear_insert_iff_of_mem_affineSpan (affineSpan_mono ℝ hsub hA)).2 h'
    exact this.subset (by
      intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
  have swap : ∀ {O A C : ℝ × ℝ}, ¬ Collinear ℝ {O, A, C} → ¬ Collinear ℝ {O, C, A} := by
    intro O A C h
    rwa [pair_comm C A]
  have cross : ∀ A B C D O : ℝ × ℝ, O ∈ openSegment ℝ A B → O ∈ openSegment ℝ C D →
      ¬ Collinear ℝ {O, A, C} →
      ∀ P ∈ ({A, B} : Set (ℝ × ℝ)), ∀ Q ∈ ({C, D} : Set (ℝ × ℝ)),
        ¬ segment ℝ P Q ⊆ segment ℝ A B ∪ segment ℝ C D := by
    intro A B C D O h1 h2 h
    have h1' : O ∈ openSegment ℝ B A := by rwa [openSegment_symm]
    have h2' : O ∈ openSegment ℝ D C := by rwa [openSegment_symm]
    have hB := flip h1 h
    have hD := swap (flip h2 (swap h))
    have hBD := swap (flip h2 (swap hB))
    rintro P (rfl | rfl) Q (rfl | rfl) hs
    · exact crossing_segments h1 h2 h (hs (mid _ _))
    · refine crossing_segments h1 h2' hD ?_
      rw [segment_symm ℝ Q C]; exact hs (mid _ _)
    · refine crossing_segments h1' h2 hB ?_
      rw [segment_symm ℝ P A]; exact hs (mid _ _)
    · refine crossing_segments h1' h2' hBD ?_
      rw [segment_symm ℝ P A, segment_symm ℝ Q C]; exact hs (mid _ _)
  have notconv : ∀ A B C D O : ℝ × ℝ, O ∈ openSegment ℝ A B → O ∈ openSegment ℝ C D →
      ¬ Collinear ℝ {O, A, C} → ¬ Convex ℝ (segment ℝ A B ∪ segment ℝ C D) := by
    intro A B C D O h1 h2 h hc
    exact cross A B C D O h1 h2 h A (by simp) C (by simp)
      (hc.segment_subset (Or.inl (left_mem_segment ℝ A B)) (Or.inr (left_mem_segment ℝ C D)))
  have ex : ∃ A B C D O : ℝ × ℝ, O ∈ openSegment ℝ A B ∧ O ∈ openSegment ℝ C D ∧
      ¬ Collinear ℝ {O, A, C} := by
    refine ⟨(1, 0), (-1, 0), (0, 1), (0, -1), (0, 0),
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩, fun h => ?_⟩
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := ((0, 0) : ℝ × ℝ)) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv (1, 0) (by simp)
    obtain ⟨s, hs⟩ := hv (0, 1) (by simp)
    simp only [Prod.ext_iff, vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, add_zero] at hr hs
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    have hv2 : v.2 = 0 := by simpa [hr0] using hr.2.symm
    simp [hv2] at hs
  refine ⟨fun h => ?_, fun A B C D O h1 h2 h3 => ⟨cross A B C D O h1 h2 h3,
    notconv A B C D O h1 h2 h3⟩, ex, fun S T hS hT => hS.inter hT⟩
  obtain ⟨A, B, C, D, O, h1, h2, h3⟩ := ex
  exact notconv A B C D O h1 h2 h3 (h _ _ (convex_segment _ _) (convex_segment _ _)
    ⟨O, openSegment_subset_segment ℝ _ _ h1, openSegment_subset_segment ℝ _ _ h2⟩)

/-! ### Which side? -/

/-- Drill `dev.geo.between.hull.the-dog-is-home/place-of-the-crossing`. For every affine function `f`
on the plane with `f(1, 1) = -2` and `f(9, 5) = 6`, the only zero of `f` on the segment is `(3, 2)`.
On the segment the value is `(1 - t)(-2) + 6t = -2 + 8t`, which is `0` exactly for `t = 1/4`, and this
is the point `(3, 2)`. The way from it to `Q` is three times the way from `P` to it, as a vector and
in length. There is such a function. -/
theorem place_of_the_crossing :
    (∀ f : ℝ × ℝ →ᵃ[ℝ] ℝ, f (1, 1) = -2 → f (9, 5) = 6 →
      segment ℝ ((1, 1) : ℝ × ℝ) (9, 5) ∩ {R | f R = 0} = {(3, 2)} ∧
      ∀ t : ℝ, f ((1 - t) • (1, 1) + t • (9, 5)) = (1 - t) * (-2) + 6 * t) ∧
    (∀ t : ℝ, (1 - t) * (-2) + 6 * t = -2 + 8 * t ∧ (-2 + 8 * t = 0 ↔ t = 1 / 4)) ∧
    (3 / 4 : ℝ) • ((1, 1) : ℝ × ℝ) + (1 / 4 : ℝ) • (9, 5) = (3, 2) ∧
    (((9, 5) : ℝ × ℝ) - (3, 2) = (3 : ℝ) • ((3, 2) - (1, 1)) ∧
      √((9 - 3) ^ 2 + (5 - 2) ^ 2) = 3 * √((3 - 1) ^ 2 + (2 - 1) ^ 2)) ∧
    ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, f (1, 1) = -2 ∧ f (9, 5) = 6 := by
  have e : (3 / 4 : ℝ) • ((1, 1) : ℝ × ℝ) + (1 / 4 : ℝ) • (9, 5) = (3, 2) := by
    ext <;> simp <;> norm_num
  have ht : ∀ t : ℝ, (1 - t) * (-2) + 6 * t = -2 + 8 * t ∧ (-2 + 8 * t = 0 ↔ t = 1 / 4) := fun t =>
    ⟨by ring, by constructor <;> intro h <;> linarith⟩
  refine ⟨fun f h1 h2 => ?_, ht, e, ⟨by ext <;> simp <;> norm_num, ?_⟩, ?_⟩
  · have hf : ∀ t : ℝ, f ((1 - t) • (1, 1) + t • (9, 5)) = (1 - t) * (-2) + 6 * t := by
      intro t
      rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        h1, h2, smul_eq_mul, smul_eq_mul, mul_comm t]
    refine ⟨Set.ext fun R => ⟨?_, ?_⟩, hf⟩
    · rintro ⟨⟨a, t, -, -, hat, rfl⟩, h0⟩
      obtain rfl : a = 1 - t := by linarith
      rw [mem_ofPred_eq, hf, (ht t).1, (ht t).2] at h0
      rw [h0, mem_singleton_iff, ← e]
      norm_num
    · rintro rfl
      refine ⟨⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, e⟩, ?_⟩
      have := hf (1 / 4)
      rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, e] at this
      rw [mem_ofPred_eq, this]
      norm_num
  · rw [show ((9 - 3 : ℝ) ^ 2 + (5 - 2) ^ 2) = 3 ^ 2 * ((3 - 1) ^ 2 + (2 - 1) ^ 2) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · refine ⟨(LinearMap.fst ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ _ (-3), ?_, ?_⟩ <;>
      norm_num

section Paths

open Arche.Lessons.First.G1Between.Sides (meets_iff DifferentSides)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The path `P 0, P 1, …, P n` consists of the `n` straight pieces from `P i` to `P (i + 1)`. This is
the number of pieces that meet the set `H`. -/
noncomputable def crossings (H : Set E) (P : ℕ → E) (n : ℕ) : ℕ :=
  {i | i < n ∧ (segment ℝ (P i) (P (i + 1)) ∩ H).Nonempty}.ncard

/-- A segment meets the zeros of `f` exactly if its ends are on different sides. -/
theorem meets (f : E →ᵃ[ℝ] ℝ) {P Q : E} (hP : f P ≠ 0) (hQ : f Q ≠ 0) :
    (segment ℝ P Q ∩ {R | f R = 0}).Nonempty ↔ f P * f Q < 0 := by
  have h : segment ℝ P Q = Arche.Lessons.First.G1Between.Sides.segment ℝ P Q := by
    rw [segment_eq_image_lineMap]
    ext R
    simp only [mem_image, mem_Icc, Arche.Lessons.First.G1Between.Sides.segment, mem_ofPred_eq,
      and_assoc, eq_comm]
  rw [h, meets_iff hP hQ, DifferentSides, mul_neg_iff]

theorem neg_iff_signs {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y < 0 ↔ decide (0 < x) ≠ decide (0 < y) := by
  rw [mul_neg_iff]
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with h' | h' <;>
    simp [h, h', h.not_gt, h'.not_gt]

/-- The number of crossings is the number of changes in the list of the sides. -/
theorem crossings_eq (f : E →ᵃ[ℝ] ℝ) (P : ℕ → E) (n : ℕ) (hP : ∀ i ≤ n, f (P i) ≠ 0) :
    crossings {R | f R = 0} P n = ((Finset.range n).filter fun i =>
      decide (0 < f (P i)) ≠ decide (0 < f (P (i + 1)))).card := by
  rw [crossings, ← ncard_coe_finset]
  congr 1
  ext i
  simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
  refine and_congr_right fun hi => ?_
  rw [meets f (hP i hi.le) (hP (i + 1) hi), neg_iff_signs (hP i hi.le) (hP (i + 1) hi)]

/-- A list of signs changes an even number of times exactly if its first and last sign are equal. -/
theorem even_changes (s : ℕ → Bool) (n : ℕ) :
    Even ((Finset.range n).filter fun i => s i ≠ s (i + 1)).card ↔ s 0 = s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : s n = s (n + 1)
    · rw [ite_eq_right (not_not.2 h), ih, h]
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), Nat.even_add_one, ih]
      revert h
      cases s 0 <;> cases s n <;> cases s (n + 1) <;> simp

/-- After an even number of crossings one is on the side of the beginning, after an odd number on the
other side. -/
theorem even_crossings_iff (f : E →ᵃ[ℝ] ℝ) (P : ℕ → E) (n : ℕ) (hP : ∀ i ≤ n, f (P i) ≠ 0) :
    Even (crossings {R | f R = 0} P n) ↔ 0 < f (P 0) * f (P n) := by
  rw [crossings_eq f P n hP, even_changes fun i => decide (0 < f (P i))]
  have h := neg_iff_signs (hP 0 (Nat.zero_le n)) (hP n le_rfl)
  have h0 := mul_ne_zero (hP 0 (Nat.zero_le n)) (hP n le_rfl)
  constructor
  · exact fun e => h0.lt_or_gt.resolve_left fun hn => h.1 hn e
  · exact fun hp => by_contra fun e => hp.not_gt (h.2 e)

theorem crossings_le (H : Set E) (P : ℕ → E) (n : ℕ) : crossings H P n ≤ n := by
  have h : {i | i < n ∧ (segment ℝ (P i) (P (i + 1)) ∩ H).Nonempty} ⊆ (Finset.range n : Set ℕ) :=
    fun i hi => by simpa using hi.1
  have := ncard_le_ncard h (Finset.finite_toSet _)
  rwa [ncard_coe_finset, Finset.card_range] at this

end Paths

/-- A straight line of the plane: all points `Q + tv`, where `v` is not `0`. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ Q v : ℝ × ℝ, v ≠ 0 ∧ l = {R | ∃ t : ℝ, R = Q + t • v}

/-- Every line is the set of zeros of an affine function. -/
theorem IsLine.exists_function {l : Set (ℝ × ℝ)} (hl : IsLine l) :
    ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, l = {R | f R = 0} := by
  obtain ⟨Q, v, hv, rfl⟩ := hl
  refine ⟨(v.2 • LinearMap.fst ℝ ℝ ℝ - v.1 • LinearMap.snd ℝ ℝ ℝ).toAffineMap +
    AffineMap.const ℝ (ℝ × ℝ) (v.1 * Q.2 - v.2 * Q.1), Set.ext fun R => ?_⟩
  have e : ((v.2 • LinearMap.fst ℝ ℝ ℝ - v.1 • LinearMap.snd ℝ ℝ ℝ).toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) (v.1 * Q.2 - v.2 * Q.1) : ℝ × ℝ →ᵃ[ℝ] ℝ) R =
      v.2 * (R.1 - Q.1) - v.1 * (R.2 - Q.2) := by
    simp; ring
  rw [mem_ofPred_eq, mem_ofPred_eq, e]
  constructor
  · rintro ⟨t, rfl⟩
    simp; ring
  · intro h
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      refine ⟨(R.2 - Q.2) / v.2, Prod.ext ?_ ?_⟩
      · rw [h1, zero_mul, sub_zero] at h
        simpa [h1, sub_eq_zero] using (mul_eq_zero.1 h).resolve_left h2
      · simp [h2]
    · refine ⟨(R.1 - Q.1) / v.1, Prod.ext ?_ ?_⟩
      · simp [h1]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        linarith

/-- `k` is a possible number: there are a line and a closed path of nine straight pieces, with no
corner on the line, such that the line meets exactly `k` pieces. -/
def Possible (k : ℕ) : Prop :=
  ∃ (l : Set (ℝ × ℝ)) (P : ℕ → ℝ × ℝ), IsLine l ∧ P 9 = P 0 ∧ (∀ i < 9, P i ∉ l) ∧
    crossings l P 9 = k

/-- The corner number `i` of the example with `2m` crossings, `m ≤ 4`: the corners `1, 3, …, 2m - 1`
are below the line `y = 0` and all others above it. -/
def corner (m i : ℕ) : ℝ × ℝ :=
  (((i % 9 : ℕ) : ℝ), if i % 9 < 2 * m ∧ i % 9 % 2 = 1 then -1 else 1)

/-- Drill `dev.geo.between.hull.the-dog-is-home/how-many-crossings`. `0` and `8` are possible, and `3`,
`5`, `9`, `10` are not. In fact exactly the even numbers up to `8` are possible, and each of them with
nine different corners. Then the reasons. Let the line be the set of zeros of `f`. A piece meets it
exactly if its ends are on different sides. The number is always even and at most `9`. If the two
corners of every piece but one are on different sides, there are `8` crossings, and if all corners are
on one side, there is none. -/
theorem how_many_crossings :
    (Possible 0 ∧ ¬ Possible 3 ∧ ¬ Possible 5 ∧ Possible 8 ∧ ¬ Possible 9 ∧ ¬ Possible 10) ∧
    (∀ k, Possible k ↔ k ∈ ({0, 2, 4, 6, 8} : Finset ℕ)) ∧
    (∀ k ∈ ({0, 2, 4, 6, 8} : Finset ℕ), ∃ (l : Set (ℝ × ℝ)) (P : ℕ → ℝ × ℝ), IsLine l ∧
      P 9 = P 0 ∧ (∀ i < 9, ∀ j < 9, P i = P j → i = j) ∧ (∀ i < 9, P i ∉ l) ∧
      crossings l P 9 = k) ∧
    (∀ l : Set (ℝ × ℝ), IsLine l → ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, l = {R | f R = 0}) ∧
    ∀ (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (P : ℕ → ℝ × ℝ), P 9 = P 0 → (∀ i < 9, f (P i) ≠ 0) →
      (∀ i < 9, (segment ℝ (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty ↔
        f (P i) * f (P (i + 1)) < 0) ∧
      Even (crossings {R | f R = 0} P 9) ∧ crossings {R | f R = 0} P 9 ≤ 9 ∧
      (∀ j < 9, (∀ i < 9, i ≠ j → f (P i) * f (P (i + 1)) < 0) →
        crossings {R | f R = 0} P 9 = 8) ∧
      ((∀ i < 9, 0 < f (P i)) ∨ (∀ i < 9, f (P i) < 0) → crossings {R | f R = 0} P 9 = 0) := by
  have all : ∀ (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (P : ℕ → ℝ × ℝ), P 9 = P 0 → (∀ i < 9, f (P i) ≠ 0) →
      ∀ i ≤ 9, f (P i) ≠ 0 := by
    intro f P hc hP i hi
    rcases hi.lt_or_eq with h | rfl
    · exact hP i h
    · rw [hc]; exact hP 0 (by norm_num)
  have even : ∀ (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (P : ℕ → ℝ × ℝ), P 9 = P 0 → (∀ i < 9, f (P i) ≠ 0) →
      Even (crossings {R | f R = 0} P 9) := by
    intro f P hc hP
    rw [even_crossings_iff f P 9 (all f P hc hP), hc]
    exact mul_self_pos.2 (hP 0 (by norm_num))
  have only : ∀ k, Possible k → Even k ∧ k ≤ 9 := by
    rintro k ⟨l, P, hl, hc, hP, rfl⟩
    obtain ⟨f, rfl⟩ := hl.exists_function
    exact ⟨even f P hc hP, crossings_le _ _ _⟩
  have ex : ∀ m ≤ 4, ∃ (l : Set (ℝ × ℝ)) (P : ℕ → ℝ × ℝ), IsLine l ∧
      P 9 = P 0 ∧ (∀ i < 9, ∀ j < 9, P i = P j → i = j) ∧ (∀ i < 9, P i ∉ l) ∧
      crossings l P 9 = 2 * m := by
    intro m hm
    let f : ℝ × ℝ →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    have hf : ∀ i, f (corner m i) = if i % 9 < 2 * m ∧ i % 9 % 2 = 1 then -1 else 1 :=
      fun _ => rfl
    have h0 : ∀ i, f (corner m i) ≠ 0 := by
      intro i; rw [hf]; split_ifs <;> norm_num
    refine ⟨{R | f R = 0}, corner m, ⟨(0, 0), (1, 0), by simp, ?_⟩, rfl, ?_, fun i _ => h0 i, ?_⟩
    · ext R
      constructor
      · intro h
        have h : R.2 = 0 := h
        exact ⟨R.1, Prod.ext (by simp) (by simp [h])⟩
      · rintro ⟨t, rfl⟩
        change ((0, 0) + t • ((1, 0) : ℝ × ℝ)).2 = 0
        simp
    · intro i hi j hj h
      have h := congrArg Prod.fst h
      simp only [corner, Nat.cast_inj] at h
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    · rw [crossings_eq f _ 9 fun i _ => h0 i]
      have hs : ∀ i, decide (0 < f (corner m i)) = !decide (i % 9 < 2 * m ∧ i % 9 % 2 = 1) := by
        intro i
        rw [hf]
        split_ifs with h
        · simp [h]
        · simp only [h, decide_false, Bool.not_false, zero_lt_one, decide_true]
      simp only [hs]
      interval_cases m <;> decide
  have ex' : ∀ k ∈ ({0, 2, 4, 6, 8} : Finset ℕ), ∃ (l : Set (ℝ × ℝ)) (P : ℕ → ℝ × ℝ), IsLine l ∧
      P 9 = P 0 ∧ (∀ i < 9, ∀ j < 9, P i = P j → i = j) ∧ (∀ i < 9, P i ∉ l) ∧
      crossings l P 9 = k := by
    intro k hk
    have h : k = 2 * (k / 2) ∧ k / 2 ≤ 4 := by
      fin_cases hk <;> simp
    rw [h.1]
    exact ex _ h.2
  have iff : ∀ k, Possible k ↔ k ∈ ({0, 2, 4, 6, 8} : Finset ℕ) := by
    intro k
    constructor
    · intro h
      obtain ⟨⟨r, rfl⟩, h2⟩ := only k h
      have : r ≤ 4 := by omega
      interval_cases r <;> decide
    · intro h
      obtain ⟨l, P, h1, h2, -, h3, h4⟩ := ex' k h
      exact ⟨l, P, h1, h2, h3, h4⟩
  refine ⟨by simp only [iff]; decide, iff, ex', fun l hl => hl.exists_function,
    fun f P hc hP => ?_⟩
  have hP' := all f P hc hP
  have he := even f P hc hP
  have hm : ∀ i < 9, (segment ℝ (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty ↔
      f (P i) * f (P (i + 1)) < 0 := fun i hi => meets f (hP' i hi.le) (hP' (i + 1) hi)
  refine ⟨hm, he, crossings_le _ _ _, fun j hj h => ?_, fun h => ?_⟩
  · have hle := crossings_le {R | f R = 0} P 9
    have hge : 8 ≤ crossings {R | f R = 0} P 9 := by
      have hsub : (((Finset.range 9).erase j : Finset ℕ) : Set ℕ) ⊆
          {i | i < 9 ∧ (segment ℝ (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty} := by
        intro i hi
        simp only [Finset.coe_erase, Finset.coe_range, mem_sdiff, mem_Iio, mem_singleton_iff] at hi
        exact ⟨hi.1, (hm i hi.1).2 (h i hi.1 hi.2)⟩
      have := ncard_le_ncard hsub ((Set.finite_lt_nat 9).subset fun i hi => hi.1)
      rwa [ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_range.2 hj),
        Finset.card_range] at this
    obtain ⟨r, hr⟩ := he
    omega
  · have : {i | i < 9 ∧ (segment ℝ (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun i ⟨hi, hne⟩ => ?_
      have h1 := (hm i hi).1 hne
      have h2 : f (P 9) = f (P 0) := by rw [hc]
      have h3 : 0 < f (P i) * f (P (i + 1)) := by
        rcases h with h | h
        · refine mul_pos (h i hi) ?_
          rcases (Nat.succ_le_of_lt hi).lt_or_eq with h' | h'
          · exact h _ h'
          · rw [show i + 1 = 9 from h', h2]; exact h 0 (by norm_num)
        · refine mul_pos_of_neg_of_neg (h i hi) ?_
          rcases (Nat.succ_le_of_lt hi).lt_or_eq with h' | h'
          · exact h _ h'
          · rw [show i + 1 = 9 from h', h2]; exact h 0 (by norm_num)
      exact h1.not_gt h3
    rw [crossings, this, ncard_empty]

/-- Drill `dev.geo.between.hull.the-dog-is-home/from-side-to-side`. Let `E` be real space of dimension
`3` and let `H` be the plane through `Q` with the direction `U`. The plane is the set of zeros of an
affine function `f`, and the two sides are `f > 0` and `f < 0`. Take a path of any number `n` of
straight pieces with no corner in `H`.
If the first and the last corner are on different sides, the number of pieces that meet `H` is odd.
In general this number is even exactly if the first and the last corner are on the same side.
The closing piece from the last corner to the first meets `H`, and the closed path with this piece
meets `H` once more than the path, and an even number of times. -/
theorem from_side_to_side {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : Module.finrank ℝ E = 3) (Q : E) (U : Submodule ℝ E) (hU : Module.finrank ℝ U = 2)
    (H : Set E) (hH : H = {R | ∃ u ∈ U, R = u + Q}) :
    (∃ f : E →ᵃ[ℝ] ℝ, H = {R | f R = 0}) ∧
    ∀ f : E →ᵃ[ℝ] ℝ, H = {R | f R = 0} → ∀ (n : ℕ) (P : ℕ → E), (∀ i ≤ n, P i ∉ H) →
      ((0 < f (P 0) ∧ f (P n) < 0) ∨ (f (P 0) < 0 ∧ 0 < f (P n)) → Odd (crossings H P n)) ∧
      (Even (crossings H P n) ↔
        (0 < f (P 0) ∧ 0 < f (P n)) ∨ (f (P 0) < 0 ∧ f (P n) < 0)) ∧
      ((0 < f (P 0) ∧ f (P n) < 0) ∨ (f (P 0) < 0 ∧ 0 < f (P n)) →
        (segment ℝ (P n) (P 0) ∩ H).Nonempty ∧
        crossings H (fun i => if i ≤ n then P i else P 0) (n + 1) = crossings H P n + 1 ∧
        Even (crossings H (fun i => if i ≤ n then P i else P 0) (n + 1))) := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  constructor
  · obtain ⟨f, -, hf⟩ := Arche.Lessons.First.G1Between.Polygon.exists_function (K := ℝ) (n := 3)
      (V := E) (X := E) ⟨this, hE⟩ (H := H) ⟨Q, U, hH, by omega⟩
    exact ⟨f, hf⟩
  rintro f rfl n P hP
  have hP : ∀ i ≤ n, f (P i) ≠ 0 := hP
  have he := even_crossings_iff f P n hP
  have odd : (0 < f (P 0) ∧ f (P n) < 0) ∨ (f (P 0) < 0 ∧ 0 < f (P n)) →
      Odd (crossings {R | f R = 0} P n) := fun h => by
    rw [← Nat.not_even_iff_odd, he]
    exact (mul_neg_iff.2 h).not_gt
  refine ⟨odd, by rw [he, mul_pos_iff], fun h => ?_⟩
  have hc : (segment ℝ (P n) (P 0) ∩ {R | f R = 0}).Nonempty := by
    rw [segment_symm]
    exact (meets f (hP 0 (Nat.zero_le n)) (hP n le_rfl)).2 (mul_neg_iff.2 h)
  have hn : crossings {R | f R = 0} (fun i => if i ≤ n then P i else P 0) (n + 1) =
      crossings {R | f R = 0} P n + 1 := by
    have hset : {i | i < n + 1 ∧ (segment ℝ (if i ≤ n then P i else P 0)
        (if i + 1 ≤ n then P (i + 1) else P 0) ∩ {R | f R = 0}).Nonempty} =
        insert n {i | i < n ∧ (segment ℝ (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty} := by
      ext i
      simp only [mem_ofPred_eq, mem_insert_iff]
      rcases lt_trichotomy i n with h | rfl | h
      · simp [h, h.le, h.ne, Nat.lt_succ_of_lt h, Nat.succ_le_of_lt h]
      · simp [hc]
      · simp [h.not_gt, h.ne', (Nat.succ_le_of_lt h).not_gt]
    have hfin : {i | i < n ∧ (segment ℝ (P i) (P (i + 1)) ∩ {R | f R = 0}).Nonempty}.Finite :=
      (Set.finite_lt_nat n).subset fun i hi => hi.1
    rw [crossings, crossings, ← ncard_insert_of_notMem (a := n) (by simp) hfin, ← hset]
  exact ⟨hc, hn, by rw [hn]; exact (odd h).add_one⟩

/-! ### Weights that are not negative -/

/-- The hull of three points consists of their averages with weights that are not negative. -/
theorem mem_triangle {E : Type*} [AddCommGroup E] [Module ℝ E] (A B C R : E) :
    R ∈ convexHull ℝ {A, B, C} ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      R = a • A + b • B + c • C := by
  constructor
  · intro h
    refine convexHull_min (t := {R | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      R = a • A + b • B + c • C}) ?_ ?_ h
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · rintro _ ⟨a, b, c, ha, hb, hc, h1, rfl⟩ _ ⟨a', b', c', ha', hb', hc', h1', rfl⟩ s t hs ht hst
      refine ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity,
        by positivity, by linear_combination s * h1 + t * h1' + hst, by module⟩
  · rintro ⟨a, b, c, ha, hb, hc, h1, rfl⟩
    have hconv := convex_convexHull ℝ ({A, B, C} : Set E)
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (by simp)
    have := hconv.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![A, B, C])
      (by simp [Fin.forall_fin_succ, ha, hb, hc]) (by simpa [Fin.sum_univ_three] using h1)
      (by simp [Fin.forall_fin_succ, hA, hB, hC])
    simpa [Fin.sum_univ_three] using this

/-- Drill `dev.geo.between.hull.the-dog-is-home/find-the-weights`. Numbers `α, β, γ` with the sum `1`
satisfy `(2, 1) = α(0, 0) + β(4, 0) + γ(0, 4)` exactly if `4α = 1`, `4β = 2`, `4γ = 1`. The coordinates
alone give `4β = 2` and `4γ = 1`. The point lies in the triangle, and a point lies in it exactly if it
has weights that are not negative. -/
theorem find_the_weights :
    (∀ α β γ : ℝ, (α + β + γ = 1 ∧
        ((2, 1) : ℝ × ℝ) = α • (0, 0) + β • (4, 0) + γ • (0, 4)) ↔
      (4 * α = 1 ∧ 4 * β = 2 ∧ 4 * γ = 1)) ∧
    (∀ α β γ : ℝ, ((2, 1) : ℝ × ℝ) = α • (0, 0) + β • (4, 0) + γ • (0, 4) ↔
      (4 * β = 2 ∧ 4 * γ = 1)) ∧
    ((2, 1) : ℝ × ℝ) ∈ convexHull ℝ {((0, 0) : ℝ × ℝ), (4, 0), (0, 4)} ∧
    ∀ R : ℝ × ℝ, R ∈ convexHull ℝ {((0, 0) : ℝ × ℝ), (4, 0), (0, 4)} ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        R = a • (0, 0) + b • (4, 0) + c • (0, 4) := by
  have co : ∀ α β γ : ℝ, ((2, 1) : ℝ × ℝ) = α • (0, 0) + β • (4, 0) + γ • (0, 4) ↔
      (4 * β = 2 ∧ 4 * γ = 1) := by
    intro α β γ
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨fun α β γ => ?_, co, (mem_triangle _ _ _ _).2 ⟨1 / 4, 1 / 2, 1 / 4, by norm_num,
    by norm_num, by norm_num, by norm_num, (co _ _ _).2 (by norm_num)⟩, mem_triangle _ _ _⟩
  rw [co]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨by linarith, h1, h2⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨by linarith, h1, h2⟩

/-- The five points of the drill. -/
def five : Set (ℝ × ℝ) := {(0, 0), (4, 0), (4, 4), (1, 3), (2, 1)}

/-- If `ax + by ≤ c` holds for all points of a set, it holds for all points of the hull. -/
theorem hull_le {S : Set (ℝ × ℝ)} (a b c : ℝ) (h : ∀ p ∈ S, a * p.1 + b * p.2 ≤ c) :
    ∀ p ∈ convexHull ℝ S, a * p.1 + b * p.2 ≤ c := by
  refine fun p hp => convexHull_min (t := {p : ℝ × ℝ | a * p.1 + b * p.2 ≤ c}) h ?_ hp
  intro p hp q hq s t hs ht hst
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have h1 := mul_le_mul_of_nonneg_left hp hs
  have h2 := mul_le_mul_of_nonneg_left hq ht
  have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  linarith

/-- Drill `dev.geo.between.hull.the-dog-is-home/who-can-leave`. Of the five points only `(2, 1)` can be
left out without a change of the hull. It is halfway between `(0, 0)` and `(4, 2)`, and `(4, 2)` is
halfway between `(4, 0)` and `(4, 4)`. Each of the other four is not even in the hull of the remaining
four points, so these four are the corners of a convex quadrilateral. In particular `(1, 3)` has
`y > x`, and all points of the hull of the others have `y ≤ x`. -/
theorem who_can_leave :
    (convexHull ℝ (five \ {(0, 0)}) ≠ convexHull ℝ five ∧
      convexHull ℝ (five \ {(4, 0)}) ≠ convexHull ℝ five ∧
      convexHull ℝ (five \ {(4, 4)}) ≠ convexHull ℝ five ∧
      convexHull ℝ (five \ {(1, 3)}) ≠ convexHull ℝ five ∧
      convexHull ℝ (five \ {(2, 1)}) = convexHull ℝ five) ∧
    ((2, 1) : ℝ × ℝ) = (1 / 2 : ℝ) • (0, 0) + (1 / 2 : ℝ) • (4, 2) ∧
    ((4, 2) : ℝ × ℝ) = (1 / 2 : ℝ) • (4, 0) + (1 / 2 : ℝ) • (4, 4) ∧
    (((0, 0) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(0, 0)}) ∧
      ((4, 0) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(4, 0)}) ∧
      ((4, 4) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(4, 4)}) ∧
      ((1, 3) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(1, 3)})) ∧
    ∀ p ∈ convexHull ℝ (five \ {(1, 3)}), p.2 ≤ p.1 := by
  have n0 : ((0, 0) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(0, 0)}) := fun h => by
    have := hull_le (-1) (-1) (-3) (by
      rintro p ⟨rfl | rfl | rfl | rfl | rfl, hp⟩ <;> first | exact absurd rfl hp | norm_num) _ h
    norm_num at this
  have n1 : ((4, 0) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(4, 0)}) := fun h => by
    have := hull_le 1 (-1) 1 (by
      rintro p ⟨rfl | rfl | rfl | rfl | rfl, hp⟩ <;> first | exact absurd rfl hp | norm_num) _ h
    norm_num at this
  have n2 : ((4, 4) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(4, 4)}) := fun h => by
    have := hull_le 1 1 4 (by
      rintro p ⟨rfl | rfl | rfl | rfl | rfl, hp⟩ <;> first | exact absurd rfl hp | norm_num) _ h
    norm_num at this
  have le3 : ∀ p ∈ convexHull ℝ (five \ {(1, 3)}), p.2 ≤ p.1 := fun p h => by
    have := hull_le (-1) 1 0 (by
      rintro p ⟨rfl | rfl | rfl | rfl | rfl, hp⟩ <;> first | exact absurd rfl hp | norm_num) _ h
    linarith
  have n3 : ((1, 3) : ℝ × ℝ) ∉ convexHull ℝ (five \ {(1, 3)}) := fun h => by
    have := le3 _ h
    norm_num at this
  have e1 : ((2, 1) : ℝ × ℝ) = (1 / 2 : ℝ) • (0, 0) + (1 / 2 : ℝ) • (4, 2) := by
    ext <;> norm_num
  have e2 : ((4, 2) : ℝ × ℝ) = (1 / 2 : ℝ) • (4, 0) + (1 / 2 : ℝ) • (4, 4) := by
    ext <;> norm_num
  have ne : ∀ p ∈ five, p ∉ convexHull ℝ (five \ {p}) →
      convexHull ℝ (five \ {p}) ≠ convexHull ℝ five := fun p hp h e =>
    h (e ▸ subset_convexHull ℝ five hp)
  refine ⟨⟨ne _ (by simp [five]) n0, ne _ (by simp [five]) n1, ne _ (by simp [five]) n2,
    ne _ (by simp [five]) n3, ?_⟩, e1, e2, ⟨n0, n1, n2, n3⟩, le3⟩
  refine (convexHull_mono sdiff_subset).antisymm (convexHull_min (fun p hp => ?_)
    (convex_convexHull ℝ _))
  by_cases h : p = (2, 1)
  · have hc := convex_convexHull ℝ (five \ {((2, 1) : ℝ × ℝ)})
    have m0 : ((0, 0) : ℝ × ℝ) ∈ convexHull ℝ (five \ {(2, 1)}) :=
      subset_convexHull ℝ _ (by simp [five])
    have m1 : ((4, 0) : ℝ × ℝ) ∈ convexHull ℝ (five \ {(2, 1)}) :=
      subset_convexHull ℝ _ (by simp [five])
    have m2 : ((4, 4) : ℝ × ℝ) ∈ convexHull ℝ (five \ {(2, 1)}) :=
      subset_convexHull ℝ _ (by simp [five])
    have m3 : ((4, 2) : ℝ × ℝ) ∈ convexHull ℝ (five \ {(2, 1)}) := by
      rw [e2]; exact hc m1 m2 (by norm_num) (by norm_num) (by norm_num)
    have m4 := hc m0 m3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [← e1] at m4
    rwa [h]
  · exact subset_convexHull ℝ _ ⟨hp, h⟩

/-! ### Seven countries -/

/-- Drill `dev.geo.between.hull.the-dog-is-home/where-is-it`. The points `A, B, C` of a real vector
space, for example of the plane, are not on one line, and `R = αA + βB + γC` with `α + β + γ = 1`,
`α > 0`, `β < 0`, `γ < 0`.
The key: `R` is on the other side of the line `AC` than `B` and on the other side of the line `AB`
than `C`; it is in the angle at `A` opposite to the angle of the triangle; and `A` is strictly between
`R` and a point that is strictly between `B` and `C`.
Option 0 is wrong: `R` is on the same side of the line `BC` as `A`. Option 2 is wrong: `R` is not in the
triangle. Option 3 is wrong: `3A - B - C` is such a point. Seen from the midpoint of `B` and `C` it lies
behind `A`. -/
theorem where_is_it {E : Type*} [AddCommGroup E] [Module ℝ E] (A B C : E)
    (h : ¬ Collinear ℝ {A, B, C}) :
    (∀ (α β γ : ℝ) (R : E), α + β + γ = 1 → 0 < α → β < 0 → γ < 0 →
      R = α • A + β • B + γ • C →
      ((line[ℝ, A, C].SOppSide R B ∧ line[ℝ, A, B].SOppSide R C) ∧
        (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ R = A - s • (B - A) - t • (C - A)) ∧
        ∃ M ∈ openSegment ℝ B C, A ∈ openSegment ℝ R M) ∧
      (line[ℝ, B, C].SSameSide R A ∧ ¬ line[ℝ, B, C].SOppSide R A) ∧
      R ∉ convexHull ℝ {A, B, C}) ∧
    ((3 : ℝ) + -1 + -1 = 1 ∧
      A ∈ openSegment ℝ ((3 : ℝ) • A + (-1 : ℝ) • B + (-1 : ℝ) • C)
        ((1 / 2 : ℝ) • B + (1 / 2 : ℝ) • C)) := by
  have hB : B ∉ line[ℝ, A, C] := fun hB => h (by
    have := collinear_insert_of_mem_affineSpan_pair hB
    rwa [insert_comm] at this)
  have hC : C ∉ line[ℝ, A, B] := fun hC => h (by
    have := collinear_insert_of_mem_affineSpan_pair hC
    rwa [insert_comm, pair_comm C B] at this)
  have hA : A ∉ line[ℝ, B, C] := fun hA => h (collinear_insert_of_mem_affineSpan_pair hA)
  refine ⟨?_, by norm_num, ?_⟩
  · rintro α β γ R h1 hα hβ hγ rfl
    obtain rfl : α = 1 - β - γ := by linarith
    have e1 : (1 - β - γ) • A + β • B + γ • C = β • (B -ᵥ A) +ᵥ AffineMap.lineMap A C γ := by
      rw [AffineMap.lineMap_apply_module, vsub_eq_sub, vadd_eq_add]; module
    have e2 : (1 - β - γ) • A + β • B + γ • C = γ • (C -ᵥ A) +ᵥ AffineMap.lineMap A B β := by
      rw [AffineMap.lineMap_apply_module, vsub_eq_sub, vadd_eq_add]; module
    have e3 : (1 - β - γ) • A + β • B + γ • C =
        (1 - β - γ) • (A -ᵥ B) +ᵥ AffineMap.lineMap B C γ := by
      rw [AffineMap.lineMap_apply_module, vsub_eq_sub, vadd_eq_add]; module
    have same : line[ℝ, B, C].SSameSide ((1 - β - γ) • A + β • B + γ • C) A := by
      rw [e3]
      exact AffineSubspace.sSameSide_smul_vsub_vadd_left hA (left_mem_affineSpan_pair ℝ B C)
        (AffineMap.lineMap_mem_affineSpan_pair _ _ _) hα
    refine ⟨⟨⟨?_, ?_⟩, ⟨-β, -γ, by linarith, by linarith, by module⟩, ?_⟩,
      ⟨same, same.not_sOppSide⟩, ?_⟩
    · rw [e1]
      exact AffineSubspace.sOppSide_smul_vsub_vadd_left hB (left_mem_affineSpan_pair ℝ A C)
        (AffineMap.lineMap_mem_affineSpan_pair _ _ _) hβ
    · rw [e2]
      exact AffineSubspace.sOppSide_smul_vsub_vadd_left hC (left_mem_affineSpan_pair ℝ A B)
        (AffineMap.lineMap_mem_affineSpan_pair _ _ _) hγ
    · have hn : β + γ < 0 := by linarith
      have hn' : β + γ ≠ 0 := hn.ne
      have hp : 0 < 1 - β - γ := by linarith
      refine ⟨(β / (β + γ)) • B + (γ / (β + γ)) • C, ⟨_, _, div_pos_of_neg_of_neg hβ hn,
        div_pos_of_neg_of_neg hγ hn, by field_simp, rfl⟩,
        1 / (1 - β - γ), -(β + γ) / (1 - β - γ), by positivity,
        div_pos (by linarith) hp, by field_simp; ring, ?_⟩
      have h1 : 1 / (1 - β - γ) * β + -(β + γ) / (1 - β - γ) * (β / (β + γ)) = 0 := by
        field_simp; ring
      have h2 : 1 / (1 - β - γ) * γ + -(β + γ) / (1 - β - γ) * (γ / (β + γ)) = 0 := by
        field_simp; ring
      have h3 : 1 / (1 - β - γ) * (1 - β - γ) = 1 := by field_simp
      calc _ = (1 / (1 - β - γ) * (1 - β - γ)) • A +
            (1 / (1 - β - γ) * β + -(β + γ) / (1 - β - γ) * (β / (β + γ))) • B +
            (1 / (1 - β - γ) * γ + -(β + γ) / (1 - β - γ) * (γ / (β + γ))) • C := by module
        _ = A := by rw [h1, h2, h3]; simp
    · intro hR
      obtain ⟨a, b, c, ha, hb, hc, h1, e⟩ := (mem_triangle _ _ _ _).1 hR
      have := affineIndependent_iff.1 (affineIndependent_iff_not_collinear_set.2 h) Finset.univ
        ![1 - β - γ - a, β - b, γ - c] (by simp [Fin.sum_univ_three]; linarith) (by
          simp only [Fin.sum_univ_three, Matrix.cons_val]
          rw [← sub_eq_zero.2 e]; module) 1 (Finset.mem_univ _)
      simp only [Matrix.cons_val] at this
      linarith
  · refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by module⟩

section Regions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- The rest of the space: the points that are on none of the flats through all points `P j` but one.
For the four corners of a tetrahedron these flats are the planes through the faces, and for the three
corners of a triangle they are the lines through the sides. -/
def rest (P : Fin (n + 1) → E) : Set E :=
  {R | ∀ i, R ∉ affineSpan ℝ (P '' {i}ᶜ)}

/-- The regions: the connected components of the rest. -/
noncomputable def regions (P : Fin (n + 1) → E) : Set (Set E) :=
  (fun R => connectedComponentIn (rest P) R) '' rest P

/-- The regions are described by the signs of the weights. There are functions `c i`, the weights, so
that every point `R` is `∑ c i R • P i` with the sum `1`; the flat through all points but `P i` is
`c i = 0`; two points of the rest are in the same region exactly if their weights have the same signs;
and the lists of signs that occur in the rest are all lists with at least one positive sign. -/
def SignsDescribe (P : Fin (n + 1) → E) : Prop :=
  ∃ c : Fin (n + 1) → E → ℝ,
    (∀ R, ∑ i, c i R = 1 ∧ ∑ i, c i R • P i = R) ∧
    (∀ i R, R ∈ affineSpan ℝ (P '' {i}ᶜ) ↔ c i R = 0) ∧
    (∀ R ∈ rest P, connectedComponentIn (rest P) R =
      {S | S ∈ rest P ∧ ∀ i, 0 < c i S ↔ 0 < c i R}) ∧
    (∀ s : Fin (n + 1) → Bool, (∃ R ∈ rest P, ∀ i, 0 < c i R ↔ s i = true) ↔
      ∃ i, s i = true)

/-- In a space of dimension `n` let `n + 1` points be given that are in no smaller flat. The signs of
the weights describe the regions, and there are `2 ^ (n + 1) - 1` of them. -/
theorem count_regions (hE : Module.finrank ℝ E = n) (P : Fin (n + 1) → E)
    (hP : AffineIndependent ℝ P) :
    SignsDescribe P ∧ (regions P).ncard = 2 ^ (n + 1) - 1 := by
  classical
  let b : AffineBasis (Fin (n + 1)) ℝ E :=
    ⟨P, hP, hP.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hE])⟩
  have hsum : ∀ R, ∑ i, b.coord i R = 1 := fun R => b.sum_coord_apply_eq_one R
  have hR : ∀ R, ∑ i, b.coord i R • P i = R := fun R => b.linear_combination_coord_eq_self R
  have wall : ∀ i R, R ∈ affineSpan ℝ (P '' {i}ᶜ) ↔ b.coord i R = 0 := by
    intro i R
    constructor
    · intro h
      have hle : affineSpan ℝ (P '' {i}ᶜ) ≤
          (AffineSubspace.mk' (0 : ℝ) ⊥).comap (b.coord i) := by
        refine affineSpan_le.2 ?_
        rintro _ ⟨j, hj, rfl⟩
        have : b.coord i (P j) = 0 := b.coord_apply_ne (Ne.symm hj)
        simp [this]
      simpa using hle h
    · intro h
      have := affineCombination_mem_affineSpan_image (k := ℝ) (s := Finset.univ)
        (w := fun j => b.coord j R) (hsum R) (s' := {i}ᶜ) (fun j _ hj => by
          rw [mem_compl_iff, not_not, mem_singleton_iff] at hj
          rw [hj, h]) P
      rwa [Finset.affineCombination_eq_linear_combination _ _ _ (hsum R), hR] at this
  have mem : ∀ R, R ∈ rest P ↔ ∀ i, b.coord i R ≠ 0 := fun R =>
    forall_congr' fun i => not_congr (wall i R)
  have cont : ∀ i, Continuous (b.coord i) := fun i => continuous_barycentric_coord b i
  have comp : ∀ R ∈ rest P, connectedComponentIn (rest P) R =
      {S | S ∈ rest P ∧ ∀ i, 0 < b.coord i S ↔ 0 < b.coord i R} := by
    intro R hRr
    apply Subset.antisymm
    · intro S hS
      have hSr := connectedComponentIn_subset _ _ hS
      refine ⟨hSr, fun i => ?_⟩
      -- a coordinate that changes its sign on a connected set has a zero there
      have pre : IsPreconnected (connectedComponentIn (rest P) R) :=
        isPreconnected_connectedComponentIn
      have hRm := mem_connectedComponentIn hRr
      have no : ∀ X ∈ connectedComponentIn (rest P) R, ∀ Y ∈ connectedComponentIn (rest P) R,
          0 < b.coord i X → 0 < b.coord i Y := by
        intro X hX Y hY h
        by_contra h'
        obtain ⟨Z, hZ, h0⟩ := pre.intermediate_value hY hX (cont i).continuousOn
          ⟨not_lt.1 h', h.le⟩
        exact (mem Z).1 (connectedComponentIn_subset _ _ hZ) i h0
      exact ⟨no S hS R hRm, no R hRm S hS⟩
    · -- points with the same signs form a convex set
      have hc : Convex ℝ {S | S ∈ rest P ∧ ∀ i, 0 < b.coord i S ↔ 0 < b.coord i R} := by
        have : {S | S ∈ rest P ∧ ∀ i, 0 < b.coord i S ↔ 0 < b.coord i R} =
            ⋂ i, b.coord i ⁻¹' (if 0 < b.coord i R then Ioi 0 else Iio 0) := by
          ext S
          simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem]
          rw [← forall_and]
          refine forall_congr' fun i => ?_
          split_ifs with h
          · simp only [h, iff_true, mem_Ioi]
            exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
          · simp only [h, iff_false, mem_Iio, not_lt]
            exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩
        rw [this]
        refine convex_iInter fun i => Convex.affine_preimage _ ?_
        split_ifs
        · exact convex_Ioi 0
        · exact convex_Iio 0
      exact hc.isPreconnected.subset_connectedComponentIn ⟨hRr, fun _ => Iff.rfl⟩ fun S h => h.1
  have signs : ∀ s : Fin (n + 1) → Bool,
      (∃ R ∈ rest P, ∀ i, 0 < b.coord i R ↔ s i = true) ↔ ∃ i, s i = true := by
    intro s
    constructor
    · rintro ⟨R, -, h⟩
      by_contra hn
      push Not at hn
      have : ∑ i, b.coord i R ≤ 0 := Finset.sum_nonpos fun i _ =>
        not_lt.1 fun h0 => hn i ((h i).1 h0)
      rw [hsum R] at this
      exact absurd this (by norm_num)
    · intro hs
      -- with `p ≥ 1` positive and `q` negative signs take the weights `(1 + q) / p` and `-1`
      let p := (Finset.univ.filter fun i => s i = true).card
      let q := (Finset.univ.filter fun i => ¬ s i = true).card
      have hp : (0 : ℝ) < p := by
        obtain ⟨i, hi⟩ := hs
        exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp [hi]⟩)
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      let w : Fin (n + 1) → ℝ := fun i => if s i = true then (1 + q) / p else -1
      have hw : ∑ i, w i = 1 := by
        simp only [w, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        change (p : ℝ) * ((1 + q) / p) + (q : ℝ) * -1 = 1
        rw [mul_div_cancel₀ _ hp.ne']
        ring
      have hc : ∀ i, b.coord i (Finset.univ.affineCombination ℝ b w) = w i := fun i =>
        b.coord_apply_combination_of_mem (Finset.mem_univ i) hw
      have hpos : 0 < (1 + q : ℝ) / p := div_pos (by linarith) hp
      refine ⟨Finset.univ.affineCombination ℝ b w, (mem _).2 fun i => ?_, fun i => ?_⟩
      · rw [hc]
        by_cases h : s i = true
        · simp only [w, h, ite_true]; exact hpos.ne'
        · simp [w, h]
      · rw [hc]
        by_cases h : s i = true
        · simp only [w, h, ite_true, iff_true]; exact hpos
        · simp [w, h]
  refine ⟨⟨fun i => b.coord i, fun R => ⟨hsum R, hR R⟩, wall, comp, signs⟩, ?_⟩
  -- a region is given by its list of signs
  let g : (Fin (n + 1) → Bool) → Set E := fun s =>
    {S | S ∈ rest P ∧ ∀ i, 0 < b.coord i S ↔ s i = true}
  have himg : regions P = g '' ({fun _ => false}ᶜ : Set (Fin (n + 1) → Bool)) := by
    ext T
    constructor
    · rintro ⟨R, hRr, rfl⟩
      refine ⟨fun i => decide (0 < b.coord i R), ?_, ?_⟩
      · obtain ⟨i, hi⟩ := (signs fun i => decide (0 < b.coord i R)).1 ⟨R, hRr, by simp⟩
        intro h
        rw [mem_singleton_iff] at h
        rw [congrFun h i] at hi
        exact absurd hi (by simp)
      · simp only [comp R hRr, g, decide_eq_true_eq]
    · rintro ⟨s, hs, rfl⟩
      have : ∃ i, s i = true := by
        by_contra h
        push Not at h
        exact hs (funext fun i => by simpa using h i)
      obtain ⟨R, hRr, h⟩ := (signs s).2 this
      refine ⟨R, hRr, ?_⟩
      simp only [comp R hRr, g, h]
  have hinj : InjOn g ({fun _ => false}ᶜ : Set (Fin (n + 1) → Bool)) := by
    intro s hs s' _ e
    have : ∃ i, s i = true := by
      by_contra h
      push Not at h
      exact hs (funext fun i => by simpa using h i)
    obtain ⟨R, hRr, h⟩ := (signs s).2 this
    have h' : R ∈ g s' := e ▸ ⟨hRr, h⟩
    funext i
    exact Bool.eq_iff_iff.2 ((h i).symm.trans (h'.2 i))
  rw [himg, hinj.ncard_image, ncard_compl, ncard_singleton, Nat.card_eq_fintype_card]
  simp

end Regions

/-- Drill `dev.geo.between.hull.the-dog-is-home/how-many-regions`. For every tetrahedron of a real space
of dimension `3` the planes through the faces divide the rest into `15` regions, and for every triangle
of a real plane the lines through the sides divide the rest into `7`. A region is a connected component
of the rest. Each region belongs to one list of signs of the weights, and all lists occur but the one
with only negative signs (`SignsDescribe`). The two numbers are `2⁴ - 1` and `2³ - 1`. -/
theorem how_many_regions :
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], Module.finrank ℝ E = 3 →
      ∀ P : Fin 4 → E, AffineIndependent ℝ P → (regions P).ncard = 15 ∧ SignsDescribe P) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], Module.finrank ℝ E = 2 →
      ∀ P : Fin 3 → E, AffineIndependent ℝ P → (regions P).ncard = 7 ∧ SignsDescribe P) ∧
    2 ^ 4 - 1 = 15 ∧ 2 ^ 3 - 1 = 7 := by
  refine ⟨fun E _ _ hE P hP => ?_, fun E _ _ hE P hP => ?_, by norm_num, by norm_num⟩
  · have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    obtain ⟨hs, h⟩ := count_regions hE P hP
    exact ⟨by simpa using h, hs⟩
  · have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    obtain ⟨hs, h⟩ := count_regions hE P hP
    exact ⟨by simpa using h, hs⟩

end Arche.Drills.Items.TheDogIsHome
