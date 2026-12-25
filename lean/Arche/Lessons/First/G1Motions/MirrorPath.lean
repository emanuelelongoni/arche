import Arche.Lessons.First.G1Motions.Bisector
import Mathlib.Analysis.Normed.Affine.Convex

set_option autoImplicit false

/-!
The shortest way that touches a line (`x.geo.motions.mirror-path.solution`).

Euclidean spaces and reflections are those of `Bisector.lean`. The segment `[A, B]` is Mathlib's
`affineSegment ℝ A B`, the set of the points `A + t (B - A)` with `0 ≤ t ≤ 1`.
-/

namespace Arche.Lessons.First.G1Motions.MirrorPath

open Module Bisector
open Arche.Lessons.First.G1Affine.Meet (flat self_mem_flat)

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- `A` and `B` lie on the same open side of the hyperplane `H`: `H` is the set of zeros of an affine
function `f` that is not constant, and `f(A)` and `f(B)` are both positive or both negative
(`geo.between.sides`). -/
def SameSide (H : Set X) (A B : X) : Prop :=
  ∃ f : X →ᵃ[ℝ] ℝ, (¬ ∃ c, ∀ P, f P = c) ∧ H = {P | f P = 0} ∧
    ((0 < f A ∧ 0 < f B) ∨ (f A < 0 ∧ f B < 0))

/-- The sides can be seen from the function `n · (P - M)`: any other affine function with the same
zeros is a multiple of it. -/
theorem SameSide.height {n : V} (hn : n ≠ 0) {M A B : X} (h : SameSide (mirror n M) A B) :
    0 < ⟪n, A -ᵥ M⟫ * ⟪n, B -ᵥ M⟫ := by
  obtain ⟨f, -, hf, hAB⟩ := h
  have h0 := inner_self_ne hn
  have hM : f M = 0 := hf.subset (show ⟪n, M -ᵥ M⟫ = 0 by simp)
  have lin : ∀ P : X, f P = f.linear (P -ᵥ M) := fun P => by
    conv_lhs => rw [← vsub_vadd P M, f.map_vadd, hM, vadd_eq_add, add_zero]
  have mult : ∀ P : X, f P = ⟪n, P -ᵥ M⟫ * (f.linear n / ⟪n, n⟫) := fun P => by
    -- `P - M` minus its part along `n` is a shift inside the mirror
    set v := (P -ᵥ M) - (⟪n, P -ᵥ M⟫ / ⟪n, n⟫) • n with hv
    have h1 : v +ᵥ M ∈ mirror n M := by
      rw [mirror, Set.mem_ofPred_eq, vadd_vsub, hv, inner_sub_right, inner_smul_right]
      field_simp; ring
    have h2 : f (v +ᵥ M) = 0 := hf.subset h1
    rw [lin, vadd_vsub, hv, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
    rw [lin, h2]; ring
  have hpos : 0 < f A * f B := by
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [mul_pos h1 h2, mul_pos_of_neg_of_neg h1 h2]
  rw [mult A, mult B, mul_mul_mul_comm] at hpos
  exact pos_of_mul_pos_left hpos (mul_self_nonneg _)

/-- Step 1: for a point `P` of the mirror `|PB| = |PB'|`, so `|AP| + |PB| ≥ |AB'|`. -/
theorem mirror_image {n : V} (hn : n ≠ 0) (M A B : X) {P : X} (hP : P ∈ mirror n M) :
    dist P B = dist P (reflect n M B) ∧ dist A (reflect n M B) ≤ dist A P + dist P B := by
  have h : dist P B = dist P (reflect n M B) := by
    conv_rhs => rw [← (reflect_eq_iff hn M P).2 hP, (isometry_reflect hn M).dist_eq]
  exact ⟨h, h ▸ dist_triangle A P _⟩

/-- Step 2, the crossing (`geo.between.crossing`): if the values of `n · (P - M)` at `A` and `C` have
different signs, the segment `[A, C]` meets the mirror in exactly one point. -/
theorem crossing {n : V} {M A C : X} (h : ⟪n, A -ᵥ M⟫ * ⟪n, C -ᵥ M⟫ < 0) :
    ∃ P₀, mirror n M ∩ affineSegment ℝ A C = {P₀} := by
  set a := ⟪n, A -ᵥ M⟫ with ha
  set c := ⟪n, C -ᵥ M⟫ with hc
  have hac : a - c ≠ 0 := fun h0 => by
    rw [sub_eq_zero.1 h0] at h
    exact absurd h (not_lt.2 (mul_self_nonneg c))
  have val : ∀ t : ℝ, ⟪n, AffineMap.lineMap A C t -ᵥ M⟫ = a - t * (a - c) := fun t => by
    have := (Bisector.height n M).apply_lineMap A C t
    rw [height_apply, height_apply, height_apply, ← ha, ← hc] at this
    rw [this, AffineMap.lineMap_apply]; simp; ring
  have hzero : a - a / (a - c) * (a - c) = 0 := by rw [div_mul_cancel₀ _ hac, sub_self]
  refine ⟨AffineMap.lineMap A C (a / (a - c)), Set.eq_singleton_iff_unique_mem.2
    ⟨⟨(val _).trans hzero, _, ?_, rfl⟩, ?_⟩⟩
  · rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_nonneg h1.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_nonneg_of_nonpos h1.le (by linarith),
        (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
  · rintro _ ⟨hP, t, -, rfl⟩
    have h1 : a - t * (a - c) = 0 := (val t).symm.trans hP
    rw [eq_div_of_mul_eq hac (sub_eq_zero.1 h1).symm]

/-- Step 3, the vectors: if `|v + w| = |v| + |w|`, then `|w| v = |v| w`. -/
theorem same_direction {v w : V} (h : ‖v + w‖ = ‖v‖ + ‖w‖) : ‖w‖ • v = ‖v‖ • w := by
  have h1 : ⟪v, w⟫ = ‖v‖ * ‖w‖ := by
    have := norm_add_sq_real v w
    rw [h] at this
    linarith [add_sq ‖v‖ ‖w‖]
  have h2 : ‖‖w‖ • v - ‖v‖ • w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, h1, norm_smul, norm_smul,
      norm_norm, norm_norm]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

theorem vectors {A P C : X} (h : dist A P + dist P C = dist A C) :
    ‖C -ᵥ P‖ • (P -ᵥ A) = ‖P -ᵥ A‖ • (C -ᵥ P) := by
  refine same_direction ?_
  rw [add_comm (P -ᵥ A), vsub_add_vsub_cancel, ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V,
    ← dist_eq_norm_vsub V, dist_comm C A, dist_comm P A, dist_comm C P, h]

/-- Step 3: a point `P ≠ A` with `|AP| + |PC| = |AC|` lies on the segment `[A, C]`. With `v = P - A`,
`w = C - P` and `μ = |w| / |v|` we have `C - A = (1 + μ) v`. -/
theorem on_segment {A P C : X} (hPA : P ≠ A) (h : dist A P + dist P C = dist A C) :
    P ∈ affineSegment ℝ A C := by
  have hv : 0 < ‖P -ᵥ A‖ := norm_pos_iff.2 (vsub_ne_zero.2 hPA)
  set μ := ‖C -ᵥ P‖ / ‖P -ᵥ A‖ with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (norm_nonneg _) hv.le
  have hw : C -ᵥ P = μ • (P -ᵥ A) := by
    rw [hμ, div_eq_inv_mul, mul_smul, vectors h, smul_smul, inv_mul_cancel₀ hv.ne', one_smul]
  have hCA : C -ᵥ A = (1 + μ) • (P -ᵥ A) := by
    rw [← vsub_add_vsub_cancel C P A, hw]; module
  refine ⟨(1 + μ)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  rw [AffineMap.lineMap_apply, hCA, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, vsub_vadd]

/-- **x.geo.motions.mirror-path.solution.** Let `ℓ = Q + U` be a line in a Euclidean plane, and let
`A` and `B` be points on the same side of `ℓ`. -/
theorem mirror_path (hV : finrank ℝ V = 2) (Q : X) (U : Submodule ℝ V) (hU : finrank ℝ U = 1)
    {A B : X} (hAB : SameSide (flat Q U) A B) :
    -- there is a reflection `s` in `ℓ`; let `B' = s(B)`
    (∃ s : X → X, IsReflectionIn s (flat Q U)) ∧
    ∀ s : X → X, IsReflectionIn s (flat Q U) →
      -- `ℓ` and the segment from `A` to `B'` have exactly one common point `P₀`
      ∃ P₀, flat Q U ∩ affineSegment ℝ A (s B) = {P₀} ∧
        -- `P₀` is the only point of `ℓ` for which `|AP| + |PB|` is as small as possible
        (∀ P ∈ flat Q U,
          (∀ R ∈ flat Q U, dist A P + dist P B ≤ dist A R + dist R B) ↔ P = P₀) ∧
        -- the smallest value is `|AB'|`
        dist A P₀ + dist P₀ B = dist A (s B) ∧
        -- the remark: the two parts of the way make equal angles with `ℓ`; that is, `P₀ - A` and
        -- `B - P₀`, divided by their lengths, have equal inner products with each vector of `ℓ`
        A ≠ P₀ ∧ B ≠ P₀ ∧ ∀ u ∈ U, ⟪u, P₀ -ᵥ A⟫ / ‖P₀ -ᵥ A‖ = ⟪u, B -ᵥ P₀⟫ / ‖B -ᵥ P₀‖ := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  refine ⟨exists_reflection Q (by omega), ?_⟩
  rintro s ⟨n, M, hn, hℓ, rfl⟩
  rw [hℓ] at hAB ⊢
  have hpos := hAB.height hn
  -- `A` and `B` are not on the line, and `B'` is on the other side
  have hAℓ : A ∉ mirror n M := fun h => by
    rw [show ⟪n, A -ᵥ M⟫ = 0 from h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hBℓ : B ∉ mirror n M := fun h => by
    rw [show ⟪n, B -ᵥ M⟫ = 0 from h, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨P₀, h₀⟩ := crossing (n := n) (M := M) (A := A) (C := reflect n M B)
    (by rw [inner_reflect hn]; linarith)
  obtain ⟨hP₀, hseg⟩ : P₀ ∈ mirror n M ∩ affineSegment ℝ A (reflect n M B) := h₀ ▸ rfl
  have hAP₀ : A ≠ P₀ := fun h => hAℓ (h ▸ hP₀)
  have hBP₀ : B ≠ P₀ := fun h => hBℓ (h ▸ hP₀)
  -- equality for `P₀`, which lies on the segment
  have hseg' : dist A P₀ + dist P₀ (reflect n M B) = dist A (reflect n M B) := Wbtw.dist_add_dist hseg
  have hmin : dist A P₀ + dist P₀ B = dist A (reflect n M B) := by
    rw [(mirror_image hn M A B hP₀).1, hseg']
  refine ⟨P₀, h₀, fun P hP => ⟨fun h => ?_, ?_⟩, hmin, hAP₀, hBP₀, fun u hu => ?_⟩
  · have h1 : dist A P + dist P (reflect n M B) = dist A (reflect n M B) := by
      rw [← (mirror_image hn M A B hP).1]
      exact le_antisymm ((h P₀ hP₀).trans_eq hmin) (mirror_image hn M A B hP).2
    have h2 : P ∈ mirror n M ∩ affineSegment ℝ A (reflect n M B) :=
      ⟨hP, on_segment (fun h => hAℓ (h ▸ hP)) h1⟩
    rwa [h₀] at h2
  · rintro rfl R hR
    exact hmin.trans_le (mirror_image hn M A B hR).2
  · have hnu : ⟪u, n⟫ = 0 := by
      have h1 : u +ᵥ Q ∈ mirror n M := hℓ ▸ ⟨u, hu, rfl⟩
      have h2 : ⟪n, Q -ᵥ M⟫ = 0 := (hℓ ▸ self_mem_flat Q U : Q ∈ mirror n M)
      rw [mirror, Set.mem_ofPred_eq, vadd_vsub_assoc, inner_add_right, h2, add_zero] at h1
      rw [real_inner_comm, h1]
    have h1 := congrArg (inner ℝ u) (vectors hseg')
    have h2 : ‖reflect n M B -ᵥ P₀‖ = ‖B -ᵥ P₀‖ := by
      rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, dist_comm, dist_comm B,
        (mirror_image hn M A B hP₀).1]
    have h3 : ⟪u, reflect n M B -ᵥ P₀⟫ = ⟪u, B -ᵥ P₀⟫ := by
      rw [reflect, vadd_vsub_assoc, inner_add_right, inner_smul_right, hnu, mul_zero, zero_add]
    rw [inner_smul_right, inner_smul_right, h2, h3] at h1
    have e1 : ‖P₀ -ᵥ A‖ ≠ 0 := norm_ne_zero_iff.2 (vsub_ne_zero.2 hAP₀.symm)
    have e2 : ‖B -ᵥ P₀‖ ≠ 0 := norm_ne_zero_iff.2 (vsub_ne_zero.2 hBP₀)
    rw [div_eq_div_iff e1 e2]
    linarith

end Arche.Lessons.First.G1Motions.MirrorPath
