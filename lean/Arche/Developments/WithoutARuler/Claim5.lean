import Arche.Lessons.First.G1Affine.Thales

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.geo.affine.thales.without-a-ruler`, stated in the section
"Equal ratios, and no parallels". The two fences are those of `geo.affine.false-thales.witness`.

`AffineMap.lineMap A B t` is the point `A + t (B - A)`, that is, `(1 - t) A + t B`.
-/

namespace Arche.Developments.WithoutARuler.Claim5

open Lessons.First.G1Affine.Thales

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

theorem third (A B A' B' : X) (t : K) :
    (AffineMap.lineMap A' B' t -ᵥ AffineMap.lineMap A B t : V) =
      (1 - t) • (A' -ᵥ A) + t • (B' -ᵥ B) :=
  third_shift (AffineMap.lineMap_vsub_left A B t) (AffineMap.lineMap_vsub_left A' B' t)

/-- If `z = a x + b y` with `b ≠ 0`, then `y` is a multiple of `d` when `x` and `z` are. -/
theorem solve {a b : K} (hb : b ≠ 0) {x y z d : V} (h : z = a • x + b • y)
    (hx : ∃ r : K, x = r • d) (hz : ∃ r : K, z = r • d) : ∃ r : K, y = r • d := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hz
  refine ⟨b⁻¹ * (q - a * p), ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ hb, sub_smul, h]
  module

end

/-- The claim `m5`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- in each row the second point is the midpoint of the others
    (midpoint ℝ ((0, 0) : ℝ × ℝ) (2, 0) = (1, 0) ∧ midpoint ℝ ((0, 1) : ℝ × ℝ) (4, 1) = (2, 1)) ∧
    -- the rows lie on two different lines with the same direction
    (∃ l l' : AffineSubspace ℝ (ℝ × ℝ), IsLine l ∧ IsLine l' ∧ l ≠ l' ∧
      l.direction = l'.direction ∧ ((0, 0) ∈ l ∧ (1, 0) ∈ l ∧ (2, 0) ∈ l) ∧
      ((0, 1) ∈ l' ∧ (2, 1) ∈ l' ∧ (4, 1) ∈ l')) ∧
    -- the strings are the shifts `(0, 1)`, `(1, 1)`, `(2, 1)`
    ((0, 1) - (0, 0) = ((0, 1) : ℝ × ℝ) ∧ (2, 1) - (1, 0) = ((1, 1) : ℝ × ℝ) ∧
      (4, 1) - (2, 0) = ((2, 1) : ℝ × ℝ)) ∧
    -- no two of them are parallel
    (¬ Par (line[ℝ, ((0, 0) : ℝ × ℝ), (0, 1)]) (line[ℝ, ((1, 0) : ℝ × ℝ), (2, 1)]) ∧
      ¬ Par (line[ℝ, ((0, 0) : ℝ × ℝ), (0, 1)]) (line[ℝ, ((2, 0) : ℝ × ℝ), (4, 1)]) ∧
      ¬ Par (line[ℝ, ((1, 0) : ℝ × ℝ), (2, 1)]) (line[ℝ, ((2, 0) : ℝ × ℝ), (4, 1)])) ∧
    -- the third string in any affine space
    (∀ (A B C A' B' C' : X) (t : K), C = AffineMap.lineMap A B t → C' = AffineMap.lineMap A' B' t →
      (C' -ᵥ C : V) = (1 - t) • (A' -ᵥ A) + t • (B' -ᵥ B) ∧
      ∀ d : V,
        ((∃ r : K, A' -ᵥ A = r • d) → (∃ r : K, B' -ᵥ B = r • d) → ∃ r : K, C' -ᵥ C = r • d) ∧
        (t ≠ 0 → (∃ r : K, A' -ᵥ A = r • d) → (∃ r : K, C' -ᵥ C = r • d) →
          ∃ r : K, B' -ᵥ B = r • d) ∧
        (t ≠ 1 → (∃ r : K, B' -ᵥ B = r • d) → (∃ r : K, C' -ᵥ C = r • d) →
          ∃ r : K, A' -ᵥ A = r • d)) := by
  refine ⟨⟨?_, ?_⟩, ⟨line[ℝ, ((0, 0) : ℝ × ℝ), (1, 0)], line[ℝ, ((0, 1) : ℝ × ℝ), (2, 1)],
    isLine_line (by simp), isLine_line (by simp), ?_, ?_,
    ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _, mem_line.2 ⟨2, by simp⟩⟩,
    ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _,
      mem_line.2 ⟨2, by norm_num⟩⟩⟩, ⟨by norm_num, by norm_num, by norm_num⟩, rulers.2.2, ?_⟩
  · rw [midpoint_eq_smul_add]; norm_num
  · rw [midpoint_eq_smul_add]; norm_num
  · intro e
    have h : ((0, 1) : ℝ × ℝ) ∈ line[ℝ, ((0, 0) : ℝ × ℝ), (1, 0)] :=
      e ▸ left_mem_affineSpan_pair ℝ _ _
    obtain ⟨r, hr⟩ := mem_line.1 h
    simpa using congrArg Prod.snd hr
  · rw [direction_line, direction_line,
      show ((2, 1) : ℝ × ℝ) -ᵥ (0, 1) = (2 : ℝ) • (((1, 0) : ℝ × ℝ) -ᵥ (0, 0)) by simp,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ two_ne_zero)]
  · rintro A B C A' B' C' t rfl rfl
    have h := third A B A' B' t
    refine ⟨h, fun d => ⟨?_, fun ht => solve ht h,
      fun ht => solve (sub_ne_zero.2 ht.symm) (h.trans (add_comm _ _))⟩⟩
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨(1 - t) * p + t * q, by rw [h, hp, hq]; module⟩

end Arche.Developments.WithoutARuler.Claim5
