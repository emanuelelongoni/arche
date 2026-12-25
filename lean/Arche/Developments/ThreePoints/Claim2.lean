import Arche.Developments.ThreePoints.Shared

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.affine.determined.three-points`: the coin on the
photograph and on the plan. `IsTriple A B C P a b c` says that `a + b + c = 1` and
`P = aA + bB + cC`.
-/

open PointsWithoutOrigin.Claim4 (OnOneLine IsTriple triple_iff)
open Lessons.First.G1Affine.Frames Shared

/-- The map from the plan to the photograph. -/
noncomputable def photograph (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 + p.1 + 1 / 2 * p.2, 1 + 1 / 2 * p.1 + p.2)

/-- Its linear part. -/
noncomputable def linearPart : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 + 1 / 2 * v.2, 1 / 2 * v.1 + v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' r v := by ext <;> simp <;> ring

theorem photograph_linear : HasLinearPart photograph linearPart := by
  intro P v
  ext <;> simp [photograph, linearPart] <;> ring

/-- The three corners of the plan are not on one line. -/
theorem plan_corners : ¬ OnOneLine ℝ ((0, 0) : ℝ × ℝ) (6, 0) (0, 4) := by
  rw [onOneLine_iff (by simp)]
  rintro ⟨t, ht⟩
  simp at ht

/-- The claim `m2`. -/
theorem certificate :
    -- `(5,4) = 1/6 (2,1) + 1/3 (8,4) + 1/2 (4,5)`, with the sum of weights 1, and this is the only
    -- such triple
    (∀ a b c : ℝ, (a + b + c = 1 ∧
      ((5, 4) : ℝ × ℝ) = a • (2, 1) + b • (8, 4) + c • (4, 5)) ↔
        a = 1 / 6 ∧ b = 1 / 3 ∧ c = 1 / 2) ∧
    -- `1/6 (0,0) + 1/3 (6,0) + 1/2 (0,4) = (2,2)`
    (1 / 6 : ℝ) • ((0, 0) : ℝ × ℝ) + (1 / 3 : ℝ) • (6, 0) + (1 / 2 : ℝ) • (0, 4) = (2, 2) ∧
    -- these are averages in the sense of the reading
    IsTriple ((2, 1) : ℝ × ℝ) (8, 4) (4, 5) (5, 4) (1 / 6 : ℝ) (1 / 3) (1 / 2) ∧
    IsTriple ((0, 0) : ℝ × ℝ) (6, 0) (0, 4) (2, 2) (1 / 6 : ℝ) (1 / 3) (1 / 2) ∧
    -- the only affine map with the three given values is `f(x,y) = (2 + x + y/2, 1 + x/2 + y)`
    (∀ f : ℝ × ℝ → ℝ × ℝ,
      (IsAffine ℝ f ∧ f (0, 0) = (2, 1) ∧ f (6, 0) = (8, 4) ∧ f (0, 4) = (4, 5)) ↔
        ∀ x y : ℝ, f (x, y) = (2 + x + y / 2, 1 + x / 2 + y)) ∧
    -- its linear part sends `(6,0)` to `(6,3)` and `(0,4)` to `(2,4)`
    (∀ (f : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ),
      (∀ x y : ℝ, f (x, y) = (2 + x + y / 2, 1 + x / 2 + y)) → HasLinearPart f L →
        L (6, 0) = (6, 3) ∧ L (0, 4) = (2, 4)) := by
  have form : ∀ f : ℝ × ℝ → ℝ × ℝ,
      (∀ x y : ℝ, f (x, y) = (2 + x + y / 2, 1 + x / 2 + y)) ↔ f = photograph := by
    intro f
    constructor
    · intro h
      funext ⟨x, y⟩
      rw [h]
      ext <;> simp [photograph] <;> ring
    · rintro rfl x y
      ext <;> simp [photograph] <;> ring
  have vals : photograph (0, 0) = (2, 1) ∧ photograph (6, 0) = (8, 4) ∧
      photograph (0, 4) = (4, 5) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> norm_num [photograph]
  refine ⟨fun a b c => ⟨?_, ?_⟩, by ext <;> norm_num, ?_, ?_, fun f => ?_, fun f L hf hL => ?_⟩
  · rintro ⟨h1, h2⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h2
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h2.1, h2.2]
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by norm_num, by ext <;> norm_num⟩
  · exact triple_iff.2 ⟨by norm_num, by ext <;> norm_num⟩
  · exact triple_iff.2 ⟨by norm_num, by ext <;> norm_num⟩
  · rw [form]
    constructor
    · intro h
      exact (three_images (by simp) plan_corners _ _ _).unique h
        ⟨⟨_, photograph_linear⟩, vals⟩
    · rintro rfl
      exact ⟨⟨_, photograph_linear⟩, vals⟩
  · have hv : ∀ v, L v = f (v + (0, 0)) - f (0, 0) := fun v => by
      have h := hL (0, 0) v
      simp only [vadd_eq_add] at h
      rw [h, add_sub_cancel_right]
    rw [hv, hv]
    constructor <;> ext <;> norm_num [hf]

end Arche.Developments.ThreePoints.Claim2
