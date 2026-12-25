import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhereDidItGo.Claim8

/-!
Certificate for the claim `m8` of `dev.geo.affine.lines.where-did-it-go`, the problem "Only one
line".
-/

theorem cube_bijective : Function.Bijective fun x : ℝ => x ^ 3 := by
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective, fun y => ?_⟩
  have h1 : (-(|y| + 1)) ^ 3 ≤ y := by
    nlinarith [neg_abs_le y, abs_nonneg y, mul_nonneg (abs_nonneg y) (abs_nonneg y),
      mul_nonneg (abs_nonneg y) (mul_nonneg (abs_nonneg y) (abs_nonneg y))]
  have h2 : y ≤ (|y| + 1) ^ 3 := by
    nlinarith [le_abs_self y, abs_nonneg y, mul_nonneg (abs_nonneg y) (abs_nonneg y),
      mul_nonneg (abs_nonneg y) (mul_nonneg (abs_nonneg y) (abs_nonneg y))]
  exact mem_range_of_exists_le_of_exists_ge (continuous_pow 3) ⟨_, h1⟩ ⟨_, h2⟩

/-- A map that respects sums and sends 1 to 1 leaves all rational numbers in their places. -/
theorem fix_rat {h : ℝ → ℝ} (hadd : ∀ x y, h (x + y) = h x + h y) (h1 : h 1 = 1) (r : ℚ) :
    h r = r := by
  have := map_rat_smul (AddMonoidHom.mk' h hadd) r (1 : ℝ)
  simpa [h1, Rat.smul_def] using this

/-- The normalised case: `h` respects midpoints and the order, `h(0) = 0` and `h(1) = 1`. -/
theorem normalised {h : ℝ → ℝ} (hm : StrictMono h)
    (hmid : ∀ x y, h ((x + y) / 2) = (h x + h y) / 2) (h0 : h 0 = 0) (h1 : h 1 = 1) (a : ℝ) :
    h a = a := by
  have hadd : ∀ x y, h (x + y) = h x + h y := by
    intro x y
    have h2 := hmid (x + y) 0
    rw [add_zero, h0, add_zero, hmid] at h2
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have h3 := hm hr2
    rw [fix_rat hadd h1] at h3
    exact lt_asymm hr1 h3
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have h3 := hm hr1
    rw [fix_rat hadd h1] at h3
    exact lt_asymm hr2 h3

/-- The claim `m8`. -/
theorem certificate :
    -- `x ↦ x³` is a bijection of `ℝ` and not of the form `a x + b`
    (Function.Bijective fun x : ℝ => x ^ 3) ∧
    (¬ ∃ a b : ℝ, ∀ x : ℝ, x ^ 3 = a * x + b) ∧
    -- a strictly increasing function that respects midpoints is of the form `a x + b` with `a > 0`
    (∀ f : ℝ → ℝ, (∀ x y, x < y → f x < f y) → (∀ x y, f ((x + y) / 2) = (f x + f y) / 2) →
      ∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b) := by
  refine ⟨cube_bijective, ?_, fun f hf hmid => ?_⟩
  · rintro ⟨a, b, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num at h0 h1 h2
    linarith
  · have hd : 0 < f 1 - f 0 := sub_pos.2 (hf 0 1 one_pos)
    refine ⟨f 1 - f 0, f 0, hd, fun x => ?_⟩
    have key := normalised (h := fun x => (f x - f 0) / (f 1 - f 0))
      (fun x y hxy => by
        have := hf x y hxy
        exact div_lt_div_of_pos_right (by linarith) hd)
      (fun x y => by
        rw [hmid]
        ring)
      (by simp) (div_self hd.ne') x
    have h2 : (f x - f 0) / (f 1 - f 0) = x := key
    rw [div_eq_iff hd.ne'] at h2
    linarith

end Arche.Developments.WhereDidItGo.Claim8
