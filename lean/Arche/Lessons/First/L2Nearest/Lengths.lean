import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Lengths and inner products: the inequality of Cauchy and Schwarz, polarisation, and a length
that does not come from an inner product.

The bracket is linear in its first argument, as in the prose. In Mathlib the inner product is linear
in the second argument. Mathlib's spaces carry the triangle inequality for the norm as an axiom of
normed groups; it is not used here, and neither are Mathlib's inequality of Cauchy and Schwarz,
its parallelogram law or its polarisation identities. -/

namespace Arche.Lessons.First.L2Nearest.Lengths
open RCLike

/-- Step 2. If `w ≠ 0`, then `v` and `w` are dependent exactly when `v = c w` for some number `c`. -/
lemma dependent_iff (𝕜 : Type*) {V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (v : V) {w : V} (hw : w ≠ 0) :
    ¬ LinearIndependent 𝕜 ![v, w] ↔ ∃ c : 𝕜, v = c • w := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro dep
    push Not at dep
    obtain ⟨s, t, rel, nz⟩ := dep
    have hs : s ≠ 0 := by
      intro hs
      rw [hs, zero_smul, zero_add] at rel
      exact nz hs ((smul_eq_zero.mp rel).resolve_right hw)
    refine ⟨-(s⁻¹ * t), ?_⟩
    rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left rel, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  · rintro ⟨c, rfl⟩ h
    exact one_ne_zero (h 1 (-c) (by module)).1

section General
variable (𝕜 : Type*) {V W : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- The inner product of the prose, linear in the first argument. -/
def br (v w : V) : 𝕜 := inner 𝕜 w v

/-- Numbers move out of the first place unchanged and out of the second place conjugated. -/
lemma br_smul (a : 𝕜) (v w : V) :
    br 𝕜 (a • v) w = a * br 𝕜 v w ∧ br 𝕜 v (a • w) = star a * br 𝕜 v w :=
  ⟨inner_smul_right _ _ _, inner_smul_left _ _ _⟩

lemma br_self (v : V) : br 𝕜 v v = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
  rw [br, inner_self_eq_norm_sq_to_K]; norm_cast

/-- The square of the length of a sum, expanded. -/
lemma sq_add (v w : V) : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + 2 * re (br 𝕜 v w) + ‖w‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := 𝕜), inner_re_symm, br]

/-- The square of the length of a difference, expanded. -/
lemma sq_sub (v w : V) : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * re (br 𝕜 v w) + ‖w‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm, br]

/-- The rule of Pythagoras. -/
lemma pythagoras {v w : V} (h : br 𝕜 v w = 0) : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [sq_add 𝕜, h, map_zero]; ring

/-! ### The inequality of Cauchy and Schwarz -/

/-- The number `a` of step 1. -/
noncomputable def coeff (v w : V) : 𝕜 := br 𝕜 v w / ((‖w‖ ^ 2 : ℝ) : 𝕜)

/-- Step 1. The vector `r = v - a w` is perpendicular to `w`, and the squares of the lengths add. -/
lemma split (v : V) {w : V} (hw : w ≠ 0) :
    br 𝕜 (v - coeff 𝕜 v w • w) w = 0 ∧
      ‖v‖ ^ 2 = ‖br 𝕜 v w‖ ^ 2 / ‖w‖ ^ 2 + ‖v - coeff 𝕜 v w • w‖ ^ 2 := by
  have pos : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have posK : ((‖w‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast pow_ne_zero 2 pos
  have perp : br 𝕜 (v - coeff 𝕜 v w • w) w = 0 := by
    have : br 𝕜 (v - coeff 𝕜 v w • w) w = br 𝕜 v w - br 𝕜 (coeff 𝕜 v w • w) w :=
      inner_sub_right _ _ _
    rw [this, (br_smul 𝕜 _ _ _).1, br_self, coeff, div_mul_cancel₀ _ posK, sub_self]
  refine ⟨perp, ?_⟩
  have perp' : br 𝕜 (v - coeff 𝕜 v w • w) (coeff 𝕜 v w • w) = 0 := by
    rw [(br_smul 𝕜 _ _ _).2, perp, mul_zero]
  have sum := pythagoras 𝕜 perp'
  rw [sub_add_cancel] at sum
  have size : ‖coeff 𝕜 v w • w‖ ^ 2 = ‖br 𝕜 v w‖ ^ 2 / ‖w‖ ^ 2 := by
    rw [norm_smul, coeff, norm_div, norm_ofReal, abs_of_nonneg (by positivity)]
    field_simp
  rw [sum, size, add_comm]

/-- Step 1. The inequality. -/
lemma bound (v w : V) : ‖br 𝕜 v w‖ ≤ ‖v‖ * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp [br]
  have pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h := (split 𝕜 v hw).2
  have le : ‖br 𝕜 v w‖ ^ 2 / ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [div_le_iff₀ (by positivity), ← mul_pow] at le
  exact le_of_sq_le_sq le (by positivity)

/-- Step 2. For `w ≠ 0` equality holds exactly when nothing is left. -/
lemma equal_iff_rest (v : V) {w : V} (hw : w ≠ 0) :
    ‖br 𝕜 v w‖ = ‖v‖ * ‖w‖ ↔ v - coeff 𝕜 v w • w = 0 := by
  have pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h := (split 𝕜 v hw).2
  rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖v - _‖),
    ← sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖v‖ * ‖w‖), mul_pow,
    ← div_eq_iff (by positivity : ‖w‖ ^ 2 ≠ 0)]
  constructor <;> intro e <;> linarith

/-- Step 2. Equality holds exactly when `v` and `w` are dependent. -/
lemma equal_iff (v w : V) :
    ‖br 𝕜 v w‖ = ‖v‖ * ‖w‖ ↔ ¬ LinearIndependent 𝕜 ![v, w] := by
  by_cases hw : w = 0
  · subst hw
    refine iff_of_true (by simp [br]) fun h => ?_
    exact h.ne_zero 1 rfl
  rw [equal_iff_rest 𝕜 v hw, dependent_iff 𝕜 v hw]
  constructor
  · exact fun r => ⟨coeff 𝕜 v w, sub_eq_zero.mp r⟩
  · rintro ⟨c, hc⟩
    -- then `a = c`
    have posK : ((‖w‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have ha : coeff 𝕜 v w = c := by
      rw [coeff, hc, (br_smul 𝕜 _ _ _).1, br_self, mul_div_cancel_right₀ _ posK]
    rw [ha, hc, sub_self]

include 𝕜 in
/-- Step 3. The length of a sum. -/
lemma triangle (v w : V) : ‖v + w‖ ≤ ‖v‖ + ‖w‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + 2 * re (br 𝕜 v w) + ‖w‖ ^ 2 := sq_add 𝕜 v w
    _ ≤ ‖v‖ ^ 2 + 2 * (‖v‖ * ‖w‖) + ‖w‖ ^ 2 := by
        have := (re_le_norm (br 𝕜 v w)).trans (bound 𝕜 v w)
        linarith
    _ = (‖v‖ + ‖w‖) ^ 2 := by ring

/-- lin.nearest.cauchy-schwarz.proof. Parts (a), (b) and (c), over the real or the complex numbers. -/
theorem cauchy_schwarz :
    (∀ v w : V, ‖br 𝕜 v w‖ ≤ ‖v‖ * ‖w‖ ∧
      (‖br 𝕜 v w‖ = ‖v‖ * ‖w‖ ↔ ¬ LinearIndependent 𝕜 ![v, w])) ∧
    (∀ v w : V, ‖v + w‖ ≤ ‖v‖ + ‖w‖) ∧
    (∀ u v w : V, ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖) := by
  refine ⟨fun v w => ⟨bound 𝕜 v w, equal_iff 𝕜 v w⟩, triangle 𝕜, fun u v w => ?_⟩
  have h := triangle 𝕜 (u - v) (v - w)
  rwa [sub_add_sub_cancel] at h

/-! ### Polarisation -/

include 𝕜 in
/-- Step 1. Add the two expansions. -/
lemma parallelogram (v w : V) :
    ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  rw [sq_add 𝕜, sq_sub 𝕜]; ring

/-- Step 2. Subtract the two expansions. -/
lemma four_re (v w : V) : ‖v + w‖ ^ 2 - ‖v - w‖ ^ 2 = 4 * re (br 𝕜 v w) := by
  rw [sq_add 𝕜, sq_sub 𝕜]; ring

end General

section Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Step 2 over the real numbers. -/
lemma formula_real (v w : V) : 4 * br ℝ v w = ‖v + w‖ ^ 2 - ‖v - w‖ ^ 2 :=
  (four_re ℝ v w).symm

end Real

section Complex
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Step 2 over the complex numbers: put `i w` in the place of `w`. -/
lemma four_im (v w : V) :
    ‖v + Complex.I • w‖ ^ 2 - ‖v - Complex.I • w‖ ^ 2 = 4 * (br ℂ v w).im := by
  have turn : br ℂ v (Complex.I • w) = -Complex.I * br ℂ v w := by
    rw [(br_smul ℂ _ _ _).2]; simp
  rw [four_re ℂ, turn]
  simp

lemma formula_complex (v w : V) :
    4 * br ℂ v w = ((‖v + w‖ ^ 2 : ℝ) : ℂ) - ((‖v - w‖ ^ 2 : ℝ) : ℂ)
      + Complex.I * ((‖v + Complex.I • w‖ ^ 2 : ℝ) : ℂ)
      - Complex.I * ((‖v - Complex.I • w‖ ^ 2 : ℝ) : ℂ) := by
  have first := congrArg (fun x : ℝ => (x : ℂ)) (four_re ℂ v w)
  have second := congrArg (fun x : ℝ => (x : ℂ)) (four_im v w)
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at first second
  linear_combination -first - Complex.I * second - 4 * Complex.re_add_im (br ℂ v w)

end Complex

/-- lin.nearest.polarisation.proof. Parts (a), (b) and (c), first over the real numbers and then over
the complex numbers. -/
theorem polarisation :
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V],
      (∀ v w : V, ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2) ∧
      (∀ v w : V, 4 * br ℝ v w = ‖v + w‖ ^ 2 - ‖v - w‖ ^ 2) ∧
      (∀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : V →ₗ[ℝ] W),
        (∀ v, ‖T v‖ = ‖v‖) → ∀ v w, br ℝ (T v) (T w) = br ℝ v w)) ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V],
      (∀ v w : V, ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2) ∧
      (∀ v w : V, 4 * br ℂ v w = ((‖v + w‖ ^ 2 : ℝ) : ℂ) - ((‖v - w‖ ^ 2 : ℝ) : ℂ)
        + Complex.I * ((‖v + Complex.I • w‖ ^ 2 : ℝ) : ℂ)
        - Complex.I * ((‖v - Complex.I • w‖ ^ 2 : ℝ) : ℂ)) ∧
      (∀ (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (T : V →ₗ[ℂ] W),
        (∀ v, ‖T v‖ = ‖v‖) → ∀ v w, br ℂ (T v) (T w) = br ℂ v w)) := by
  refine ⟨fun V _ _ => ⟨parallelogram ℝ, formula_real, fun W _ _ T len v w => ?_⟩,
    fun V _ _ => ⟨parallelogram ℂ, formula_complex, fun W _ _ T len v w => ?_⟩⟩
  · -- Step 3: the right side of the formula contains lengths only.
    have h : 4 * br ℝ (T v) (T w) = 4 * br ℝ v w := by
      rw [formula_real, formula_real, ← map_add, ← map_sub, len, len]
    exact mul_left_cancel₀ four_ne_zero h
  · have h : 4 * br ℂ (T v) (T w) = 4 * br ℂ v w := by
      rw [formula_complex, formula_complex, ← map_smul, ← map_add, ← map_sub, ← map_add,
        ← map_sub, len, len, len, len]
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h

/-! ### A length without an inner product -/

/-- The rule of the parallelogram for the length `√⟨v,v⟩` of an inner product on a real vector space. -/
lemma core_parallelogram {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (v w : V) :
    √(c.inner (v + w) (v + w)) ^ 2 + √(c.inner (v - w) (v - w)) ^ 2
      = 2 * √(c.inner v v) ^ 2 + 2 * √(c.inner w w) ^ 2 := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  exact parallelogram ℝ v w

/-- The inner product computed from the length `√⟨v,v⟩`, over the real numbers. -/
lemma core_formula_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : InnerProductSpace.Core ℝ V) (v w : V) :
    4 * c.inner w v = √(c.inner (v + w) (v + w)) ^ 2 - √(c.inner (v - w) (v - w)) ^ 2 := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  exact formula_real v w

/-- The inner product computed from the length `√⟨v,v⟩`, over the complex numbers. -/
lemma core_formula_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (v w : V) :
    4 * c.inner w v = ((√(c.inner (v + w) (v + w)).re ^ 2 : ℝ) : ℂ)
      - ((√(c.inner (v - w) (v - w)).re ^ 2 : ℝ) : ℂ)
      + Complex.I * ((√(c.inner (v + Complex.I • w) (v + Complex.I • w)).re ^ 2 : ℝ) : ℂ)
      - Complex.I * ((√(c.inner (v - Complex.I • w) (v - Complex.I • w)).re ^ 2 : ℝ) : ℂ) := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  exact formula_complex v w

/-- The larger of the absolute values of the two coordinates. -/
noncomputable def larger (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

/-- The larger coordinate obeys the three rules of a length. -/
lemma larger_rules :
    (∀ v, v ≠ 0 → 0 < larger v) ∧ (∀ (c : ℝ) v, larger (c • v) = |c| * larger v) ∧
      ∀ v w, larger (v + w) ≤ larger v + larger w := by
  refine ⟨fun v hv => ?_, fun c v => ?_, fun v w => ?_⟩
  · by_contra h
    have h := not_lt.mp h
    have h₁ : |v.1| ≤ 0 := (le_max_left _ _).trans h
    have h₂ : |v.2| ≤ 0 := (le_max_right _ _).trans h
    exact hv (Prod.ext (abs_nonpos_iff.mp h₁) (abs_nonpos_iff.mp h₂))
  · simp only [larger, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm
  · exact max_le
      ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- The four lengths in the unit square. -/
lemma larger_values :
    larger ((1, 0) + (0, 1)) = 1 ∧ larger ((1, 0) - (0, 1)) = 1 ∧
      larger (1, 0) = 1 ∧ larger (0, 1) = 1 := by
  norm_num [larger]

/-- lin.nearest.false-norm.witness. The claim is false; the larger coordinate obeys the three rules and
breaks the rule of the parallelogram, `2` against `4`; and what is true: a length comes from at most
one inner product, over the real and over the complex numbers. -/
theorem false_norm :
    (¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (N : V → ℝ),
      (∀ v, v ≠ 0 → 0 < N v) → (∀ (c : ℝ) v, N (c • v) = |c| * N v) →
      (∀ v w, N (v + w) ≤ N v + N w) →
      ∃ c : InnerProductSpace.Core ℝ V, ∀ v, N v = √(c.inner v v)) ∧
    ((∀ v, v ≠ 0 → 0 < larger v) ∧ (∀ (c : ℝ) v, larger (c • v) = |c| * larger v) ∧
      ∀ v w, larger (v + w) ≤ larger v + larger w) ∧
    (larger ((1, 0) + (0, 1)) ^ 2 + larger ((1, 0) - (0, 1)) ^ 2 = 2 ∧
      2 * larger (1, 0) ^ 2 + 2 * larger (0, 1) ^ 2 = 4) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (c c' : InnerProductSpace.Core ℝ V),
      (∀ v, √(c.inner v v) = √(c'.inner v v)) → ∀ v w, c.inner v w = c'.inner v w) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] (c c' : InnerProductSpace.Core ℂ V),
      (∀ v, √(c.inner v v).re = √(c'.inner v v).re) → ∀ v w, c.inner v w = c'.inner v w) := by
  obtain ⟨sum, diff, one, two⟩ := larger_values
  have left : larger ((1, 0) + (0, 1)) ^ 2 + larger ((1, 0) - (0, 1)) ^ 2 = 2 := by
    rw [sum, diff]; norm_num
  have right : 2 * larger (1, 0) ^ 2 + 2 * larger (0, 1) ^ 2 = 4 := by
    rw [one, two]; norm_num
  refine ⟨fun claim => ?_, larger_rules, ⟨left, right⟩, fun V _ _ c c' h v w => ?_,
    fun V _ _ c c' h v w => ?_⟩
  · obtain ⟨c, hc⟩ := claim (ℝ × ℝ) larger larger_rules.1 larger_rules.2.1 larger_rules.2.2
    have same := core_parallelogram c (1, 0) (0, 1)
    simp only [← hc] at same
    rw [left, right] at same
    norm_num at same
  · have : 4 * c.inner v w = 4 * c'.inner v w := by
      rw [core_formula_real c, core_formula_real c', h, h]
    exact mul_left_cancel₀ four_ne_zero this
  · have : 4 * c.inner v w = 4 * c'.inner v w := by
      rw [core_formula_complex c, core_formula_complex c', h, h, h, h]
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) this

end Arche.Lessons.First.L2Nearest.Lengths
