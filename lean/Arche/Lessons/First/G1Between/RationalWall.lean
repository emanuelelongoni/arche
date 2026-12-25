import Arche.Lessons.First.G1Between.Partition
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Between.RationalWall

open Partition
open Arche.Lessons.First.G1Affine.LinesConverse (IsAffine)

/-!
`geo.between.false-rational-wall.witness`: on the line of rational numbers the two sets on the sides
of the square root of 2 are not separated by a hyperplane.
-/

/-- The set `A`: the rational numbers with `x < 0` or `x ^ 2 < 2`. -/
def lower : Set ℚ := {x | x < 0 ∨ x ^ 2 < 2}

/-- The set `B`: the rational numbers with `x > 0` and `x ^ 2 > 2`. -/
def upper : Set ℚ := {x | 0 < x ∧ 2 < x ^ 2}

/-- On `ℚ` the point `(1 - t) x + t y` is the number with this name. -/
theorem pt_rat (t x y : ℚ) : pt t x y = (1 - t) * x + t * y := by
  simp only [pt, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
  ring

/-- A point of a segment lies between the smaller and the larger end. -/
theorem seg_bounds {x y z : ℚ} (h : z ∈ seg ℚ x y) : min x y ≤ z ∧ z ≤ max x y := by
  obtain ⟨t, h0, h1, rfl⟩ := h
  rw [pt_rat]
  have h2 : 0 ≤ 1 - t := sub_nonneg.2 h1
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left x y) h2,
      mul_le_mul_of_nonneg_left (min_le_right x y) h0]
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left x y) h2,
      mul_le_mul_of_nonneg_left (le_max_right x y) h0]

/-- With a number the set `A` contains every smaller one. -/
theorem lower_down {x y : ℚ} (hx : x ∈ lower) (h : y ≤ x) : y ∈ lower := by
  rcases lt_or_ge y 0 with hy | hy
  · exact Or.inl hy
  rcases hx with hx | hx
  · exact absurd (hy.trans h) (not_le.2 hx)
  · exact Or.inr (by nlinarith)

/-- With a number the set `B` contains every larger one. -/
theorem upper_up {x y : ℚ} (hx : x ∈ upper) (h : x ≤ y) : y ∈ upper :=
  ⟨hx.1.trans_le h, by nlinarith [hx.1, hx.2]⟩

theorem lower_convex : IsConvex ℚ lower := fun x hx y hy z hz => by
  rcases max_choice x y with h | h
  · exact lower_down hx (h ▸ (seg_bounds hz).2)
  · exact lower_down hy (h ▸ (seg_bounds hz).2)

theorem upper_convex : IsConvex ℚ upper := fun x hx y hy z hz => by
  rcases min_choice x y with h | h
  · exact upper_up hx (h ▸ (seg_bounds hz).1)
  · exact upper_up hy (h ▸ (seg_bounds hz).1)

theorem disjoint : lower ∩ upper = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨h | h, h1, h2⟩
  · exact lt_asymm h h1
  · exact lt_asymm h h2

/-- No rational number has the square 2. -/
theorem sq_ne_two (x : ℚ) : x ^ 2 ≠ 2 := by
  intro h
  refine irrational_sqrt_two ⟨|x|, ?_⟩
  have h1 : (x : ℝ) ^ 2 = 2 := by exact_mod_cast h
  rw [← h1, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- Together the two sets are all of `ℚ`. -/
theorem fill : lower ∪ upper = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  rcases lt_or_ge x 0 with h | h
  · exact Or.inl (Or.inl h)
  rcases lt_or_gt_of_ne (sq_ne_two x) with h2 | h2
  · exact Or.inl (Or.inr h2)
  · refine Or.inr ⟨h.lt_of_ne ?_, h2⟩
    rintro rfl
    norm_num at h2

/-- The main step: no rational number `r` has `A` in `{x ≤ r}` and `B` in `{x ≥ r}`. -/
theorem no_border (r : ℚ) (hA : ∀ x ∈ lower, x ≤ r) (hB : ∀ x ∈ upper, r ≤ x) : False := by
  have hr : 0 ≤ r := hA 0 (Or.inr (by norm_num))
  have hr2 : 0 < r + 2 := by linarith
  obtain ⟨r', hr'⟩ : ∃ r', r' = (2 * r + 2) / (r + 2) := ⟨_, rfl⟩
  have h1 : r' - r = (2 - r ^ 2) / (r + 2) := by
    rw [hr']
    field_simp
    ring
  have h2 : r' ^ 2 - 2 = 2 * (r ^ 2 - 2) / (r + 2) ^ 2 := by
    rw [hr']
    field_simp
    ring
  have h3 : r ∈ lower ∪ upper := fill ▸ Set.mem_univ r
  rcases h3 with h | h
  · -- `r'` is an element of `A` that is larger than `r`
    have h4 : r ^ 2 < 2 := h.resolve_left (not_lt.2 hr)
    have h5 : 0 < r' - r := h1 ▸ div_pos (by linarith) hr2
    have h6 : r' ^ 2 - 2 < 0 := h2 ▸ div_neg_of_neg_of_pos (by linarith) (pow_pos hr2 2)
    have h7 := hA r' (Or.inr (by linarith))
    linarith
  · -- `r'` is an element of `B` that is smaller than `r`
    have h4 : 2 < r ^ 2 := h.2
    have h5 : r' - r < 0 := h1 ▸ div_neg_of_neg_of_pos (by linarith) hr2
    have h6 : 0 < r' ^ 2 - 2 := h2 ▸ div_pos (by linarith) (pow_pos hr2 2)
    have h7 : 0 < r' := hr' ▸ div_pos (by linarith) hr2
    have h8 := hB r' ⟨h7, by linarith⟩
    linarith

/-- An affine function on `ℚ` that is not constant is `x ↦ m (x - r)` with `m ≠ 0`; so it has
exactly one zero `r`. -/
theorem affine_rat {f : ℚ → ℚ} (hf : IsAffine ℚ f) (hne : ∃ x y, f x ≠ f y) :
    ∃ m r : ℚ, m ≠ 0 ∧ (∀ x, f x = m * (x - r)) ∧ {x | f x = 0} = {r} := by
  obtain ⟨L, hL⟩ := hf
  have h1 : ∀ x, f x = L 1 * x + f 0 := by
    intro x
    have h2 := hL 0 x
    have h3 : L x = x * L 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    simp only [vadd_eq_add, add_zero] at h2
    rw [h2, h3, mul_comm]
  have hm : L 1 ≠ 0 := by
    intro h
    obtain ⟨x, y, hxy⟩ := hne
    exact hxy (by rw [h1 x, h1 y, h, zero_mul, zero_mul])
  have h4 : ∀ x, f x = L 1 * (x - -f 0 / L 1) := by
    intro x
    rw [h1 x, mul_sub, mul_div_cancel₀ _ hm, sub_neg_eq_add]
  refine ⟨L 1, -f 0 / L 1, hm, h4, ?_⟩
  ext x
  rw [Set.mem_ofPred_eq, h4, mul_eq_zero, or_iff_right hm, sub_eq_zero, Set.mem_singleton_iff]

/-- No hyperplane of the line `ℚ` separates `A` and `B`. -/
theorem not_separated : ¬ Separated (K := ℚ) lower upper := by
  rintro ⟨f, hf, hne, hsides⟩
  obtain ⟨m, r, hm, hfm, -⟩ := affine_rat hf hne
  -- up to the sign of `m` the first set lies in `f ≤ 0`
  obtain ⟨n, hn, hA, hB⟩ : ∃ n : ℚ, n ≠ 0 ∧ (∀ x ∈ lower, n * (x - r) ≤ 0) ∧
      ∀ x ∈ upper, 0 ≤ n * (x - r) := by
    rcases hsides with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨m, hm, fun x hx => hfm x ▸ h1 hx, fun x hx => hfm x ▸ h2 hx⟩
    · refine ⟨-m, neg_ne_zero.2 hm, fun x hx => ?_, fun x hx => ?_⟩
      · have h3 : 0 ≤ f x := h1 hx
        rw [hfm x] at h3
        linarith
      · have h3 : f x ≤ 0 := h2 hx
        rw [hfm x] at h3
        linarith
  -- `A` contains all negative numbers, so it lies on the left of `r`
  have hpos : 0 < n := by
    refine lt_of_le_of_ne ?_ hn.symm
    have h1 : min r 0 - 1 - r < 0 := by linarith [min_le_left r 0]
    have h2 := hA (min r 0 - 1) (Or.inl (by linarith [min_le_right r 0]))
    by_contra h3
    exact absurd (mul_pos_of_neg_of_neg (not_le.1 h3) h1) (not_lt.2 h2)
  refine no_border r (fun x hx => ?_) fun x hx => ?_
  · exact sub_nonpos.1 (nonpos_of_mul_nonpos_right (hA x hx) hpos)
  · exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (hB x hx) hpos)

/-- `A` has no least upper bound in `ℚ`. -/
theorem no_lub (r : ℚ) : ¬ IsLUB lower r := fun h =>
  no_border r h.1 fun x hx => h.2 fun y hy => by
    by_contra hxy
    exact Set.eq_empty_iff_forall_notMem.1 disjoint x ⟨lower_down hy (not_le.1 hxy).le, hx⟩

/-- Certificate for `geo.between.false-rational-wall.witness`: the two sets have all the properties
of the text, and no hyperplane separates them. -/
theorem certificate :
    IsConvex ℚ lower ∧ IsConvex ℚ upper ∧ lower.Nonempty ∧ upper.Nonempty ∧ lower ∩ upper = ∅ ∧
      lower ∪ upper = Set.univ ∧ ¬ Separated (K := ℚ) lower upper ∧ ∀ r : ℚ, ¬ IsLUB lower r :=
  ⟨lower_convex, upper_convex, ⟨0, Or.inr (by norm_num)⟩, ⟨2, by norm_num, by norm_num⟩, disjoint,
    fill, not_separated, no_lub⟩

/-- The claim `geo.between.false-rational-wall` is false. -/
theorem claim_false : ¬ ∀ (K V X : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [AddTorsor V X] [Module.Finite K V] (A B : Set X),
    IsConvex K A → IsConvex K B → A.Nonempty → B.Nonempty → A ∩ B = ∅ → Separated (K := K) A B :=
  fun h => not_separated (h ℚ ℚ ℚ lower upper lower_convex upper_convex certificate.2.2.1
    certificate.2.2.2.1 disjoint)

end Arche.Lessons.First.G1Between.RationalWall
