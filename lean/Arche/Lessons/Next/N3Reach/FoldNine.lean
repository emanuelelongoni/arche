import Arche.Lessons.Next.N3Reach.FoldPolygons
import Arche.Lessons.Next.N3Reach.GaloisCriterion
import Arche.Lessons.Constructions.FermatPrimes

/-! A fold for the polygon with nine sides, and the polygons with at most 30 sides. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.FoldNine

open Module Real IntermediateField
open Arche.Straightedge (Xmark)
open Arche.Lessons.Constructions.Fold Arche.Lessons.Next.N3Reach.Fold

/-! ### Step 1 -/

/-- The slope `2 cos (40° k)`. -/
def s (k : ℕ) : ℝ := 2 * cos (k * (2 * π / 9))

/-- The right side of `t³ - 3t = 2 cos 3φ` is `-1` for 40°, 80° and 160°. -/
lemma values : 2 * cos (3 * ((1:ℕ) * (2 * π / 9))) = -1 ∧ 2 * cos (3 * ((2:ℕ) * (2 * π / 9))) = -1 ∧
    2 * cos (3 * ((4:ℕ) * (2 * π / 9))) = -1 := by
  have base : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast
  · rw [show 3 * (1 * (2 * π / 9)) = 2 * π / 3 by ring, base]; norm_num
  · rw [show 3 * (2 * (2 * π / 9)) = 2 * π - 2 * π / 3 by ring, cos_two_pi_sub, base]; norm_num
  · rw [show 3 * (4 * (2 * π / 9)) = 2 * π / 3 + 2 * π by ring, cos_add_two_pi, base]; norm_num

lemma root {k : ℕ} (h : 2 * cos (3 * (k * (2 * π / 9))) = -1) : (s k)^3 - 3 * s k + 1 = 0 := by
  rw [cos_three_mul] at h
  unfold s
  linear_combination h

lemma roots : (s 1)^3 - 3 * s 1 + 1 = 0 ∧ (s 2)^3 - 3 * s 2 + 1 = 0 ∧ (s 4)^3 - 3 * s 4 + 1 = 0 :=
  ⟨root values.1, root values.2.1, root values.2.2⟩

/-- The numbers `1.532…`, `0.347…` and `-1.879…`. -/
lemma decimals : (1.532 < s 1 ∧ s 1 < 1.533) ∧ (0.347 < s 2 ∧ s 2 < 0.348) ∧
    (-1.880 < s 4 ∧ s 4 < -1.879) := by
  obtain ⟨r1, r2, r4⟩ := roots
  have p := pi_pos
  have a1 : 1 < s 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (x := (1:ℕ) * (2 * π / 9)) (y := π / 3)
      (by positivity) (by linarith) (by push_cast; linarith)
    rw [cos_pi_div_three] at this
    unfold s; linarith
  have a2 : 0 < s 2 ∧ s 2 < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (x := π / 3) (y := (2:ℕ) * (2 * π / 9))
      (by positivity) (by push_cast; linarith) (by push_cast; linarith)
    have h' := cos_pos_of_mem_Ioo (x := (2:ℕ) * (2 * π / 9))
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [cos_pi_div_three] at h
    unfold s; constructor <;> linarith
  have a4 : s 4 < -1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (x := π - π / 3) (y := (4:ℕ) * (2 * π / 9))
      (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    rw [cos_pi_sub, cos_pi_div_three] at this
    unfold s; linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra! h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s 1^2 + 1.532 * s 1 + 1.532^2 - 3 by nlinarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s 1^2 + 1.533 * s 1 + 1.533^2 - 3 by nlinarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3 - (s 2^2 + 0.347 * s 2 + 0.347^2) by nlinarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3 - (s 2^2 + 0.348 * s 2 + 0.348^2) by nlinarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s 4^2 - 1.880 * s 4 + 1.880^2 - 3 by nlinarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s 4^2 - 1.879 * s 4 + 1.879^2 - 3 by nlinarith)]

/-- The three numbers are all real roots of `t³ - 3t + 1`. -/
lemma root_iff (t : ℝ) : t^3 - 3*t + 1 = 0 ↔ t = s 1 ∨ t = s 2 ∨ t = s 4 := by
  obtain ⟨r1, r2, r4⟩ := roots
  constructor
  · intro h
    by_contra! n
    obtain ⟨n1, n2, n4⟩ := n
    obtain ⟨⟨b1, _⟩, ⟨b2, b2'⟩, _, b4⟩ := decimals
    have e1 : t^2 + t * s 1 + s 1^2 = 3 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr n1); linear_combination h - r1
    have e2 : t^2 + t * s 2 + s 2^2 = 3 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr n2); linear_combination h - r2
    have e4 : t^2 + t * s 4 + s 4^2 = 3 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr n4); linear_combination h - r4
    have d2 : t + s 1 + s 2 = 0 := by
      apply mul_left_cancel₀ (show s 1 - s 2 ≠ 0 by intro z; linarith)
      linear_combination e1 - e2
    have d4 : t + s 1 + s 4 = 0 := by
      apply mul_left_cancel₀ (show s 1 - s 4 ≠ 0 by intro z; linarith)
      linear_combination e1 - e4
    linarith
  · rintro (rfl | rfl | rfl)
    exacts [r1, r2, r4]

/-- Step 1. The creases for `(0,1)`, `y = -1`, `(1,-3)` and `x = -1`. -/
lemma creases (ℓ : AffineSubspace ℝ Plane) : IsCrease !₂[0, 1] 0 1 1 !₂[1, -3] 1 0 1 ℓ ↔
    ℓ = slopeLine (s 1) (-(s 1)^2) ∨ ℓ = slopeLine (s 2) (-(s 2)^2) ∨
      ℓ = slopeLine (s 4) (-(s 4)^2) := by
  have h := Set.ext_iff.mp (beloch.1 0 (-3) 1 one_ne_zero).1 ℓ
  rw [FoldSufficient.isCrease_iff]
  refine h.trans ?_
  have e (t : ℝ) : t^3 + 0 * t^2 + -3 * t + 1 = 0 ↔ t = s 1 ∨ t = s 2 ∨ t = s 4 := by
    rw [← root_iff]; constructor <;> intro h <;> linear_combination h
  have f (t : ℝ) : slopeLine t (-0 * t - t^2) = slopeLine t (-t^2) := by congr 1; ring
  constructor
  · rintro ⟨t, ht, rfl⟩
    dsimp only
    rw [f]
    obtain rfl | rfl | rfl := (e t).mp ht <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨s 1, (e _).mpr (by simp), f _⟩
    · exact ⟨s 2, (e _).mpr (by simp), f _⟩
    · exact ⟨s 4, (e _).mpr (by simp), f _⟩

/-! ### Step 2 -/

/-- The regular polygon with `n` sides can be drawn with ruler and compass alone: the number
`cos (2π/n)` can be constructed in the sense of fld.draw.rules. -/
def RulerDrawn (n : ℕ) : Prop := Xmark (cos (2 * π / n))

/-- The condition behind geo.constructions.gauss-wantzel. -/
lemma ruler_iff {n : ℕ} (hn : 3 ≤ n) : RulerDrawn n ↔ ∃ k : ℕ, n.totient = 2^k := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Arche.Straightedge.required (2 * cos (2 * π / n))
      (Arche.Straightedge.times (ofNat_mem Arche.Straightedge.drawn 2) h)
    exact ⟨k + 1, by rw [← (FoldNecessary.cosine_field hn).2, pow_succ', ← hk]; rfl⟩
  · rintro ⟨k, hk⟩
    obtain ⟨degree, abel⟩ := FoldNecessary.cyclotomic n
    refine GaloisCriterion.constructible_of_galois _ _ ⟨k, degree.trans hk⟩ ?_
    have h := div_mem (FoldNecessary.zeta hn).2.1 (ofNat_mem _ 2)
    simpa using h

/-- geo.constructions.gauss-wantzel for ruler and compass. -/
lemma gauss_wantzel {n : ℕ} (hn : 3 ≤ n) : RulerDrawn n ↔
    ∃ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p = 2^(2^k) + 1) ∧
      n = 2^a * ∏ p ∈ S, p := by
  rw [ruler_iff hn, ← Galois.Polygons.polygons n hn]
  exact Constructions.FermatPrimes.gaussWantzel.1 n hn

lemma power_two {m : ℕ} (hm : m < 32) : (∃ k, m = 2^k) ↔ m ∈ [1, 2, 4, 8, 16] := by
  constructor
  · rintro ⟨k, rfl⟩
    have : k < 5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hm
    interval_cases k <;> decide
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    obtain rfl | rfl | rfl | rfl | rfl := h
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

lemma power_two_three {m : ℕ} (hm : m < 32) : (∃ a b, m = 2^a * 3^b) ↔
    m ∈ [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27] := by
  constructor
  · rintro ⟨a, b, rfl⟩
    have ha : 2^a < 2^5 := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hm
    have hb : 3^b < 3^4 := ((Nat.le_mul_of_pos_left _ (by positivity)).trans_lt hm).trans (by decide)
    have : a < 5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ha
    have : b < 4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hb
    interval_cases a <;> interval_cases b <;> revert hm <;> decide
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := h
    exacts [⟨0, 0, rfl⟩, ⟨1, 0, rfl⟩, ⟨0, 1, rfl⟩, ⟨2, 0, rfl⟩, ⟨1, 1, rfl⟩, ⟨3, 0, rfl⟩,
      ⟨0, 2, rfl⟩, ⟨2, 1, rfl⟩, ⟨4, 0, rfl⟩, ⟨1, 2, rfl⟩, ⟨3, 1, rfl⟩, ⟨0, 3, rfl⟩]

/-- x.fld.reach.fold-nine.solution. (a) The creases that bring `(0,1)` onto `y = -1` and `(1,-3)` onto
`x = -1` are three lines, with the slopes `2 cos 40° = 1.532…`, `2 cos 80° = 0.347…` and
`2 cos 160° = -1.879…`; the first one rises most steeply. (b) The polygons with `3 ≤ n ≤ 30` sides:
those that need no fold, those that can be drawn only with folds, those that cannot be drawn
even with folds. -/
theorem fold_nine :
    ((∀ ℓ : AffineSubspace ℝ Plane, IsCrease !₂[0, 1] 0 1 1 !₂[1, -3] 1 0 1 ℓ ↔
        ℓ = slopeLine (2 * cos (2*π/9)) (-(2 * cos (2*π/9))^2) ∨
        ℓ = slopeLine (2 * cos (4*π/9)) (-(2 * cos (4*π/9))^2) ∨
        ℓ = slopeLine (2 * cos (8*π/9)) (-(2 * cos (8*π/9))^2)) ∧
      (1.532 < 2 * cos (2*π/9) ∧ 2 * cos (2*π/9) < 1.533) ∧
      (0.347 < 2 * cos (4*π/9) ∧ 2 * cos (4*π/9) < 0.348) ∧
      (-1.880 < 2 * cos (8*π/9) ∧ 2 * cos (8*π/9) < -1.879)) ∧
    ∀ n : ℕ, 3 ≤ n → n ≤ 30 →
      (RulerDrawn n ↔ n ∈ [3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20, 24, 30]) ∧
      (PolygonDrawn n ∧ ¬ RulerDrawn n ↔ n ∈ [7, 9, 13, 14, 18, 19, 21, 26, 27, 28]) ∧
      (¬ PolygonDrawn n ↔ n ∈ [11, 22, 23, 25, 29]) := by
  have e1 : 2 * cos (2*π/9) = s 1 := by unfold s; congr 2; push_cast; ring
  have e2 : 2 * cos (4*π/9) = s 2 := by unfold s; congr 2; push_cast; ring
  have e4 : 2 * cos (8*π/9) = s 4 := by unfold s; congr 2; push_cast; ring
  rw [e1, e2, e4]
  refine ⟨⟨creases, decimals⟩, fun n hn hn' => ?_⟩
  have lt : n.totient < 32 := (Nat.totient_le n).trans_lt (by omega)
  rw [ruler_iff hn, FoldPolygons.fold_polygons.1 n hn, power_two lt, power_two_three lt]
  clear lt
  interval_cases n <;> decide

/-- The two tables of values of `φ`. -/
theorem tables :
    [7, 9, 13, 14, 18, 19, 21, 26, 27, 28].map Nat.totient = [6, 6, 12, 6, 6, 18, 12, 12, 18, 12] ∧
    [11, 22, 23, 25, 29].map Nat.totient = [10, 10, 22, 20, 28] := by decide

end Arche.Lessons.Next.N3Reach.FoldNine
