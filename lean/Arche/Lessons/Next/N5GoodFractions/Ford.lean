import Arche.Lessons.Next.N5GoodFractions.ExactCriterion
import Arche.Lessons.Next.N5GoodFractions.Vahlen

/-!
Ford's circles (`nt.good-fractions.ford`), in the plane `ℝ × ℝ` with the usual equation of a circle.
-/

namespace Arche.Lessons.Next.N5GoodFractions.Ford

open Arche.Lessons.Next.N5GoodFractions.ExactCriterion (IsConvergent half_square)
open Arche.Lessons.Next.N5GoodFractions.Vahlen (vahlen)
open Arche.Lessons.Approximation.ContinuedFraction (p q convergents pos)

noncomputable section

/-- The circle with the centre `(x, y)` and the radius `r`. -/
def circle (x y r : ℝ) : Set (ℝ × ℝ) := {z | (z.1 - x) ^ 2 + (z.2 - y) ^ 2 = r ^ 2}

/-- The inside of the circle. -/
def inside (x y r : ℝ) : Set (ℝ × ℝ) := {z | (z.1 - x) ^ 2 + (z.2 - y) ^ 2 < r ^ 2}

/-- The radius for the denominator `v`. -/
def rad (v : ℤ) : ℝ := 1 / (2 * (v : ℝ) ^ 2)

/-- The circle `C(u/v)`: radius `1/(2v²)`, centre at this height over `u/v`. -/
def C (u v : ℤ) : Set (ℝ × ℝ) := circle (u / v) (rad v) (rad v)

/-- The inside of `C(u/v)`. -/
def I (u v : ℤ) : Set (ℝ × ℝ) := inside (u / v) (rad v) (rad v)

/-- Two circles with the insides `I`, `J` touch from outside: the two closed discs, and also the two
circles, have exactly one common point. -/
def TouchOutside (C I D J : Set (ℝ × ℝ)) : Prop :=
  ∃ z, C ∩ D = {z} ∧ (C ∪ I) ∩ (D ∪ J) = {z}

lemma mem_disc {x y r : ℝ} {z : ℝ × ℝ} :
    z ∈ circle x y r ∪ inside x y r ↔ (z.1 - x) ^ 2 + (z.2 - y) ^ 2 ≤ r ^ 2 := by
  rw [le_iff_eq_or_lt]; rfl

/-- For a point `z` in both discs: `|(r+s)(z-c) - r(c'-c)|² ≤ r s ((r+s)² - |c'-c|²)`. -/
lemma common {x y r x' y' s : ℝ} (hr : 0 < r) (hs : 0 < s) {z : ℝ × ℝ}
    (h1 : (z.1 - x) ^ 2 + (z.2 - y) ^ 2 ≤ r ^ 2) (h2 : (z.1 - x') ^ 2 + (z.2 - y') ^ 2 ≤ s ^ 2) :
    ((r + s) * (z.1 - x) - r * (x' - x)) ^ 2 + ((r + s) * (z.2 - y) - r * (y' - y)) ^ 2 ≤
      r * s * ((r + s) ^ 2 - ((x - x') ^ 2 + (y - y') ^ 2)) := by
  have a := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (r + s) * s)
  have b := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (r + s) * r)
  linarith

/-- Circles whose centres have the distance `r + s` touch from outside. -/
lemma touch {x y r x' y' s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (x - x') ^ 2 + (y - y') ^ 2 = (r + s) ^ 2) :
    TouchOutside (circle x y r) (inside x y r) (circle x' y' s) (inside x' y' s) := by
  have k : r + s ≠ 0 := by positivity
  let z : ℝ × ℝ := (x + r * (x' - x) / (r + s), y + r * (y' - y) / (r + s))
  have z1 : z ∈ circle x y r := by
    change (x + r * (x' - x) / (r + s) - x) ^ 2 + (y + r * (y' - y) / (r + s) - y) ^ 2 = r ^ 2
    have : (x + r * (x' - x) / (r + s) - x) ^ 2 + (y + r * (y' - y) / (r + s) - y) ^ 2 =
        r ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) / (r + s) ^ 2 := by field_simp; ring
    rw [this, h]; field_simp
  have z2 : z ∈ circle x' y' s := by
    change (x + r * (x' - x) / (r + s) - x') ^ 2 + (y + r * (y' - y) / (r + s) - y') ^ 2 = s ^ 2
    have : (x + r * (x' - x) / (r + s) - x') ^ 2 + (y + r * (y' - y) / (r + s) - y') ^ 2 =
        s ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) / (r + s) ^ 2 := by field_simp; ring
    rw [this, h]; field_simp
  have uni (w : ℝ × ℝ) (w1 : w ∈ circle x y r ∪ inside x y r)
      (w2 : w ∈ circle x' y' s ∪ inside x' y' s) : w = z := by
    have e := common hr hs (mem_disc.mp w1) (mem_disc.mp w2)
    rw [h, sub_self, mul_zero] at e
    have e1 : (r + s) * (w.1 - x) - r * (x' - x) = 0 := by
      apply pow_eq_zero_iff two_ne_zero |>.mp; nlinarith [sq_nonneg ((r + s) * (w.1 - x) - r * (x' - x)), sq_nonneg ((r + s) * (w.2 - y) - r * (y' - y))]
    have e2 : (r + s) * (w.2 - y) - r * (y' - y) = 0 := by
      apply pow_eq_zero_iff two_ne_zero |>.mp; nlinarith [sq_nonneg ((r + s) * (w.1 - x) - r * (x' - x)), sq_nonneg ((r + s) * (w.2 - y) - r * (y' - y))]
    ext
    · change w.1 = x + r * (x' - x) / (r + s)
      field_simp; linarith
    · change w.2 = y + r * (y' - y) / (r + s)
      field_simp; linarith
  refine ⟨z, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨z1, z2⟩, fun w hw => uni w (.inl hw.1) (.inl hw.2)⟩,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨.inl z1, .inl z2⟩, fun w hw => uni w hw.1 hw.2⟩⟩

/-- If the distance is larger, the discs have no common point. -/
lemma apart {x y r x' y' s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r + s) ^ 2 < (x - x') ^ 2 + (y - y') ^ 2) :
    Disjoint (circle x y r ∪ inside x y r) (circle x' y' s ∪ inside x' y' s) := by
  rw [Set.disjoint_left]
  intro w w1 w2
  have e := common hr hs (mem_disc.mp w1) (mem_disc.mp w2)
  have : r * s * ((r + s) ^ 2 - ((x - x') ^ 2 + (y - y') ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  nlinarith [sq_nonneg ((r + s) * (w.1 - x) - r * (x' - x)),
    sq_nonneg ((r + s) * (w.2 - y) - r * (y' - y))]

lemma rad_pos {v : ℤ} (hv : 1 ≤ v) : 0 < rad v := by
  have : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  unfold rad; positivity

/-- Step 1. The square of the distance of the centres minus the square of the sum of the radii. -/
lemma distance {u v u' v' : ℤ} (hv : 1 ≤ v) (hv' : 1 ≤ v') :
    ((u / v : ℝ) - u' / v') ^ 2 + (rad v - rad v') ^ 2 - (rad v + rad v') ^ 2 =
      ((u * v' - u' * v : ℤ) ^ 2 - 1 : ℝ) / (v ^ 2 * v' ^ 2) := by
  have v0 : (v : ℝ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
  have v1 : (v' : ℝ) ≠ 0 := by exact_mod_cast (by omega : v' ≠ 0)
  unfold rad
  push_cast
  field_simp
  ring

/-- Step 1, for `D = ±1`. -/
lemma neighbours {u v u' v' : ℤ} (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (d : u * v' - u' * v = 1 ∨ u * v' - u' * v = -1) :
    TouchOutside (C u v) (I u v) (C u' v') (I u' v') := by
  refine touch (rad_pos hv) (rad_pos hv') ?_
  have e := distance (u := u) (u' := u') hv hv'
  have : ((u * v' - u' * v : ℤ) ^ 2 - 1 : ℝ) = 0 := by rcases d with d | d <;> rw [d] <;> norm_num
  rw [this, zero_div] at e
  linarith

/-- The vertical line over `α` meets the inside exactly if its distance from the centre is less than
the radius. -/
lemma line {u v : ℤ} (hv : 1 ≤ v) (α : ℝ) :
    (∃ y : ℝ, (α, y) ∈ I u v) ↔ |α - u / v| < 1 / (2 * (v : ℝ) ^ 2) := by
  have r0 := rad_pos hv
  change (∃ y : ℝ, (α - u / v) ^ 2 + (y - rad v) ^ 2 < rad v ^ 2) ↔ |α - u / v| < rad v
  rw [← sq_lt_sq₀ (abs_nonneg _) r0.le, sq_abs]
  exact ⟨fun ⟨y, h⟩ => by nlinarith [sq_nonneg (y - rad v)], fun h => ⟨rad v, by simpa using h⟩⟩

/-- `nt.good-fractions.ford`. First, `C(u/v)` lies above the line and meets it only in `u/v`. Then
the parts (a), (b) (the mediant is again in lowest terms) and (c). -/
theorem ford :
    (∀ u v : ℤ, 1 ≤ v → C u v ∩ {z | z.2 = 0} = {((u / v : ℝ), 0)} ∧ ∀ z ∈ C u v, 0 ≤ z.2) ∧
    (∀ u v u' v' : ℤ, 1 ≤ v → 1 ≤ v' → IsCoprime u v → IsCoprime u' v' →
      (u / v : ℝ) ≠ u' / v' →
      ((u * v' - u' * v = 1 ∨ u * v' - u' * v = -1) →
        TouchOutside (C u v) (I u v) (C u' v') (I u' v')) ∧
      (¬ (u * v' - u' * v = 1 ∨ u * v' - u' * v = -1) →
        Disjoint (C u v ∪ I u v) (C u' v' ∪ I u' v'))) ∧
    (∀ u v u' v' : ℤ, 1 ≤ v → 1 ≤ v' → (u * v' - u' * v = 1 ∨ u * v' - u' * v = -1) →
      IsCoprime (u + u') (v + v') ∧
      TouchOutside (C u v) (I u v) (C (u + u') (v + v')) (I (u + u') (v + v')) ∧
      TouchOutside (C u' v') (I u' v') (C (u + u') (v + v')) (I (u + u') (v + v'))) ∧
    (∀ (α : ℝ) (u v : ℤ), 1 ≤ v → IsCoprime u v →
      ((∃ y : ℝ, (α, y) ∈ I u v) ↔ |α - u / v| < 1 / (2 * (v : ℝ) ^ 2))) ∧
    (∀ α : ℝ, Irrational α →
      (∀ u v : ℤ, 1 ≤ v → IsCoprime u v → (∃ y : ℝ, (α, y) ∈ I u v) → IsConvergent α u v) ∧
      ∀ k, 1 ≤ k → (∃ y : ℝ, (α, y) ∈ I (p α k) (q α k)) ∨
        ∃ y : ℝ, (α, y) ∈ I (p α (k + 1)) (q α (k + 1))) := by
  refine ⟨fun u v hv => ?_, fun u v u' v' hv hv' _ _ ne => ⟨neighbours hv hv', fun d => ?_⟩,
    fun u v u' v' hv hv' d => ?_, fun α u v hv _ => line hv α, fun α hα => ⟨fun u v hv co h =>
      half_square hα hv co ((line hv α).mp h), fun k hk => ?_⟩⟩
  · have r0 := rad_pos hv
    constructor
    · ext ⟨x, y⟩
      change ((x - u / v) ^ 2 + (y - rad v) ^ 2 = rad v ^ 2 ∧ y = 0) ↔ (x, y) = ((u / v : ℝ), 0)
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        have : (x - u / v) ^ 2 = 0 := by linarith
        exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this), rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by ring, rfl⟩
    · rintro ⟨x, y⟩ h
      change (x - u / v) ^ 2 + (y - rad v) ^ 2 = rad v ^ 2 at h
      change 0 ≤ y
      by_contra! g
      nlinarith [sq_nonneg (x - u / v)]
  · refine apart (rad_pos hv) (rad_pos hv') ?_
    have e := distance (u := u) (u' := u') hv hv'
    have v0 : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have v1 : (0 : ℝ) < v' := by exact_mod_cast (by omega : 0 < v')
    -- the fractions are different, so `D ≠ 0`
    have D0 : u * v' - u' * v ≠ 0 := fun h => ne <| by
      rw [div_eq_div_iff v0.ne' v1.ne']
      exact_mod_cast (by linarith : u * v' = u' * v)
    have D1 : 1 < (u * v' - u' * v) ^ 2 := by
      push Not at d
      have : 2 ≤ u * v' - u' * v ∨ u * v' - u' * v ≤ -2 := by omega
      rcases this with h | h <;> nlinarith
    have : (0 : ℝ) < ((u * v' - u' * v : ℤ) ^ 2 - 1 : ℝ) := by
      have : (1 : ℝ) < ((u * v' - u' * v : ℤ) : ℝ) ^ 2 := by exact_mod_cast D1
      linarith
    have := div_pos this (by positivity : (0 : ℝ) < v ^ 2 * v' ^ 2)
    rw [← e] at this
    linarith
  · have m1 : u * (v + v') - (u + u') * v = 1 ∨ u * (v + v') - (u + u') * v = -1 := by
      rcases d with d | d
      · left; linarith
      · right; linarith
    have m2 : u' * (v + v') - (u + u') * v' = 1 ∨ u' * (v + v') - (u + u') * v' = -1 := by
      rcases d with d | d
      · right; linarith
      · left; linarith
    refine ⟨?_, neighbours hv (by omega) m1, neighbours hv' (by omega) m2⟩
    rcases m1 with m | m
    · exact ⟨-v, u, by linarith⟩
    · exact ⟨v, -u, by linarith⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (vahlen hα hk).imp (line (pos hα j).2 α).mpr (line (pos hα (j + 1)).2 α).mpr

end
end Arche.Lessons.Next.N5GoodFractions.Ford
