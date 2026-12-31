import Arche.Developments.MissingBorder.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"Two crowds and nobody between them".
-/

/-- The lower crowd: the positive fractions whose square is less than 2. -/
def L : Set ℚ := {r | 0 < r ∧ r ^ 2 < 2}

/-- The upper crowd: the other positive fractions. -/
def U : Set ℚ := {r | 0 < r ∧ ¬ r ^ 2 < 2}

theorem upper_sq {u : ℚ} (hu : u ∈ U) : 2 < u ^ 2 :=
  lt_of_le_of_ne (not_lt.1 hu.2) (no_fraction u).symm

theorem no_last (l : ℚ) (hl : l ∈ L) : ∃ m ∈ L, l < m :=
  have h := step_up one_lt_two hl.1 hl.2
  ⟨step 2 l, ⟨step_pos one_lt_two hl.1, h.2⟩, h.1⟩

theorem no_first (u : ℚ) (hu : u ∈ U) : ∃ m ∈ U, m < u :=
  have h := step_down one_lt_two hu.1 (upper_sq hu)
  ⟨step 2 u, ⟨step_pos one_lt_two hu.1, not_lt.2 h.2.le⟩, h.1⟩

/-- An upper bound of the lower crowd is in the upper one, since nobody is the last of the lower. -/
theorem upperBounds_L : upperBounds L = U := by
  ext b
  constructor
  · intro h
    have p : 0 < b := one_pos.trans_le (h ⟨one_pos, by norm_num⟩)
    refine ⟨p, fun hb => ?_⟩
    obtain ⟨m, hm, l⟩ := no_last b ⟨p, hb⟩
    exact absurd (h hm) (not_le.2 l)
  · exact fun h => upper_bound h.1 (upper_sq h).le

/-- One step at least halves the distance of the square from 2. -/
theorem halves {r : ℚ} (hr : 0 < r) : |step 2 r ^ 2 - 2| ≤ |r ^ 2 - 2| / 2 := by
  have p : (0 : ℚ) < (r + 2) ^ 2 := by positivity
  rw [step_sq_sub one_lt_two hr, abs_div, abs_of_pos p, div_le_div_iff₀ p two_pos, abs_mul]
  norm_num
  nlinarith [abs_nonneg (r ^ 2 - 2)]

/-- For every `n` there are fractions in both crowds whose squares are close to 2. The proof takes
`n` steps from 1 and from 2. -/
theorem go_on (n : ℕ) : ∃ l ∈ L, ∃ u ∈ U, 1 ≤ l ∧ 2 - l ^ 2 ≤ 2 / 2 ^ n ∧ u ^ 2 - 2 ≤ 2 / 2 ^ n := by
  induction n with
  | zero =>
    exact ⟨1, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
      by norm_num⟩
  | succ n ih =>
    obtain ⟨l, hl, u, hu, one, a, b⟩ := ih
    have h := step_up one_lt_two hl.1 hl.2
    have k := step_down one_lt_two hu.1 (upper_sq hu)
    have hl2 := hl.2
    have hu2 := upper_sq hu
    have a' := halves hl.1
    have b' := halves hu.1
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at a'
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at b'
    have e : (2 : ℚ) / 2 ^ (n + 1) = 2 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    exact ⟨step 2 l, ⟨step_pos one_lt_two hl.1, h.2⟩, step 2 u,
      ⟨step_pos one_lt_two hu.1, not_lt.2 k.2.le⟩, by linarith, by rw [e]; linarith,
      by rw [e]; linarith⟩

theorem close (e : ℚ) (he : 0 < e) : ∃ l ∈ L, ∃ u ∈ U, u - l < e := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / e) (one_lt_two : (1 : ℚ) < 2)
  obtain ⟨l, hl, u, hu, one, a, b⟩ := go_on n
  refine ⟨l, hl, u, hu, ?_⟩
  have s : 2 / 2 ^ n < e := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hn
    linarith
  have lt : l < u := lt_of_pow_lt_pow_left₀ 2 hu.1.le (hl.2.trans (upper_sq hu))
  nlinarith

/-- The claim `m5`. -/
theorem certificate :
    -- everything in the upper crowd has a square greater than 2, and lies above the lower crowd
    (∀ u ∈ U, 2 < u ^ 2) ∧ (∀ l ∈ L, ∀ u ∈ U, l < u) ∧
    -- nobody is the last below, and nobody the first above
    (¬ ∃ l, IsGreatest L l) ∧ (¬ ∃ u, IsLeast U u) ∧
    -- the fractions that are upper bounds of the lower crowd are those of the upper crowd
    upperBounds L = U ∧
    -- so the lower crowd is a nonempty set of fractions with a fraction as an upper bound, and has no
    -- least one among the fractions
    (L.Nonempty ∧ BddAbove L ∧ ¬ ∃ s : ℚ, IsLUB L s) ∧
    -- the gap has no width: any positive fraction `e` is undercut
    (∀ e : ℚ, 0 < e → ∃ l ∈ L, ∃ u ∈ U, u - l < e) := by
  have first : ¬ ∃ u, IsLeast U u := by
    rintro ⟨u, hu, h⟩
    obtain ⟨m, hm, l⟩ := no_first u hu
    exact absurd (h hm) (not_le.2 l)
  refine ⟨fun _ => upper_sq, fun l hl u hu => ?_, ?_, first, upperBounds_L,
    ⟨⟨1, one_pos, by norm_num⟩, ⟨2, ?_⟩, ?_⟩, close⟩
  · exact lt_of_pow_lt_pow_left₀ 2 hu.1.le (hl.2.trans (upper_sq hu))
  · rintro ⟨l, hl, h⟩
    obtain ⟨m, hm, k⟩ := no_last l hl
    exact absurd (h hm) (not_le.2 k)
  · rw [upperBounds_L]; exact ⟨by norm_num, by norm_num⟩
  · rintro ⟨s, hs⟩
    rw [IsLUB, upperBounds_L] at hs
    exact first ⟨s, hs⟩

end Arche.Developments.MissingBorder.Claim5
