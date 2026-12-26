import Arche.Lessons.Straightedge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! A regular polygon as a drawing with ruler and compass, and the number `cos (2π/n)`. The marked
points and the numbers that can be constructed are those of the certificate of fld.draw. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.SharedC

open Arche.Straightedge Real

/-- A point can be marked exactly if both coordinates can be constructed. -/
lemma point_iff (x y : ℝ) : Marked (.point x y) ↔ Xmark x ∧ Xmark y := by
  constructor
  · intro h
    obtain ⟨E, t, hx, hy⟩ := forward h
    exact ⟨reverse t hx, reverse t hy⟩
  · rintro ⟨hx, hy⟩
    have up : Marked (.line 1 0 (-(((x + 1) + (x - 1)) / 2))) :=
      bisect (drawn.add_mem hx drawn.one_mem) (drawn.sub_mem hx drawn.one_mem)
        (by intro h; linarith)
    have round : Marked (.circle (-2 * x) (-2 * 0) (x^2 - y^2)) :=
      roundPoint (s := x + y) (t := 0) hx (drawn.add_mem hx hy) (by unfold Cc; ring) rfl rfl
    exact .lc up round (by unfold L; ring) (by unfold Cc; ring)

/-- Vertex `k` of the regular polygon with `n` sides, centre `(a, b)` and first vertex
`(a + d, b + e)`. -/
def vertex (a b d e : ℝ) (n k : ℕ) : ℝ × ℝ :=
  (a + d * cos (2 * π * k / n) - e * sin (2 * π * k / n),
    b + d * sin (2 * π * k / n) + e * cos (2 * π * k / n))

/-- Some regular polygon with `n` sides can be drawn: all its vertices can be marked, from the two
points that are given. Its place and its size are arbitrary. -/
def Drawable (n : ℕ) : Prop :=
  ∃ a b d e : ℝ, (d ≠ 0 ∨ e ≠ 0) ∧
    ∀ k : ℕ, Marked (.point (vertex a b d e n k).1 (vertex a b d e n k).2)

/-- One joins every `m`-th vertex. -/
lemma Drawable.of_mul {m p : ℕ} (hm : m ≠ 0) (h : Drawable (m * p)) : Drawable p := by
  obtain ⟨a, b, d, e, ne, all⟩ := h
  refine ⟨a, b, d, e, ne, fun k => ?_⟩
  have angle : 2 * π * ((m * k : ℕ) : ℝ) / ((m * p : ℕ) : ℝ) = 2 * π * k / p := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    push_cast
    rw [show 2 * π * (m * k : ℝ) = m * (2 * π * k) by ring, mul_div_mul_left _ _ this]
  have := all (m * k)
  simpa only [vertex, angle] using this

/-- Step 1. With the cosine one can construct the sine. -/
lemma sin_mem {α : ℝ} (h : cos α ∈ drawn) : sin α ∈ drawn := by
  apply squareMark
  rw [sin_sq]
  exact drawn.sub_mem drawn.one_mem (drawn.pow_mem h 2)

/-- Step 1. Sums, differences and halves of angles. -/
lemma angles {α β : ℝ} (ha : cos α ∈ drawn) (hb : cos β ∈ drawn) :
    cos (α + β) ∈ drawn ∧ cos (α - β) ∈ drawn ∧ cos (α / 2) ∈ drawn := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cos_add]
    exact drawn.sub_mem (drawn.mul_mem ha hb) (drawn.mul_mem (sin_mem ha) (sin_mem hb))
  · rw [cos_sub]
    exact drawn.add_mem (drawn.mul_mem ha hb) (drawn.mul_mem (sin_mem ha) (sin_mem hb))
  · apply squareMark
    have : cos (α / 2) ^ 2 = (1 + cos α) / 2 := by
      rw [cos_sq]; ring_nf
    rw [this]
    exact drawn.div_mem (drawn.add_mem drawn.one_mem ha) (by norm_num)

lemma nat_mul_mem {α : ℝ} (h : cos α ∈ drawn) (k : ℕ) : cos (k * α) ∈ drawn := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * α = k * α + α by push_cast; ring]
    exact (angles ih h).1

lemma int_mul_mem {α : ℝ} (h : cos α ∈ drawn) (k : ℤ) : cos (k * α) ∈ drawn := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast nat_mul_mem h m
  · rw [show ((-(m : ℤ) : ℤ) : ℝ) * α = -(m * α) by push_cast; ring, cos_neg]
    exact nat_mul_mem h m

lemma cos_lt_one {n : ℕ} (hn : 2 ≤ n) : cos (2 * π / n) < 1 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos := pi_pos
  have := cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * π / n) le_rfl
    (by rw [div_le_iff₀ (by linarith)]; nlinarith) (by positivity)
  rwa [cos_zero] at this

/-- The square of the distance of two marked points. -/
lemma squares {x y u v : ℝ} (hx : Xmark x) (hu : Xmark u) (hy : Xmark y) (hv : Xmark v) :
    (u - x)^2 + (v - y)^2 ∈ drawn :=
  drawn.add_mem (drawn.pow_mem (drawn.sub_mem hu hx) 2) (drawn.pow_mem (drawn.sub_mem hv hy) 2)

/-- A polygon with `n` sides can be drawn if and only if `cos (2π/n)` can be constructed. In a given
polygon the cosine is found from the squares of two chords. -/
theorem drawable_iff {n : ℕ} (hn : 2 ≤ n) : Drawable n ↔ Xmark (cos (2 * π / n)) := by
  constructor
  · rintro ⟨a, b, d, e, ne, all⟩
    obtain ⟨x0, y0⟩ := (point_iff _ _).mp (all 0)
    obtain ⟨x1, y1⟩ := (point_iff _ _).mp (all 1)
    obtain ⟨x2, y2⟩ := (point_iff _ _).mp (all 2)
    set θ := 2 * π / n
    have e0 : 2 * π * ((0 : ℕ) : ℝ) / n = 0 := by simp
    have e1 : 2 * π * ((1 : ℕ) : ℝ) / n = θ := by simp [θ]
    have e2 : 2 * π * ((2 : ℕ) : ℝ) / n = 2 * θ := by push_cast; simp only [θ]; ring
    simp only [vertex, e0, e1, e2, cos_zero, sin_zero, mul_one, mul_zero, sub_zero,
      add_zero] at x0 y0 x1 y1 x2 y2
    have r : 0 < d^2 + e^2 := by
      obtain h | h := ne <;> positivity
    have s := sin_sq_add_cos_sq θ
    have lt : 0 < 1 - cos θ := by linarith [cos_lt_one hn]
    have one : 2 * (1 - cos θ) * (d^2 + e^2) ∈ drawn := by
      have := squares x0 x1 y0 y1
      convert this using 1
      linear_combination (-(d^2 + e^2)) * s
    have two : 4 * (1 - cos θ) * (1 + cos θ) * (d^2 + e^2) ∈ drawn := by
      have := squares x0 x2 y0 y2
      convert this using 1
      rw [cos_two_mul, sin_two_mul]
      linear_combination (-(d^2 + e^2)) * 4 * cos θ ^ 2 * s
    have q : 4 * (1 - cos θ) * (1 + cos θ) * (d^2 + e^2) / (2 * (1 - cos θ) * (d^2 + e^2)) / 2 - 1 ∈
        drawn := drawn.sub_mem (drawn.div_mem (drawn.div_mem two one) (by norm_num)) drawn.one_mem
    show cos θ ∈ drawn
    convert q using 1
    have := lt.ne'
    field_simp
    ring
  · intro h
    refine ⟨0, 0, 1, 0, .inl one_ne_zero, fun k => (point_iff _ _).mpr ?_⟩
    have c : cos (2 * π * k / n) ∈ drawn := by
      rw [show 2 * π * k / n = k * (2 * π / n) by ring]
      exact nat_mul_mem h k
    simp only [vertex, zero_add, one_mul, zero_mul, sub_zero, add_zero]
    exact ⟨c, sin_mem c⟩

lemma two_mul_iff (x : ℝ) : Xmark (2 * x) ↔ Xmark x := by
  have two : (2 : ℝ) ∈ drawn := by norm_num
  constructor
  · intro h
    have := drawn.div_mem h two
    rwa [mul_div_cancel_left₀ x two_ne_zero] at this
  · exact drawn.mul_mem two

end Arche.Lessons.Next.N3Reach.SharedC
