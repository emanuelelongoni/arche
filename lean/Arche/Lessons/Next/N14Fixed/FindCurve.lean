import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The points that still come in

Certificate for `x.top.fixed.find-the-curve.solution`.
-/

namespace Arche.Lessons.Next.N14Fixed.FindCurve

open Filter Topology Set

/-- `F(x, y) = (x/2, 2y + x²)`. -/
noncomputable def F (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / 2, 2 * p.2 + p.1 ^ 2)

/-- `G(x, y) = (x/2, y/4 + x²)`. -/
noncomputable def G (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / 2, p.2 / 4 + p.1 ^ 2)

/-- The curve `y = c x²`. -/
def curve (c : ℝ) : Set (ℝ × ℝ) := {p | p.2 = c * p.1 ^ 2}

/-- The new coordinates `(x, v)` with `v = y + 4/7 x²`. -/
noncomputable def coord (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + 4 / 7 * p.1 ^ 2)

/-- The way back, `y = v - 4/7 x²`. -/
noncomputable def back (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - 4 / 7 * p.1 ^ 2)

/-- Step 1: the image of `(x, c x²)` is `(x/2, (2c+1) x²)`. -/
theorem image_of_curve (c x : ℝ) : F (x, c * x ^ 2) = (x / 2, (2 * c + 1) * x ^ 2) := by
  ext <;> simp only [F] ; ring

/-- Step 1: the curve is mapped into itself exactly for `c = -4/7`. -/
theorem invariant_iff (c : ℝ) : MapsTo F (curve c) (curve c) ↔ c = -4 / 7 := by
  constructor
  · intro h
    have h1 : F (1, c * 1 ^ 2) ∈ curve c := h rfl
    rw [image_of_curve] at h1
    simp only [curve, mem_ofPred_eq] at h1
    linarith
  · rintro rfl ⟨x, y⟩ hy
    simp only [curve, mem_ofPred_eq] at hy
    subst hy
    rw [image_of_curve]
    simp only [curve, mem_ofPred_eq]
    ring

/-- Step 2: in the new coordinates `F` is `(x, v) ↦ (x/2, 2v)`. -/
theorem coord_F (p : ℝ × ℝ) : coord (F p) = ((coord p).1 / 2, 2 * (coord p).2) := by
  ext <;> simp only [F, coord] ; ring

theorem back_coord (p : ℝ × ℝ) : back (coord p) = p := by ext <;> simp [back, coord]

theorem coord_back (p : ℝ × ℝ) : coord (back p) = p := by ext <;> simp [back, coord]

/-- Step 3: after `n` steps the coordinates are `(2⁻ⁿ x, 2ⁿ v)`. -/
theorem coord_iterate (p : ℝ × ℝ) (n : ℕ) :
    coord (F^[n] p) = ((1 / 2) ^ n * (coord p).1, 2 ^ n * (coord p).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coord_F, ih]
    ext <;> simp only [pow_succ] <;> ring

/-- Step 3: `(x, y) → (0, 0)` exactly if `(x, v) → (0, 0)`. -/
theorem tendsto_coord (u : ℕ → ℝ × ℝ) :
    Tendsto u atTop (𝓝 (0, 0)) ↔ Tendsto (fun n => coord (u n)) atTop (𝓝 (0, 0)) := by
  have h1 : Continuous coord := by unfold coord; fun_prop
  have h2 : Continuous back := by unfold back; fun_prop
  constructor
  · intro h
    have := (h1.tendsto (0, 0)).comp h
    simpa [coord, Function.comp_def] using this
  · intro h
    have := (h2.tendsto (0, 0)).comp h
    simp only [Function.comp_def, back_coord] at this
    simpa [back] using this

/-- Step 3: the orbit tends to `(0, 0)` exactly if `v = 0`. -/
theorem comes_in_iff (p : ℝ × ℝ) :
    Tendsto (fun n => F^[n] p) atTop (𝓝 (0, 0)) ↔ (coord p).2 = 0 := by
  rw [tendsto_coord]
  simp only [coord_iterate]
  constructor
  · intro h
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (coord p).2) atTop (𝓝 0) :=
      (continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).comp h
    by_contra hv
    have hpos : 0 < |(coord p).2| := abs_pos.2 hv
    obtain ⟨n, hn⟩ := ((tendsto_order.1 h2.abs).2 |(coord p).2| (by rwa [abs_zero])).exists
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)] at hn
    have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := n)
    nlinarith
  · intro hv
    rw [hv]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (coord p).1
    rw [zero_mul] at this
    refine this.prodMk_nhds ?_
    simp

/-- Step 5: with `v = y + c x²` the new value under `G` is `v/4 + x²`, whatever `c` is. -/
theorem G_value (c : ℝ) (p : ℝ × ℝ) :
    (G p).2 + c * (G p).1 ^ 2 = (p.2 + c * p.1 ^ 2) / 4 + p.1 ^ 2 := by
  simp only [G]; ring

/-- `x.top.fixed.find-the-curve.solution`.
(a) No `(x, 0)` with `x ≠ 0` tends to the origin.
(b) `y = c x²` is mapped into itself exactly for `c = -4/7`, and this curve consists exactly of the
points whose orbits tend to the origin.
(c) The polynomial coordinates `(x, y + 4/7 x²)`, with polynomial inverse, make `F` linear.
(d) For `G` the new value of `v = y + c x²` is `v/4 + x²`, so no `c` gives `v ↦ v/4`; and
`1/4 = (1/2)²`. -/
theorem find_the_curve :
    (∀ x : ℝ, x ≠ 0 → ¬ Tendsto (fun n => F^[n] (x, 0)) atTop (𝓝 (0, 0))) ∧
    (∀ c, MapsTo F (curve c) (curve c) ↔ c = -4 / 7) ∧
    (∀ p, Tendsto (fun n => F^[n] p) atTop (𝓝 (0, 0)) ↔ p ∈ curve (-4 / 7)) ∧
    ((∀ p, back (coord p) = p) ∧ (∀ p, coord (back p) = p) ∧
      ∀ x v, coord (F (back (x, v))) = (x / 2, 2 * v)) ∧
    (∀ c p, (G p).2 + c * (G p).1 ^ 2 = (p.2 + c * p.1 ^ 2) / 4 + p.1 ^ 2) ∧
    (¬ ∃ c, ∀ p, (G p).2 + c * (G p).1 ^ 2 = (p.2 + c * p.1 ^ 2) / 4) ∧
    (1 / 4 : ℝ) = (1 / 2) ^ 2 := by
  refine ⟨?_, invariant_iff, ?_, ⟨back_coord, coord_back, ?_⟩, G_value, ?_, by norm_num⟩
  · -- Step 4: there `v = 4/7 x² ≠ 0`
    intro x hx h
    rw [comes_in_iff] at h
    simp only [coord, zero_add] at h
    exact hx (by simpa using h)
  · intro p
    rw [comes_in_iff]
    simp only [coord, curve, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · intro x v
    rw [coord_F, coord_back]
  · rintro ⟨c, hc⟩
    have h1 := hc (1, 0)
    rw [G_value] at h1
    norm_num at h1

end Arche.Lessons.Next.N14Fixed.FindCurve
