import Mathlib

/-! Auxiliary for `Giant`: the function `g(x) = 1 - exp (-c x) - x` for `c > 1` and its zero `β`. -/

noncomputable section
open Set
namespace Arche.Lessons.RandomGraphs.GiantEquation

/-- `g(x) = 1 - exp (-c x) - x`. -/
def g (c x : ℝ) : ℝ := 1 - Real.exp (-(c * x)) - x

lemma continuous_g (c : ℝ) : Continuous (g c) := by unfold g; fun_prop

lemma g_zero (c : ℝ) : g c 0 = 0 := by simp [g]

lemma g_one (c : ℝ) : g c 1 < 0 := by
  have := Real.exp_pos (-(c * 1)); unfold g; linarith

/-- `g'' < 0`: the function is strictly concave. -/
lemma concave {c : ℝ} (hc : 0 < c) : StrictConcaveOn ℝ univ (g c) := by
  refine ⟨convex_univ, fun x _ y _ ne a b ha hb hab => ?_⟩
  have h := strictConvexOn_exp.2 (mem_univ (-(c * x))) (mem_univ (-(c * y)))
    (fun e => ne (mul_left_cancel₀ hc.ne' (neg_injective e))) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * -(c * x) + b * -(c * y) = -(c * (a * x + b * y)) := by ring
  rw [e] at h
  unfold g
  have : a * (1 - Real.exp (-(c * x)) - x) + b * (1 - Real.exp (-(c * y)) - y) =
      1 - (a * Real.exp (-(c * x)) + b * Real.exp (-(c * y))) - (a * x + b * y) := by
    linear_combination hab
  linarith

/-- Between `0` and a point where `g` is not negative, `g` is positive. -/
lemma pos_between {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x < y) (hy : 0 ≤ g c y) :
    0 < g c x := by
  have y0 := hx.trans hxy
  have h := (concave hc).2 (mem_univ 0) (mem_univ y) y0.ne
    (show 0 < 1 - x / y by rw [sub_pos, div_lt_one y0]; exact hxy) (show 0 < x / y by positivity)
    (sub_add_cancel 1 (x / y))
  simp only [smul_eq_mul, mul_zero, zero_add, g_zero, div_mul_cancel₀ x y0.ne'] at h
  exact lt_of_le_of_lt (by positivity) h

/-- As `g'(0) = c - 1 > 0`, the function is positive at some point near `0`. -/
lemma pos_near {c : ℝ} (hc : 1 < c) : ∃ x, 0 < x ∧ x < 1 ∧ 0 < g c x := by
  have c0 : 0 < c := by linarith
  refine ⟨(c - 1) / (2 * c), by apply div_pos <;> linarith, ?_, ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · set x := (c - 1) / (2 * c) with hx
    have x0 : 0 < x := by apply div_pos <;> linarith
    have cx : c * x = (c - 1) / 2 := by rw [hx]; field_simp
    have : Real.exp (-(c * x)) ≤ 1 / (1 + c * x) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (c * x)])
    have q : x < 1 - 1 / (1 + c * x) := by
      have : 1 - 1 / (1 + c * x) = c * x / (1 + c * x) := by field_simp; ring
      rw [this, lt_div_iff₀ (by positivity), cx]
      nlinarith
    unfold g; linarith

/-- There is exactly one zero between `0` and `1`. -/
lemma exists_unique {c : ℝ} (hc : 1 < c) :
    ∃! β : ℝ, 0 < β ∧ β < 1 ∧ 1 - β = Real.exp (-(c * β)) := by
  have c0 : 0 < c := by linarith
  obtain ⟨x, x0, x1, hx⟩ := pos_near hc
  obtain ⟨β, hβ, e⟩ := intermediate_value_Ioo' x1.le (continuous_g c).continuousOn
    (show (0 : ℝ) ∈ Ioo (g c 1) (g c x) from ⟨g_one c, hx⟩)
  have z : ∀ y, 1 - y = Real.exp (-(c * y)) ↔ g c y = 0 := fun y => by
    unfold g; constructor <;> intro h <;> linarith
  refine ⟨β, ⟨x0.trans hβ.1, hβ.2, (z β).mpr e⟩, ?_⟩
  rintro y ⟨y0, _, hy⟩
  have hy := (z y).mp hy
  rcases lt_trichotomy y β with l | l | l
  · exact absurd (pos_between c0 y0 l e.ge) (by rw [hy]; exact lt_irrefl _)
  · exact l
  · exact absurd (pos_between c0 (x0.trans hβ.1) l hy.ge) (by rw [e]; exact lt_irrefl _)

/-- `g > 0` on `(0, β)`, so `g` has a positive least value on `[η, β - η]`. -/
lemma least {c β η : ℝ} (hc : 0 < c) (e : g c β = 0) (hη : 0 < η) (h2 : 2 * η ≤ β) :
    ∃ δ > 0, ∀ x, η ≤ x → x ≤ β - η → δ ≤ g c x := by
  obtain ⟨x, hx, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (show η ≤ β - η by linarith))
    (continuous_g c).continuousOn
  exact ⟨g c x, pos_between hc (by linarith [hx.1]) (by linarith [hx.2]) e.ge,
    fun y h1 h2 => h ⟨h1, h2⟩⟩

/-- A point `y ≥ 0` with `g(y) ≥ 0` is at most `β`. -/
lemma le_zero {c β y : ℝ} (hc : 0 < c) (h0 : 0 < β) (e : g c β = 0) (hy : 0 ≤ g c y) : y ≤ β := by
  by_contra! l
  exact absurd (pos_between hc h0 l hy) (by rw [e]; exact lt_irrefl _)

end Arche.Lessons.RandomGraphs.GiantEquation
