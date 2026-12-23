import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# Conics by distances

Certificate for `geo.conics.focal.proof`. The plane is `EuclideanSpace ℝ (Fin 2)`.
The two squares `d₁² = (x-c)² + y²` and `d₂² = (x+c)² + y²` differ by `4cx`; this gives
the difference of `d₁` and `d₂` from their sum and the other way round.
-/

namespace Arche.Lessons.Conics.Focal

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The ellipse with the half axes `a` and `b`. -/
def ellipse (a b : ℝ) : Set Plane := {P | P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1}

/-- The hyperbola `x²/a² - y²/b² = 1`. -/
def hyperbola (a b : ℝ) : Set Plane := {P | P 0 ^ 2 / a ^ 2 - P 1 ^ 2 / b ^ 2 = 1}

/-- The parabola `y² = 4fx`. -/
def parabola (f : ℝ) : Set Plane := {P | P 1 ^ 2 = 4 * f * P 0}

/-- The square of a distance in the plane. -/
theorem dist_sq (P : Plane) (x y : ℝ) :
    dist P !₂[x, y] ^ 2 = (P 0 - x) ^ 2 + (P 1 - y) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The idea: `d₂² - d₁² = 4cx`. -/
theorem sq_sub_sq (P : Plane) (c : ℝ) :
    dist P !₂[-c, 0] ^ 2 - dist P !₂[c, 0] ^ 2 = 4 * c * P 0 := by
  rw [dist_sq, dist_sq]; ring

/-- Step 1. On the ellipse `d₁ = a - cx/a` and `d₂ = a + cx/a`, so the sum is `2a`. -/
theorem step_one {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c)
    (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {P : Plane} (hP : P ∈ ellipse a b) :
    dist P !₂[c, 0] = a - c * P 0 / a ∧ dist P !₂[-c, 0] = a + c * P 0 / a ∧
      dist P !₂[c, 0] + dist P !₂[-c, 0] = 2 * a := by
  have ha : 0 < a := hb.trans_le hab
  have hP' : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  have hy : P 1 ^ 2 = (a ^ 2 - c ^ 2) * (1 - P 0 ^ 2 / a ^ 2) := by
    rw [hc2, ← hP']; field_simp; ring
  have h1 : dist P !₂[c, 0] ^ 2 = (a - c * P 0 / a) ^ 2 := by
    rw [dist_sq, sub_zero, hy]; field_simp; ring
  have h2 : dist P !₂[-c, 0] ^ 2 = (a + c * P 0 / a) ^ 2 := by
    rw [dist_sq, sub_zero, hy]; field_simp; ring
  have hx : |P 0| ≤ a := by
    apply abs_le_of_sq_le_sq _ ha.le
    have : P 0 ^ 2 / a ^ 2 ≤ 1 := by
      have : 0 ≤ P 1 ^ 2 / b ^ 2 := by positivity
      linarith
    rwa [div_le_one (by positivity)] at this
  have hca : c < a := by nlinarith [sq_nonneg b, mul_pos hb hb]
  have hq : |c * P 0 / a| < a := by
    rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos ha, div_lt_iff₀ ha]
    calc c * |P 0| ≤ c * a := by gcongr
      _ < a * a := by gcongr
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  have e1 := (sq_eq_sq₀ dist_nonneg (by linarith)).1 h1
  have e2 := (sq_eq_sq₀ dist_nonneg (by linarith)).1 h2
  exact ⟨e1, e2, by rw [e1, e2]; ring⟩

/-- Step 2. The constant sum gives the difference `2cx/a`, and squaring gives the ellipse. -/
theorem step_two {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hc2 : c ^ 2 = a ^ 2 - b ^ 2) {P : Plane}
    (h : dist P !₂[c, 0] + dist P !₂[-c, 0] = 2 * a) : P ∈ ellipse a b := by
  have ha : 0 < a := hb.trans_le hab
  have hd : dist P !₂[-c, 0] - dist P !₂[c, 0] = 2 * c * P 0 / a := by
    have := sq_sub_sq P c
    rw [eq_div_iff ha.ne']
    linear_combination this / 2 - (dist P !₂[-c, 0] - dist P !₂[c, 0]) * h / 2
  have h1 : dist P !₂[c, 0] = a - c * P 0 / a := by
    linear_combination h / 2 - hd / 2
  have hs := dist_sq P c 0
  rw [h1] at hs
  have hs' : (a ^ 2 - c ^ 2) / a ^ 2 * P 0 ^ 2 + P 1 ^ 2 = a ^ 2 - c ^ 2 := by
    field_simp at hs ⊢
    linear_combination -hs
  rw [show a ^ 2 - c ^ 2 = b ^ 2 by rw [hc2]; ring] at hs'
  change P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1
  field_simp at hs' ⊢
  linear_combination hs'

/-- Step 3. On the hyperbola `d₁ = |cx/a - a|` and `d₂ = |cx/a + a|`, and both expressions
have the sign of `x`. -/
theorem step_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hc2 : c ^ 2 = a ^ 2 + b ^ 2) {P : Plane} (hP : P ∈ hyperbola a b) :
    dist P !₂[c, 0] = |c * P 0 / a - a| ∧ dist P !₂[-c, 0] = |c * P 0 / a + a| ∧
      |dist P !₂[c, 0] - dist P !₂[-c, 0]| = 2 * a := by
  have hP' : P 0 ^ 2 / a ^ 2 - P 1 ^ 2 / b ^ 2 = 1 := hP
  have hy : P 1 ^ 2 = (c ^ 2 - a ^ 2) * (P 0 ^ 2 / a ^ 2 - 1) := by
    rw [hc2, ← hP']; field_simp; ring
  have h1 : dist P !₂[c, 0] ^ 2 = |c * P 0 / a - a| ^ 2 := by
    rw [sq_abs, dist_sq, sub_zero, hy]; field_simp; ring
  have h2 : dist P !₂[-c, 0] ^ 2 = |c * P 0 / a + a| ^ 2 := by
    rw [sq_abs, dist_sq, sub_zero, hy]; field_simp; ring
  have e1 := (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 h1
  have e2 := (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 h2
  refine ⟨e1, e2, ?_⟩
  have hx : a ≤ |P 0| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    have : 1 ≤ P 0 ^ 2 / a ^ 2 := by
      have : 0 ≤ P 1 ^ 2 / b ^ 2 := by positivity
      linarith
    rwa [one_le_div (by positivity)] at this
  have hca : a < c := by nlinarith [mul_pos hb hb]
  have hq : a < |c * P 0 / a| := by
    rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos ha, lt_div_iff₀ ha]
    calc a * a < c * a := by gcongr
      _ ≤ c * |P 0| := by gcongr
  rw [e1, e2]
  rcases lt_abs.1 hq with hq | hq
  · rw [abs_of_pos (by linarith : 0 < c * P 0 / a - a),
      abs_of_pos (by linarith : 0 < c * P 0 / a + a),
      show c * P 0 / a - a - (c * P 0 / a + a) = -(2 * a) by ring, abs_neg,
      abs_of_pos (by linarith)]
  · rw [abs_of_neg (by linarith : c * P 0 / a - a < 0),
      abs_of_neg (by linarith : c * P 0 / a + a < 0),
      show -(c * P 0 / a - a) - -(c * P 0 / a + a) = 2 * a by ring,
      abs_of_pos (by linarith)]

/-- Step 4. The constant difference `2εa` gives the sum `2εcx/a`, and squaring gives the
hyperbola. -/
theorem step_four {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc2 : c ^ 2 = a ^ 2 + b ^ 2) {P : Plane}
    (h : |dist P !₂[c, 0] - dist P !₂[-c, 0]| = 2 * a) : P ∈ hyperbola a b := by
  obtain ⟨ε, hε, hd⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧
      dist P !₂[-c, 0] - dist P !₂[c, 0] = 2 * ε * a := by
    rcases (abs_eq (by linarith : (0 : ℝ) ≤ 2 * a)).1 h with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hs : dist P !₂[-c, 0] + dist P !₂[c, 0] = 2 * ε * c * P 0 / a := by
    have := sq_sub_sq P c
    rw [eq_div_iff ha.ne']
    linear_combination ε / 2 * this - ε / 2 * (dist P !₂[-c, 0] + dist P !₂[c, 0]) * hd
      - a * (dist P !₂[-c, 0] + dist P !₂[c, 0]) * hε
  have h1 : dist P !₂[c, 0] = ε * (c * P 0 / a - a) := by
    linear_combination hs / 2 - hd / 2
  have hq := dist_sq P c 0
  rw [h1, mul_pow, hε] at hq
  have hq' : (c ^ 2 - a ^ 2) / a ^ 2 * P 0 ^ 2 - P 1 ^ 2 = c ^ 2 - a ^ 2 := by
    field_simp at hq ⊢
    linear_combination hq
  rw [show c ^ 2 - a ^ 2 = b ^ 2 by rw [hc2]; ring] at hq'
  change P 0 ^ 2 / a ^ 2 - P 1 ^ 2 / b ^ 2 = 1
  field_simp at hq' ⊢
  linear_combination hq'

/-- The distance from a point to the line `x = -f` is `|x + f|`. -/
theorem infDist_line (P : Plane) (f : ℝ) :
    Metric.infDist P {Q : Plane | Q 0 = -f} = |P 0 + f| := by
  have hmem : (!₂[-f, P 1] : Plane) ∈ {Q : Plane | Q 0 = -f} := by simp
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq, sq_abs]; ring
  · refine (Metric.le_infDist ⟨_, hmem⟩).2 fun Q hQ => ?_
    have hQ' : Q 0 = -f := hQ
    apply abs_le_of_sq_le_sq _ dist_nonneg
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, hQ']
    nlinarith [sq_nonneg (P 1 - Q 1)]

/-- Step 5. The two distances are equal exactly when their squares are, which is `y² = 4fx`. -/
theorem step_five (f : ℝ) (P : Plane) :
    P ∈ parabola f ↔ dist P !₂[f, 0] = Metric.infDist P {Q : Plane | Q 0 = -f} := by
  rw [infDist_line, ← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq, sq_abs]
  change P 1 ^ 2 = 4 * f * P 0 ↔ _
  constructor <;> intro h <;> linear_combination h

/-- `geo.conics.focal.proof`: the ellipse, the hyperbola and the parabola by distances. -/
theorem focal :
    (∀ a b : ℝ, 0 < b → b ≤ a → ellipse a b =
      {P | dist P !₂[√(a ^ 2 - b ^ 2), 0] + dist P !₂[-√(a ^ 2 - b ^ 2), 0] = 2 * a}) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → hyperbola a b =
      {P | |dist P !₂[√(a ^ 2 + b ^ 2), 0] - dist P !₂[-√(a ^ 2 + b ^ 2), 0]| = 2 * a}) ∧
    (∀ f : ℝ, 0 < f → parabola f =
      {P | dist P !₂[f, 0] = Metric.infDist P {Q : Plane | Q 0 = -f}}) := by
  refine ⟨fun a b hb hab => ?_, fun a b ha hb => ?_, fun f _ => ?_⟩
  · have hc2 : √(a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
    ext P
    exact ⟨fun h => (step_one hb hab (Real.sqrt_nonneg _) hc2 h).2.2, step_two hb hab hc2⟩
  · have hc2 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    ext P
    exact ⟨fun h => (step_three ha hb (Real.sqrt_nonneg _) hc2 h).2.2, step_four ha hb hc2⟩
  · ext P
    exact step_five f P

end Arche.Lessons.Conics.Focal
